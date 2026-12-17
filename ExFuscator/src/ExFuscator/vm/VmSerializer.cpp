/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/vm/VmSerializer.hpp"
#include "astra/Diagnostic.hpp"

#include "astra/vm/Ed25519.hpp"

#include "astra/vm/VmPack.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <iomanip>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <unordered_map>
#include <unordered_set>

namespace astra {
namespace vm {

namespace {

struct W {
    std::string b;
    void u1(std::uint32_t v) { b.push_back((char)(std::uint8_t)(v & 0xFFu)); }
    void u2(std::uint32_t v) {
        b.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
        b.push_back((char)(std::uint8_t)(v & 0xFFu));
    }
    void u3(std::uint32_t v) {
        b.push_back((char)(std::uint8_t)((v >> 16) & 0xFFu));
        b.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
        b.push_back((char)(std::uint8_t)(v & 0xFFu));
    }
    void u4(std::uint32_t v) {
        b.push_back((char)(std::uint8_t)((v >> 24) & 0xFFu));
        b.push_back((char)(std::uint8_t)((v >> 16) & 0xFFu));
        b.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
        b.push_back((char)(std::uint8_t)(v & 0xFFu));
    }
    void raw(const std::string& s) { b += s; }
};

std::string numText(double v) {
    char buf[64];
    for (int p = 15; p >= 1; --p) {
        std::snprintf(buf, sizeof(buf), "%.*g", p, v);
        if (std::strtod(buf, nullptr) == v) return std::string(buf);
    }
    std::snprintf(buf, sizeof(buf), "%.17g", v);
    return std::string(buf);
}

bool ieeeEncode(double v, std::uint8_t out[8]) {
    std::uint64_t bits;
    std::memcpy(&bits, &v, 8);
    std::uint64_t E = (bits >> 52) & 0x7FFULL;
    if (E == 0x7FFULL) {

        for (int q = 0; q < 8; ++q)
            out[q] = (std::uint8_t)((bits >> (56 - 8 * q)) & 0xFFULL);
        return true;
    }
    std::uint64_t F = bits & 0xFFFFFFFFFFFFULL;
    int sgn = (int)(bits >> 63);
    double r;
    if (E == 0) r = std::ldexp((double)F, -1074);
    else r = std::ldexp((double)(F + (1ULL << 52)), (int)E - 1075);
    if (sgn) r = -r;
    std::uint64_t rb;
    std::memcpy(&rb, &r, 8);
    if (rb != bits) return false;
    for (int q = 0; q < 8; ++q)
        out[q] = (std::uint8_t)((bits >> (56 - 8 * q)) & 0xFFULL);
    return true;
}

void pushVarint(W& w, std::uint64_t m) {
    do {
        std::uint32_t b = (std::uint32_t)(m & 0x7Full);
        m >>= 7;
        if (m) b |= 0x80u;
        w.u1(b);
    } while (m);
}

}


std::uint32_t sigFoldForSeed(std::uint64_t seed) {
    if (std::getenv("EXF_NO_SIGN") != nullptr) return 0u;
    Rng rng(seed ^ 0x0B10B3ULL);
    (void)(1 + rng.range(kMod31 - 1));
    const std::uint32_t blobSalt =
        1 + (std::uint32_t)rng.range(4294967294u);
    const std::uint8_t* pk = ed25519::publisherPubkey();
    std::uint32_t pkw[8];
    for (int j = 0; j < 8; ++j)
        pkw[j] = ((std::uint32_t)pk[j * 4] << 24) | ((std::uint32_t)pk[j * 4 + 1] << 16) |
                 ((std::uint32_t)pk[j * 4 + 2] << 8) | (std::uint32_t)pk[j * 4 + 3];
    std::vector<std::uint8_t> seal;
    chachaKeystreamC(pkw, blobSalt, 0u, 64u, seal);
    std::string sig(reinterpret_cast<const char*>(seal.data()), 64);
    return (std::uint32_t)(((std::uint64_t)sigFold64(sig) +
                            (std::uint64_t)probeFoldConst()) % kMod31);
}

VmBuild serializeVm(const VmIR& ir, std::uint64_t seed, int rotationEvery, bool bLayer,
                    bool kvm) {
    Rng rng(seed ^ 0x0B10B3ULL);
    VmBuild out;
    out.bLayer = bLayer;
    out.rotationEvery = rotationEvery > 0 ? rotationEvery : 4096;
    out.flush = out.rotationEvery;
    out.probeEvery = out.rotationEvery <= 2048 ? 9 : 13;

    out.buildSeed = 1 + (std::uint32_t)rng.range(kMod31 - 1);

    out.blobSalt = 1 + (std::uint32_t)rng.range(4294967294u);
    out.veilK = (int)(1 + rng.range(2147483645ull));
    const std::uint32_t envF = envFoldSig();
    {
        std::uint32_t instrTotal = 0;
        for (const VProto& lp : ir.protos) instrTotal += (std::uint32_t)lp.code.size();
        out.licSeal.assign(16, '\0');
        auto put32 = [&](size_t off, std::uint32_t v) {
            out.licSeal[off] = (char)((v >> 24) & 0xFFu);
            out.licSeal[off + 1] = (char)((v >> 16) & 0xFFu);
            out.licSeal[off + 2] = (char)((v >> 8) & 0xFFu);
            out.licSeal[off + 3] = (char)(v & 0xFFu);
        };
        put32(0, out.blobSalt);
        put32(4, out.buildSeed);
        put32(8, instrTotal);
        put32(12, (std::uint32_t)ir.protos.size());
    }
    out.sc1 = 1 + (std::uint32_t)rng.range(999982);
    out.sc2 = (std::uint32_t)rng.range(999982);
    out.sc3 = (out.sc1 * 3u + out.sc2) % g_bc.pr;

    const bool stiming = std::getenv("EXF_TIME") != nullptr;

    const bool dbgPp = std::getenv("EXF_PPDBG") != nullptr;
    const bool dbgVeil = std::getenv("EXF_VEILDBG") != nullptr;
    const bool dbgIs = std::getenv("EXF_ISDBG") != nullptr;
    const bool dbgOp = std::getenv("EXF_OPDBG") != nullptr;
    const bool noIsab = std::getenv("EXF_NO_ISAB") != nullptr;
    const bool dbgLay = std::getenv("EXF_LAYDBG") != nullptr;
    auto stick = [&stiming]() -> double {
        if (!stiming) return 0;
        return std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now().time_since_epoch()).count();
    };
    double s0 = stick();
    double tLoop = 0, tAz = 0, tEnc = 0, tSbox = 0, tKvm = 0;
    const std::vector<std::uint8_t> sbox =
        genSbox(vaultKeyOf(out.blobSalt, out.buildSeed));

    out.opFreq.assign(VOP_COUNT, 0);
    {
        std::vector<int> callW(ir.protos.size(), 0);
        for (const VProto& p : ir.protos) {
            for (int c : p.children) {
                if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
            }
        }
        for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
            const VProto& p = ir.protos[pi];
            const int n = (int)p.code.size();
            if (n == 0) continue;
            std::vector<int> diff((size_t)n + 1, 0);
            for (int pc = 0; pc < n; ++pc) {
                const VInstr& in = p.code[(size_t)pc];
                if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                    diff[(size_t)in.target] += 1;
                    diff[(size_t)pc + 1] -= 1;
                }
            }
            int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
            int run = 0;
            for (int pc = 0; pc < n; ++pc) {
                run += diff[(size_t)pc];
                const int dep = run > 4 ? 4 : run;
                const VInstr& in = p.code[(size_t)pc];
                if (in.op >= 0 && in.op < VOP_DECOY0)
                    out.opFreq[(size_t)in.op] += pw * (1 + 7 * dep);
                if ((in.op >= VOP_PAIR0 && in.op <= VOP_HEXA7) ||
                    (in.op >= VOP_SEPTAN && in.op <= VOP_OCTA7) ||
                    (in.op >= VOP_NONAN && in.op <= VOP_NONA6))
                    out.opFreq[(size_t)in.op] += pw * (1 + 7 * dep);
            }
        }
    }
    if (std::getenv("EXF_OPSTAT")) {
        int tot = 0;
        for (int i = 0; i < VOP_COUNT; ++i) tot += out.opFreq[(size_t)i];
        std::fprintf(stderr, "OPSTAT protos=%zu instrs=%d\n", ir.protos.size(), tot);
        for (int i = 0; i < VOP_COUNT; ++i) {
            if (out.opFreq[(size_t)i] == 0) continue;
            std::fprintf(stderr, "  op %-4d x%-6d %5.1f%%\n", i, out.opFreq[(size_t)i],
                         100.0 * out.opFreq[(size_t)i] / (double)tot);
        }
    }

    std::vector<int> perm(VOP_COUNT);
    for (int i = 0; i < VOP_COUNT; ++i) perm[i] = i + 1;
    for (int i = VOP_COUNT - 1; i > 0; --i) {
        int j = (int)rng.range((std::uint64_t)(i + 1));
        std::swap(perm[i], perm[j]);
    }
    out.opId.assign(VOP_COUNT, 0);
    out.opLayout.assign(VOP_COUNT, 0);
    for (int i = 0; i < VOP_COUNT; ++i) {
        out.opId[i] = perm[i];
        out.opLayout[i] = (int)pickLayout(opFmtClass(i), rng);
        if (isDecoyCanon(i) && out.decoyIds.size() < 40)
            out.decoyIds.push_back(perm[i]);
    }
    {
        std::vector<int> hot;
        for (int i = 0; i < VOP_COUNT; ++i)
            if (out.opFreq[(size_t)i] > 0) hot.push_back(i);
        if (hot.size() >= 4) {
            const size_t nH = hot.size();
            std::vector<int> depthH((size_t)nH, 0);
            {
                std::vector<std::tuple<size_t, size_t, int>> st2;
                st2.push_back({0u, nH, 1});
                while (!st2.empty()) {
                    const size_t lo = std::get<0>(st2.back());
                    const size_t hi = std::get<1>(st2.back());
                    const int d = std::get<2>(st2.back());
                    st2.pop_back();
                    if (hi - lo <= 2) {
                        for (size_t p = lo; p < hi; ++p) depthH[p] = d;
                        continue;
                    }
                    const size_t mid = lo + (hi - lo) / 2;
                    depthH[mid - 1] = d;
                    st2.push_back({lo, mid, d + 1});
                    st2.push_back({mid, hi, d + 1});
                }
            }
            std::vector<size_t> posOrder(nH);
            for (size_t p = 0; p < nH; ++p) posOrder[p] = p;
            std::sort(posOrder.begin(), posOrder.end(),
                      [&](size_t a, size_t c) { return depthH[a] < depthH[c]; });
            std::vector<int> opOrder = hot;
            std::sort(opOrder.begin(), opOrder.end(),
                      [&](int a, int c) {
                          return out.opFreq[(size_t)a] > out.opFreq[(size_t)c];
                      });
            std::vector<int> vals;
            vals.reserve(nH);
            for (int c : opOrder) vals.push_back(out.opId[(size_t)c]);
            std::sort(vals.begin(), vals.end());
            for (size_t i = 0; i < nH; ++i)
                out.opId[(size_t)opOrder[i]] = vals[posOrder[i]];
        }
    }
    if (!ir.pairShapes.empty()) {
        for (size_t pi2 = 0; pi2 < ir.pairShapes.size(); ++pi2) {
            const int pc2 = VOP_PAIR0 + (int)pi2;
            out.opLayout[(size_t)pc2] =
                ir.pairShapes[pi2] == 0 ? (int)VL_PAIR_RR : (int)VL_PAIR_RK;
        }
        out.pairShapes = ir.pairShapes;
        out.pairOps = ir.pairOps;
    }
    if (!ir.tripShapes.empty()) {
        for (size_t ti2 = 0; ti2 < ir.tripShapes.size(); ++ti2) {
            const int tc2 = VOP_TRIP0 + (int)ti2;
            out.opLayout[(size_t)tc2] = (int)VL_TRIP_RRR + ir.tripShapes[ti2];
        }
        out.tripShapes = ir.tripShapes;
        out.tripOps = ir.tripOps;
    }
    if (!ir.quadOps.empty()) {
        for (size_t qi2 = 0; qi2 < ir.quadK.size(); ++qi2) {
            const int qc2 = VOP_QUAD0 + (int)qi2;
            out.opLayout[(size_t)qc2] = (int)VL_QUAD0 + (int)qi2;
        }
        out.quadOps = ir.quadOps;
        out.quadK = ir.quadK;
    }
    if (!ir.pentaOps.empty()) {
        for (size_t pi5 = 0; pi5 < ir.pentaK.size(); ++pi5) {
            const int pc5 = VOP_PENTA0 + (int)pi5;
            out.opLayout[(size_t)pc5] = (int)VL_PENTA0 + (int)pi5;
        }
        out.pentaOps = ir.pentaOps;
        out.pentaK = ir.pentaK;
    }
    if (!ir.hexaOps.empty()) {
        for (size_t hi2 = 0; hi2 < ir.hexaK.size(); ++hi2) {
            const int hc2 = VOP_HEXAN + (int)hi2;
            out.opLayout[(size_t)hc2] = (int)VL_HEXAN + (int)hi2;
        }
        out.hexaOps = ir.hexaOps;
        out.hexaK = ir.hexaK;
    }
    if (!ir.septaOps.empty()) {
        for (size_t si2 = 0; si2 < ir.septaK.size(); ++si2) {
            const int sc2 = VOP_SEPTAN + (int)si2;
            out.opLayout[(size_t)sc2] = (int)VL_SEPTAN + (int)si2;
        }
        out.septaOps = ir.septaOps;
        out.septaK = ir.septaK;
    }
    if (!ir.octaOps.empty()) {
        for (size_t oi2 = 0; oi2 < ir.octaK.size(); ++oi2) {
            const int oc2 = VOP_OCTAN + (int)oi2;
            out.opLayout[(size_t)oc2] = (int)VL_OCTAN + (int)oi2;
        }
        out.octaOps = ir.octaOps;
        out.octaK = ir.octaK;
    }
    if (!ir.nonaOps.empty()) {
        for (size_t ni2 = 0; ni2 < ir.nonaK.size(); ++ni2) {
            const int nc2 = VOP_NONAN + (int)ni2;
            out.opLayout[(size_t)nc2] = (int)VL_NONAN + (int)ni2;
        }
        out.nonaOps = ir.nonaOps;
        out.nonaK = ir.nonaK;
    }
    {
        std::vector<char> uop((size_t)VOP_COUNT, 0);
        for (const VProto& p : ir.protos)
            for (const VInstr& in2 : p.code)
                if (in2.op >= 0 && in2.op < VOP_COUNT) uop[(size_t)in2.op] = 1;
        for (int i = 0; i < VOP_COUNT; ++i)
            if (uop[(size_t)i]) out.usedOps.push_back(i);
        out.hasHexa = !out.hexaOps.empty();
    }
    std::vector<int> canonOf(VOP_COUNT + 1, 0);
    for (int i = 0; i < VOP_COUNT; ++i) canonOf[out.opId[i]] = i;

    const size_t nprotos = ir.protos.size();
    if (nprotos == 0) throw AstraError("empty program (no functions to serialize)");
    for (const VProto& p : ir.protos) {
        if (p.code.size() > 65535)
            throw AstraError("function too large (instruction limit is 65535)");
        if (p.flat.size() > 65535)
            throw AstraError("function too large (state limit is 65535)");
    }
    std::vector<std::uint32_t> kd(nprotos);
    for (size_t i = 0; i < nprotos; ++i) kd[i] = (std::uint32_t)rng.range(kMod31 - 1);
    std::uint32_t poolDelta = (std::uint32_t)rng.range(kMod31 - 1);

    std::vector<std::string> uniq;
    std::unordered_map<std::string, int> seen;
    for (const VProto& p : ir.protos) {
        for (const VConst& c : p.ks) {
            if (c.t == VConst::STR && !seen.count(c.s)) {
                seen[c.s] = 1;
                uniq.push_back(c.s);
            }
        }
    }
    std::vector<std::string> junkPool;
    for (int d = 0; d < 4; ++d) {
        std::string s;
        int len = 3 + (int)rng.range(15);
        for (int j = 0; j < len; ++j)
            s.push_back((char)(32 + rng.range(95)));
        if (!seen.count(s)) {
            seen[s] = 1;
            uniq.push_back(s);
            junkPool.push_back(s);
        }
    }
    std::vector<std::string> pool = uniq;
    if (!pool.empty()) {
        for (size_t x = pool.size() - 1; x > 0; --x) {
            size_t j = (size_t)rng.range(x + 1);
            std::swap(pool[x], pool[j]);
        }
    }
    std::vector<std::string> poolFrag;
    std::vector<char> fragFlag;
    std::unordered_map<std::string, int> poolIdx;
    for (size_t x = 0; x < pool.size(); ++x) {
        const std::string& sRef = pool[x];
        size_t sLen = sRef.size();
        if (sLen >= 65535)
            throw AstraError("string constant too large (limit is 65534 bytes)");
        if (sLen >= 5 && sLen <= 65534 &&
            (sLen <= 32000 ? rng.chance(0.85) : true)) {
            size_t lo = sLen > 32767 ? sLen - 32767 : 1;
            size_t hi = sLen - 1 < 32767 ? sLen - 1 : 32767;
            size_t cnt = hi - lo + 1;
            size_t spPos = lo + (size_t)rng.range((std::uint64_t)cnt);
            int idx1 = (int)poolFrag.size() + 1;
            poolFrag.push_back(sRef.substr(0, spPos));
            fragFlag.push_back(1);
            poolFrag.push_back(sRef.substr(spPos));
            fragFlag.push_back(0);
            poolIdx[sRef] = idx1;
        } else {
            int idx1 = (int)poolFrag.size() + 1;
            poolFrag.push_back(sRef);
            fragFlag.push_back(0);
            poolIdx[sRef] = idx1;
        }
    }
    if (poolFrag.size() > 65535)
        throw AstraError("string pool too large (fragment limit is 65535)");

    const int ndecoy = 3 + (int)rng.range(3);
    const int nfakepool = 4 + (int)rng.range(3);
    const int totalMiddle = (int)nprotos + 1 + nfakepool + ndecoy;
    struct Slot { int kind = 0; int id = 0; };
    std::vector<Slot> slots((size_t)totalMiddle);
    for (int i = 0; i < (int)nprotos; ++i) slots[(size_t)i] = {0, i};
    slots[(size_t)nprotos] = {1, 0};
    for (int d = 0; d < nfakepool; ++d) slots[(size_t)(nprotos + 1 + d)] = {3, d};
    for (int d = 0; d < ndecoy; ++d) slots[(size_t)(nprotos + 1 + nfakepool + d)] = {2, d};
    for (int i = totalMiddle - 1; i > 0; --i) {
        int j = (int)rng.range((std::uint64_t)(i + 1));
        std::swap(slots[(size_t)i], slots[(size_t)j]);
    }

    std::uint32_t anchor = (out.blobSalt + (std::uint64_t)out.buildSeed * 3ull) % kMod31;
    if (anchor < 1u) anchor += 2147483646u;

    const std::uint32_t poolBaseV = protoKeyOf(out.buildSeed, (int)nprotos + 1);

    std::vector<std::uint32_t> cs((size_t)totalMiddle + 3, 0);
    std::vector<std::string> secPay((size_t)totalMiddle + 3, std::string());
    std::vector<int> posOfProto(nprotos, -1);
    std::vector<std::uint32_t> pck(nprotos, 0);
    std::vector<int> keArr(nprotos, 0);
    bool keAny = false;
    int poolPos = -1;
    std::string afterMeta;
    std::uint32_t hdrSt = mixIdx(out.blobSalt, 4444ull);
    std::uint8_t metaHs[8];
    for (int q = 0; q < 8; ++q) {
        hdrSt = lehmer(hdrSt);
        metaHs[q] = (std::uint8_t)(hdrSt & 0xFFu);
    }

    for (int pos = 2; pos <= totalMiddle + 1; ++pos) {
        const Slot& sl = slots[(size_t)(pos - 2)];
        std::uint32_t pv = pos >= 3 ? cs[(size_t)(pos - 1)] : anchor;
        std::string payload;
        if (sl.kind == 0) {
            const int pid = sl.id;
            posOfProto[(size_t)pid] = pos;
            const VProto& p = ir.protos[(size_t)pid];
            std::uint32_t key = protoKeyOf(out.buildSeed, pid);


            if (std::getenv("EXF_NOCCROOT") == nullptr) {
                key = (std::uint32_t)(((std::uint64_t)key + kd[(size_t)pid] + pv +
                      (std::uint64_t)protoChaWord(out.buildSeed, pid) +
                      (std::uint64_t)envF * (std::uint64_t)g_bc.ccE) % kMod31);
            } else {
                key = (std::uint32_t)(((std::uint64_t)key + kd[(size_t)pid] + pv) % kMod31);
            }
            if (key < 1u) key += 2147483646u;
            std::uint32_t veil0 = (std::uint32_t)(((std::uint64_t)key * (std::uint64_t)g_bc.mb +
                (std::uint64_t)out.veilK + (std::uint64_t)envF) % kMod31);
            if (veil0 < 1u) veil0 += 2147483646u;
            int preK = 0;
            {
                std::uint32_t ez = lehmer(mixIdx(key, (std::uint64_t)g_bc.ikP));
                int roll = (int)(ez % 100u);
                preK = roll < 35 ? 0 : (roll < 75 ? 1 : 2);
            }
            if (!keAny && preK == 0) preK = 1;
            for (int ep = 1; ep <= preK; ++ep) {
                std::uint32_t la = 3u + lehmer(mixIdx(key, (std::uint64_t)g_bc.ikV1 + (std::uint64_t)ep)) % 246u;
                std::uint32_t lb = 2u + lehmer(mixIdx(key, (std::uint64_t)g_bc.ikV2 + (std::uint64_t)ep)) % 2147483644u;
                veil0 = (std::uint32_t)(((std::uint64_t)veil0 * la + lb) % kMod31);
                if (veil0 < 1u) veil0 += 2147483646u;
            }
            keArr[(size_t)pid] = preK;
            if (preK > 0) keAny = true;
            std::vector<int> p2(VOP_COUNT + 1, 0);
            protoShuffle(p2, key);
            const std::uint32_t key2 = key2Of(key, out.blobSalt);
            std::vector<int> p2b(VOP_COUNT + 1, 0);
            std::vector<int> p2c(VOP_COUNT + 1, 0);
            if (bLayer) {
                protoShuffle(p2b, key2);
                std::uint32_t key3 = (std::uint32_t)(((std::uint64_t)key +
                    (std::uint64_t)g_bc.sb * (std::uint64_t)g_bc.ma + (std::uint64_t)g_bc.sc +
                    (std::uint64_t)g_bc.sd) % kMod31);
                if (key3 < 1u) key3 += 2147483646u;
                protoShuffle(p2c, key3);
            }
            const std::uint32_t key4 = mixIdx(key, (std::uint64_t)g_bc.ik4);
            std::vector<int> p2d(VOP_COUNT + 1, 0);

            protoShuffle(p2d, key4);
            const std::uint32_t key5 = mixIdx(key, (std::uint64_t)g_bc.ik5);
            std::vector<int> p2e(VOP_COUNT + 1, 0);
            protoShuffle(p2e, key5);
            const std::uint32_t key6 = mixIdx(key, (std::uint64_t)g_bc.ik6);
            std::vector<int> p2f(VOP_COUNT + 1, 0);
            protoShuffle(p2f, key6);
            const int isaB = noIsab ? 0 : (int)(mixIdx(key, (std::uint64_t)g_bc.ikB) % 2u);
            static const int PERM[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
            const int ord2 = (int)(mixIdx(key, (std::uint64_t)g_bc.ikO) % 6u);
            const int nksJunkRange = 4;
            std::vector<int> kOrd;
            std::vector<int> kNew;
            std::vector<VConst> ksAll = p.ks;
            {
                const int nksJunk = (int)rng.range((std::uint64_t)nksJunkRange);
                for (int qs = 0; qs < nksJunk && !junkPool.empty(); ++qs) {
                    VConst jc2;
                    jc2.t = VConst::STR;
                    jc2.s = junkPool[(size_t)rng.range((std::uint64_t)junkPool.size())];
                    ksAll.push_back(jc2);
                }

                const int nksJnum = (int)rng.range(3);
                for (int qs = 0; qs < nksJnum; ++qs) {
                    VConst jc3;
                    int shape = (int)rng.range(4);
                    if (shape == 0) {
                        jc3.t = VConst::NUM;
                        jc3.n = (double)(100 + (int)rng.range(999999));
                    } else if (shape == 1) {
                        jc3.t = VConst::NUM;
                        jc3.n = -(double)(100 + (int)rng.range(999999));
                    } else if (shape == 2) {
                        jc3.t = VConst::NUM;
                        jc3.n = 0.5 * (double)(1 + (int)rng.range(8192));
                    } else {
                        jc3.t = VConst::BOOL;
                        jc3.b = rng.chance(0.5);
                    }
                    ksAll.push_back(jc3);
                }
            }
            const size_t nkCount = ksAll.size();
            const size_t njunk = 1 + (size_t)rng.range(3);
            if (nkCount + njunk > 65535)
                throw AstraError("too many constants in a function (limit is 65535)");
            if (nkCount > 0) {
                kOrd.resize(nkCount);


                for (size_t t = 0; t < nkCount; ++t) kOrd[t] = (int)t;
                for (size_t t = nkCount; t >= 2; --t) {
                    std::uint32_t rv = rng.range((std::uint64_t)t);
                    std::swap(kOrd[(size_t)t - 1], kOrd[(size_t)rv]);
                }
                kNew.assign(nkCount, 0);
                for (size_t t = 0; t < nkCount; ++t) kNew[(size_t)kOrd[t]] = (int)t;
            }
            auto remapK = [&](int kk) -> int {
                if (kk >= 1 && kk <= (int)nkCount) return kNew[(size_t)(kk - 1)] + 1;
                return kk;
            };
            const std::uint32_t km = kMaskOf(key, 251);
            const std::uint32_t afs0 = (key + g_bc.sc) % kMod31;
            const std::uint32_t afA = 3u + lehmer(afs0) % 247u;
            const std::uint32_t afB = lehmer(afs0 + g_bc.sd) % 251u;
            std::vector<int> layOpid((size_t)VOP_COUNT + 1, 0);
            {
                std::uint32_t lst = key % kMod31;
                if (lst < 1u) lst += 2147483646u;
                for (int v = 1; v <= VOP_COUNT; ++v) {
                    lst = lehmer(lst);
                    int g = out.opLayout[canonOf[v]];
                    int q = g;
                    if (g == VL_ABC4 || g == VL_BAC4)
                        q = (lst % 2u == 0u) ? VL_ABC4 : VL_BAC4;
                    else if (g == VL_AB3 || g == VL_BA3)
                        q = (lst % 2u == 0u) ? VL_AB3 : VL_BA3;
                    else if (g == VL_AK3 || g == VL_KA3)
                        q = (lst % 2u == 0u) ? VL_AK3 : VL_KA3;
                    layOpid[(size_t)v] = q;
                }
            }
            if (dbgLay) {
                std::fprintf(stderr, "LAY pid=%d key=%u lay:", pid, key);
                for (int v = 1; v < VOP_COUNT; ++v)
                    std::fprintf(stderr, " %d:%d", v, layOpid[(size_t)v]);
                std::fprintf(stderr, "\n");
            }
            std::vector<int> chAll = p.children;
            const int ndch = (int)rng.range(3);
            for (int qc = 0; qc < ndch; ++qc)
                chAll.push_back((int)rng.range((std::uint64_t)(nprotos + 2)));
            std::vector<int> hord((size_t)10, 0);
            for (int hi2 = 1; hi2 <= 9; ++hi2) hord[(size_t)hi2] = hi2;
            {
                std::uint32_t hs = (std::uint32_t)(((std::uint64_t)key * (std::uint64_t)g_bc.sd +
                    (std::uint64_t)g_bc.sc) % kMod31);
                if (hs < 1u) hs += 2147483646u;
                for (int hi2 = 9; hi2 >= 2; --hi2) {
                    hs = lehmer(hs);
                    int hj = 1 + (int)(hs % (std::uint32_t)hi2);
                    std::swap(hord[(size_t)hi2], hord[(size_t)hj]);
                }
            }
            std::uint32_t tmap[7];
            for (int ti2 = 0; ti2 < 7; ++ti2) tmap[ti2] = (std::uint32_t)ti2;
            {
                std::uint32_t tsd = (std::uint32_t)(((std::uint64_t)key + (std::uint64_t)g_bc.sb) %
                                                    kMod31);
                if (tsd < 1u) tsd += 2147483646u;
                for (int ti2 = 6; ti2 >= 1; --ti2) {
                    tsd = lehmer(tsd);
                    int tj = (int)(tsd % (std::uint32_t)(ti2 + 1));
                    std::swap(tmap[ti2], tmap[tj]);
                }
            }
            W w;

            w.b.reserve(512 + p.code.size() * 20 + ksAll.size() * 24 + chAll.size() * 8);
            for (int hi3 = 1; hi3 <= 9; ++hi3) {
                switch (hord[(size_t)hi3]) {
                    case 1: w.u2((std::uint32_t)p.nparams); break;
                    case 2: w.u1(p.vararg ? 1u : 0u); break;
                    case 3: w.u1((std::uint32_t)p.regBase); break;
                    case 4: w.u2((std::uint32_t)p.upvals.size()); break;
                    case 5: w.u2((std::uint32_t)p.nregs); break;
                    case 6: w.u2((std::uint32_t)(nkCount + njunk)); break;
                    case 7: w.u2((std::uint32_t)chAll.size()); break;
                    case 8: w.u2((std::uint32_t)p.code.size()); break;
                    default: w.u2((std::uint32_t)p.flat.size()); break;
                }
            }
            {
                int uvix = 0;
                for (const VUpval& u : p.upvals) {
                    ++uvix;
                    w.u1((std::uint32_t)u.kind);
                    std::uint32_t uvk = mixIdx(key, 400ull + (std::uint64_t)uvix);
                    w.u2((std::uint32_t)u.idx ^ (uvk >> 16));
                }
            }
            if (std::getenv("EXF_LENSDUMP")) {
                static std::ofstream lf4("/tmp/lensdump.txt", std::ios::app);
                lf4 << "W P" << pid << " post_uvs=" << w.b.size() << " hord=";
                for (int hi3 = 1; hi3 <= 9; ++hi3) lf4 << hord[(size_t)hi3] << ",";
                lf4 << " prebytes=";
                for (size_t zb = 0; zb < w.b.size() && zb < 20; ++zb)
                    lf4 << (unsigned)(std::uint8_t)w.b[zb] << ",";
                lf4 << "\n";
            }
            std::uint64_t chn = key;
            const auto chnLm = [&chn]() {
                chn = lehmer((std::uint32_t)chn);
            };
            const auto chnMix = [&chn](std::uint64_t u) {
                chn = (chn + (u % 2147483647ull) * (std::uint64_t)g_bc.mb) % 2147483647ull;
                if (chn < 1ull) chn += 2147483646ull;
            };
            const auto chnCi = [&chn](std::uint64_t wi) {
                return mixIdx(chn, wi);
            };
            for (size_t ki = 0; ki < nkCount; ++ki) {
                const VConst& c = ksAll[(size_t)kOrd[ki]];
                const std::uint64_t wi = ki + 1ull;
                switch (c.t) {
                    case VConst::NIL: w.u1(tmap[0]); chnLm(); break;
                    case VConst::BOOL: w.u1(c.b ? tmap[1] : tmap[2]); chnLm(); break;
                    case VConst::NUM: {
                        double nv = c.n;

                        if (std::floor(nv) == nv && std::fabs(nv) < 2147483648.0 &&
                            !(nv == 0 && std::signbit(nv))) {
                            std::uint32_t u = nv < 0
                                ? (std::uint32_t)(4294967296.0 + nv)
                                : (std::uint32_t)nv;
                            std::uint32_t ci = chnCi(wi);
                            std::uint32_t mag = u ^ ci;
                            w.u1(tmap[4]);
                            w.u1(0);
                            pushVarint(w, mag);
                            chnMix(u);
                        } else {
                            std::uint8_t fb[8];
                            if (ieeeEncode(nv, fb)) {
                                std::uint32_t ci = chnCi(wi);
                                std::uint32_t c2 = lehmer(ci);
                                const std::uint32_t xs[8] = {
                                    ci >> 24, ci >> 16, ci >> 8, ci,
                                    c2 >> 24, c2 >> 16, c2 >> 8, c2};
                                w.u1(tmap[6]);
                                for (int q = 0; q < 8; ++q)
                                    w.u1((std::uint32_t)fb[q] ^ (xs[q] & 0xFFu));
                                chnLm();
                            } else {
                                std::string t = numText(nv);
                                w.u1(tmap[3]);
                                w.u1((std::uint32_t)t.size());
                                w.raw(t);
                                chnLm();
                            }
                        }
                        break;
                    }
                    case VConst::STR: {
                        w.u1(tmap[5]);
                        std::uint32_t site = chnCi(wi + 7777ull) & 0xFFFFu;
                        w.u2((std::uint32_t)poolIdx[c.s] ^ site);
                        chnLm();
                        break;
                    }
                }
            }
            for (size_t jj = 0; jj < njunk; ++jj) {
                std::uint32_t u = (std::uint32_t)rng.range(1000000);
                std::uint32_t ci = chnCi(nkCount + jj + 1ull);
                std::uint32_t mag = u ^ ci;
                w.u1(tmap[4]);
                w.u1(0);
                pushVarint(w, mag);
                chnMix(u);
            }
            const std::uint32_t ksd = (std::uint32_t)chn;
            for (int ch : chAll) w.u2((std::uint32_t)(ch + 1));
            const size_t niB = p.code.size();
            std::vector<char> blkEnd(niB, 0);
            {
                std::vector<char> isTgt(niB + 2, 0);
                for (const VInstr& in2 : p.code)
                    if (in2.jump && isJumpOp(in2.op) && in2.target >= 0 &&
                        in2.target < (int)niB)
                        isTgt[(size_t)in2.target] = 1;
                for (const auto& fe : p.flat)
                    if (fe.second >= 0 && fe.second < (int)niB)
                        isTgt[(size_t)fe.second] = 1;
                for (size_t ii = 0; ii < niB; ++ii) {
                    if (isTermOp(p.code[ii].op)) blkEnd[ii] = 1;
                    else if (isTgt[ii + 1]) blkEnd[ii] = 1;
                }
                if (niB > 0) blkEnd[niB - 1] = 1;
            }
            auto chainAnchor = [&](std::uint32_t bs) -> std::uint32_t {

                std::uint32_t cseed = luaMixMX(key, bs * g_bc.bc1 + g_bc.bc2);
                return lehmer(cseed);
            };
            std::uint32_t chc = 0;
            std::uint32_t curBs = 0;
            std::uint32_t qCtr = 0;
            std::vector<std::string> ebs(p.code.size());
            std::vector<std::uint8_t> lens(p.code.size(), 0);
            std::vector<std::pair<int, std::uint32_t>> jts;
            double tl0 = stick();
            for (size_t ii = 0; ii < p.code.size(); ++ii) {
                const VInstr& in = p.code[ii];
                int op = in.op;
                int opid = out.opId[op];
                VLayout lay = (VLayout)layOpid[opid];
                PcMask pm = pcMaskOf(key, key2, (int)ii + 1, bLayer, isJumpOp(op), isaB != 0);
                std::string eb;
                int ob = p2[opid];
                if (bLayer) {
                    const int mo = (1 + preK) % 3;
                    if (mo == 1) ob = p2b[(size_t)ob];
                    else if (mo == 2) ob = p2c[(size_t)ob];
                }
                for (int t3 = 0; t3 < 3; ++t3) {
                    const int stg = PERM[ord2][t3];
                    const std::vector<int>& pp = stg == 0 ? p2d : (stg == 1 ? p2e : p2f);
                    ob = pp[(size_t)ob];
                }
                ob = (int)(((std::uint64_t)ob * afA + afB) % 251u);
                ob = (int)(((std::uint32_t)ob + pm.saltOp) % 251u);
                eb.push_back((char)(std::uint8_t)ob);
                std::int64_t delta = in.jump && in.target >= 0
                    ? (std::int64_t)in.target - ((std::int64_t)ii + 1) : 0;
                std::uint32_t kv = 0;
                std::uint32_t kvB = 0;
                std::uint32_t kv3 = 0;
                std::uint32_t kv4 = 0;
                std::uint32_t kv5 = 0;
                std::uint32_t kv6 = 0;
                std::uint32_t kv7 = 0;
                std::uint32_t kv8 = 0;
                std::uint32_t kv9 = 0;
                const std::uint32_t kvm16 = mixIdx(key, (std::uint64_t)((int)ii + 1) * (std::uint64_t)g_bc.gk2 +
                                                   (std::uint64_t)opid) % 65536ull;
                if (op >= VOP_NONAN && op <= VOP_NONA6) {
                    if (in.k >= 0) {
                        kv = (std::uint32_t)remapK(in.k);
                        kv ^= kvm16;
                    }
                    if (in.k2 >= 0) {
                        kvB = (std::uint32_t)remapK(in.k2);
                        kvB ^= kvm16;
                    }
                    if (in.k3 >= 0) {
                        kv3 = (std::uint32_t)remapK(in.k3);
                        kv3 ^= kvm16;
                    }
                    if (in.k4 >= 0) {
                        kv4 = (std::uint32_t)remapK(in.k4);
                        kv4 ^= kvm16;
                    }
                    if (in.k5 >= 0) {
                        kv5 = (std::uint32_t)remapK(in.k5);
                        kv5 ^= kvm16;
                    }
                    if (in.k6 >= 0) {
                        kv6 = (std::uint32_t)remapK(in.k6);
                        kv6 ^= kvm16;
                    }
                    if (in.k7 >= 0) {
                        kv7 = (std::uint32_t)remapK(in.k7);
                        kv7 ^= kvm16;
                    }
                    if (in.k8 >= 0) {
                        kv8 = (std::uint32_t)remapK(in.k8);
                        kv8 ^= kvm16;
                    }
                    if (in.k9 >= 0) {
                        kv9 = (std::uint32_t)remapK(in.k9);
                        kv9 ^= kvm16;
                    }
                } else if (op >= VOP_SEPTAN && op <= VOP_OCTA7) {
                    if (in.k >= 0) {
                        kv = (std::uint32_t)remapK(in.k);
                        kv ^= kvm16;
                    }
                    if (in.k2 >= 0) {
                        kvB = (std::uint32_t)remapK(in.k2);
                        kvB ^= kvm16;
                    }
                    if (in.k3 >= 0) {
                        kv3 = (std::uint32_t)remapK(in.k3);
                        kv3 ^= kvm16;
                    }
                    if (in.k4 >= 0) {
                        kv4 = (std::uint32_t)remapK(in.k4);
                        kv4 ^= kvm16;
                    }
                    if (in.k5 >= 0) {
                        kv5 = (std::uint32_t)remapK(in.k5);
                        kv5 ^= kvm16;
                    }
                    if (in.k6 >= 0) {
                        kv6 = (std::uint32_t)remapK(in.k6);
                        kv6 ^= kvm16;
                    }
                    if (in.k7 >= 0) {
                        kv7 = (std::uint32_t)remapK(in.k7);
                        kv7 ^= kvm16;
                    }
                    if (in.k8 >= 0) {
                        kv8 = (std::uint32_t)remapK(in.k8);
                        kv8 ^= kvm16;
                    }
                } else if (op >= VOP_HEXAN) {
                    if (in.k >= 0) {
                        kv = (std::uint32_t)remapK(in.k);
                        kv ^= kvm16;
                    }
                    if (in.k2 >= 0) {
                        kvB = (std::uint32_t)remapK(in.k2);
                        kvB ^= kvm16;
                    }
                    if (in.k3 >= 0) {
                        kv3 = (std::uint32_t)remapK(in.k3);
                        kv3 ^= kvm16;
                    }
                    if (in.k4 >= 0) {
                        kv4 = (std::uint32_t)remapK(in.k4);
                        kv4 ^= kvm16;
                    }
                    if (in.k5 >= 0) {
                        kv5 = (std::uint32_t)remapK(in.k5);
                        kv5 ^= kvm16;
                    }
                    if (in.k6 >= 0) {
                        kv6 = (std::uint32_t)remapK(in.k6);
                        kv6 ^= kvm16;
                    }
                } else if (op >= VOP_QUAD0) {
                    if (in.k >= 0) {
                        kv = (std::uint32_t)remapK(in.k);
                        kv ^= kvm16;
                    }
                    if (in.k2 >= 0) {
                        kvB = (std::uint32_t)remapK(in.k2);
                        kvB ^= kvm16;
                    }
                    if (in.k3 >= 0) {
                        kv3 = (std::uint32_t)remapK(in.k3);
                        kv3 ^= kvm16;
                    }
                    if (in.k4 >= 0) {
                        kv4 = (std::uint32_t)remapK(in.k4);
                        kv4 ^= kvm16;
                    }
                    if (in.k5 >= 0) {
                        kv5 = (std::uint32_t)remapK(in.k5);
                        kv5 ^= kvm16;
                    }
                } else if (op >= VOP_TRIP0) {
                    if (in.k >= 0) {
                        kv = (std::uint32_t)remapK(in.k);
                        kv ^= kvm16;
                    }
                    if (in.k3 >= 0) {
                        kv3 = (std::uint32_t)remapK(in.k3);
                        kv3 ^= kvm16;
                    }
                } else if (op >= VOP_PAIR0) {
                    if (in.k2 >= 0) {
                        kvB = (std::uint32_t)remapK(in.k2);
                        kvB ^= kvm16;
                    }
                } else if (op == VOP_CLOSURE) {
                    kv = (std::uint32_t)in.k;
                } else {
                    kv = (std::uint32_t)remapK(in.k);
                    kv ^= kvm16;
                }
                std::uint32_t bv = (op == VOP_GETGF || op == VOP_GCALL ||
                                    op == VOP_GTAIL || op == VOP_TGET2 ||
                                    op == VOP_KARITH || op == VOP_TSETK ||
                                    op == VOP_TGETC || op == VOP_TADDK)
                    ? (std::uint32_t)remapK(in.b) : (std::uint32_t)in.b;
                auto kmasked = [&](std::uint32_t vv) -> std::uint32_t {
                    return (vv ^ km) & 0xFFFFu;
                };
                auto pb1e = [&](std::uint32_t v) {
                    if (isaB) {
                        eb.push_back((char)(std::uint8_t)(v & 0xFFu));
                        eb.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
                    } else {
                        eb.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
                        eb.push_back((char)(std::uint8_t)(v & 0xFFu));
                    }
                };
                auto ps24 = [&](std::uint32_t v) {
                    if (isaB) {
                        eb.push_back((char)(std::uint8_t)(v & 0xFFu));
                        eb.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
                        eb.push_back((char)(std::uint8_t)((v >> 16) & 0xFFu));
                    } else {
                        eb.push_back((char)(std::uint8_t)((v >> 16) & 0xFFu));
                        eb.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
                        eb.push_back((char)(std::uint8_t)(v & 0xFFu));
                    }
                };
                auto junk2 = [&]() {
                    eb.push_back((char)(std::uint8_t)rng.range(256));
                    eb.push_back((char)(std::uint8_t)rng.range(256));
                };
                auto junk3 = [&]() {
                    eb.push_back((char)(std::uint8_t)rng.range(256));
                    eb.push_back((char)(std::uint8_t)rng.range(256));
                    eb.push_back((char)(std::uint8_t)rng.range(256));
                };
                switch (lay) {
                    case VL_ABC4: eb.push_back((char)in.a); eb.push_back((char)in.b); eb.push_back((char)in.c); break;
                    case VL_BAC4: eb.push_back((char)in.b); eb.push_back((char)in.a); eb.push_back((char)in.c); break;
                    case VL_AB3: eb.push_back((char)in.a); eb.push_back((char)in.b); break;
                    case VL_BA3: eb.push_back((char)in.b); eb.push_back((char)in.a); break;
                    case VL_A2: eb.push_back((char)in.a); break;
                    case VL_AK3:
                        eb.push_back((char)in.a);
                        pb1e(kmasked(kv));
                        break;
                    case VL_KA3:
                        pb1e(kmasked(kv));
                        eb.push_back((char)in.a);
                        break;
                    case VL_S24:
                        eb.push_back((char)in.a);
                        if (isJumpOp(op)) {
                            junk3();
                        } else {
                            std::uint32_t m = loadMask(key, (int)ii + 1);
                            std::int64_t v = ((in.s + (std::int64_t)m) % kMask24 + kMask24) % kMask24;
                            ps24((std::uint32_t)v);
                        }
                        break;
                    case VL_ABK5: eb.push_back((char)in.a); eb.push_back((char)in.b); pb1e(kmasked(kv)); break;
                    case VL_KK6: eb.push_back((char)in.a); pb1e(kmasked(kv)); pb1e(kmasked(bv)); break;
                    case VL_S16C5:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.c);
                        if (isJumpOp(op)) {
                            junk2();
                        } else {
                            std::uint32_t m = jumpMask(key, (int)ii + 1, opid) % kMask16;
                            std::int64_t v = ((delta + (std::int64_t)m) % kMask16 + kMask16) % kMask16;
                            eb.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
                            eb.push_back((char)(std::uint8_t)(v & 0xFFu));
                        }
                        break;
                    case VL_ABS24:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        junk3();
                        break;
                    case VL_SCA7:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        eb.push_back((char)in.c);
                        eb.push_back((char)(std::uint8_t)in.s);
                        pb1e(kmasked(kv));
                        break;
                    case VL_SCK7:
                        eb.push_back((char)in.a);
                        pb1e(kmasked(bv));
                        eb.push_back((char)in.c);
                        eb.push_back((char)(std::uint8_t)in.s);
                        pb1e(kmasked(kv));
                        break;
                    case VL_ABSK7:
                        eb.push_back((char)in.a);
                        junk3();
                        pb1e(kmasked(kv));
                        break;
                    case VL_ABS6:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        {
                            std::uint32_t m = loadMask(key, (int)ii + 1);
                            std::int64_t v = ((in.s + (std::int64_t)m) % kMask24 + kMask24) % kMask24;
                            ps24((std::uint32_t)v);
                        }
                        break;
                    case VL_AKK6:
                        eb.push_back((char)in.a);
                        pb1e(kmasked(kv));
                        pb1e(kmasked((std::uint32_t)remapK(in.b)));
                        break;
                    case VL_PAIR_RR:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        eb.push_back((char)in.c);
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        eb.push_back((char)in.c2);
                        break;
                    case VL_PAIR_RK:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        eb.push_back((char)in.c);
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        pb1e(kmasked(kvB));
                        break;
                    case VL_TRIP_RRR:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        eb.push_back((char)in.c);
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        eb.push_back((char)in.c2);
                        eb.push_back((char)in.a3);
                        eb.push_back((char)in.b3);
                        eb.push_back((char)in.c3);
                        break;
                    case VL_TRIP_RRK:
                        eb.push_back((char)in.a);
                        eb.push_back((char)in.b);
                        eb.push_back((char)in.c);
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        eb.push_back((char)in.c2);
                        eb.push_back((char)in.a3);
                        pb1e(kmasked(kv3));
                        break;
                    case VL_TRIP_KRR:
                        eb.push_back((char)in.a);
                        pb1e(kmasked(kv));
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        eb.push_back((char)in.c2);
                        eb.push_back((char)in.a3);
                        eb.push_back((char)in.b3);
                        eb.push_back((char)in.c3);
                        break;
                    case VL_TRIP_KRK:
                        eb.push_back((char)in.a);
                        pb1e(kmasked(kv));
                        eb.push_back((char)in.a2);
                        eb.push_back((char)in.b2);
                        eb.push_back((char)in.c2);
                        eb.push_back((char)in.a3);
                        pb1e(kmasked(kv3));
                        break;
                    case VL_QUAD0:
                    case VL_QUAD1:
                    case VL_QUAD2:
                    case VL_QUAD3:
                    case VL_QUAD4:
                    case VL_QUAD5:
                    case VL_QUAD6:
                    case VL_QUAD7:
                    case VL_QUAD8:
                    case VL_QUAD9:
                    case VL_QUAD10:
                    case VL_QUAD11:
                    case VL_QUAD12:
                    case VL_QUAD13:
                    case VL_QUAD14:
                    case VL_QUAD15: {
                        const int qk = lay - VL_QUAD0;
                        const int d4 = qk < (int)ir.quadK.size() ? ir.quadK[(size_t)qk] : 0;
                        const int ts4[4] = {d4 & 3, (d4 >> 2) & 3, (d4 >> 4) & 3,
                                            (d4 >> 6) & 3};
                        for (int s4 = 0; s4 < 4; ++s4) {
                            const int a4v = s4 == 0 ? in.a : (s4 == 1 ? in.a2 :
                                                  (s4 == 2 ? in.a3 : in.a4));
                            const int b4v = s4 == 0 ? in.b : (s4 == 1 ? in.b2 :
                                                  (s4 == 2 ? in.b3 : in.b4));
                            const int c4v = s4 == 0 ? in.c : (s4 == 1 ? in.c2 :
                                                  (s4 == 2 ? in.c3 : in.c4));
                            eb.push_back((char)a4v);
                            if (ts4[s4] == 0) {
                                eb.push_back((char)b4v);
                                eb.push_back((char)c4v);
                            } else if (ts4[s4] == 2) {
                                eb.push_back((char)b4v);
                            }
                            if (ts4[s4] != 0) {
                                const std::uint32_t kvx = s4 == 0 ? kv : (s4 == 1 ? kvB :
                                                           (s4 == 2 ? kv3 : kv4));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
case VL_PENTA0:
                    case VL_PENTA1:
                    case VL_PENTA2:
                    case VL_PENTA3:
                    case VL_PENTA4:
                    case VL_PENTA5:
                    case VL_PENTA6:
                    case VL_PENTA7:
                    case VL_PENTA8:
                    case VL_PENTA9:
                    case VL_PENTA10:
                    case VL_PENTA11:
                    case VL_PENTA12:
                    case VL_PENTA13:
                    case VL_PENTA14:
                    case VL_PENTA15:
                    case VL_PENTA16:
                    case VL_PENTA17:
                    case VL_PENTA18:
                    case VL_PENTA19:
                    case VL_PENTA20:
                    case VL_PENTA21:
                    case VL_PENTA22:
                    case VL_PENTA23:
                    case VL_PENTA24:
                    case VL_PENTA25:
                    case VL_PENTA26:
                    case VL_PENTA27:
                    case VL_PENTA28:
                    case VL_PENTA29:
                    case VL_PENTA30:
                    case VL_PENTA31: {
                        const int qk5 = lay - VL_PENTA0;
                        const int d5 = qk5 < (int)ir.pentaK.size() ? ir.pentaK[(size_t)qk5] : 0;
                        const int ts5[5] = {d5 & 3, (d5 >> 2) & 3, (d5 >> 4) & 3,
                                            (d5 >> 6) & 3, (d5 >> 8) & 3};
                        for (int s5 = 0; s5 < 5; ++s5) {
                            const int a5v = s5 == 0 ? in.a : (s5 == 1 ? in.a2 :
                                                  (s5 == 2 ? in.a3 : (s5 == 3 ? in.a4 : in.a5)));
                            const int b5v = s5 == 0 ? in.b : (s5 == 1 ? in.b2 :
                                                  (s5 == 2 ? in.b3 : (s5 == 3 ? in.b4 : in.b5)));
                            const int c5v = s5 == 0 ? in.c : (s5 == 1 ? in.c2 :
                                                  (s5 == 2 ? in.c3 : (s5 == 3 ? in.c4 : in.c5)));
                            eb.push_back((char)a5v);
                            if (ts5[s5] == 0) {
                                eb.push_back((char)b5v);
                                eb.push_back((char)c5v);
                            } else if (ts5[s5] == 2) {
                                eb.push_back((char)b5v);
                            }
                            if (ts5[s5] != 0) {
                                const std::uint32_t kvx = s5 == 0 ? kv : (s5 == 1 ? kvB :
                                                           (s5 == 2 ? kv3 : (s5 == 3 ? kv4 : kv5)));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
                    case VL_HEXAN:
                    case VL_HEXA1:
                    case VL_HEXA2:
                    case VL_HEXA3:
                    case VL_HEXA4:
                    case VL_HEXA5:
                    case VL_HEXA6:
                    case VL_HEXA7: {
                        const int hx6 = lay - VL_HEXAN;
                        const int d6 = hx6 < (int)ir.hexaK.size() ? ir.hexaK[(size_t)hx6] : 0;
                        const int tsA[6] = {d6 & 3, (d6 >> 2) & 3, (d6 >> 4) & 3,
                                            (d6 >> 6) & 3, (d6 >> 8) & 3, (d6 >> 10) & 3};
                        for (int s6 = 0; s6 < 6; ++s6) {
                            const int a6v = s6 == 0 ? in.a : (s6 == 1 ? in.a2 : (s6 == 2 ? in.a3 :
                                                  (s6 == 3 ? in.a4 : (s6 == 4 ? in.a5 : in.a6))));
                            const int b6v = s6 == 0 ? in.b : (s6 == 1 ? in.b2 : (s6 == 2 ? in.b3 :
                                                  (s6 == 3 ? in.b4 : (s6 == 4 ? in.b5 : in.b6))));
                            const int c6v = s6 == 0 ? in.c : (s6 == 1 ? in.c2 : (s6 == 2 ? in.c3 :
                                                  (s6 == 3 ? in.c4 : (s6 == 4 ? in.c5 : in.c6))));
                            eb.push_back((char)a6v);
                            if (tsA[s6] == 0) {
                                eb.push_back((char)b6v);
                                eb.push_back((char)c6v);
                            } else if (tsA[s6] == 2) {
                                eb.push_back((char)b6v);
                            }
                            if (tsA[s6] != 0) {
                                const std::uint32_t kvx = s6 == 0 ? kv : (s6 == 1 ? kvB :
                                                          (s6 == 2 ? kv3 : (s6 == 3 ? kv4 :
                                                           (s6 == 4 ? kv5 : kv6))));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
                    case VL_SEPTAN:
                    case VL_SEPTA1:
                    case VL_SEPTA2:
                    case VL_SEPTA3:
                    case VL_SEPTA4:
                    case VL_SEPTA5:
                    case VL_SEPTA6:
                    case VL_SEPTA7: {
                        const int sx7 = lay - VL_SEPTAN;
                        const int d7 = sx7 < (int)ir.septaK.size() ? ir.septaK[(size_t)sx7] : 0;
                        const int tsA7[7] = {d7 & 3, (d7 >> 2) & 3, (d7 >> 4) & 3,
                                             (d7 >> 6) & 3, (d7 >> 8) & 3, (d7 >> 10) & 3,
                                             (d7 >> 12) & 3};
                        for (int s7 = 0; s7 < 7; ++s7) {
                            const int a7v = s7 == 0 ? in.a : (s7 == 1 ? in.a2 :
                                                  (s7 == 2 ? in.a3 : (s7 == 3 ? in.a4 :
                                                   (s7 == 4 ? in.a5 : (s7 == 5 ? in.a6 : in.a7)))));
                            const int b7v = s7 == 0 ? in.b : (s7 == 1 ? in.b2 :
                                                  (s7 == 2 ? in.b3 : (s7 == 3 ? in.b4 :
                                                   (s7 == 4 ? in.b5 : (s7 == 5 ? in.b6 : in.b7)))));
                            const int c7v = s7 == 0 ? in.c : (s7 == 1 ? in.c2 :
                                                  (s7 == 2 ? in.c3 : (s7 == 3 ? in.c4 :
                                                   (s7 == 4 ? in.c5 : (s7 == 5 ? in.c6 : in.c7)))));
                            eb.push_back((char)a7v);
                            if (tsA7[s7] == 0) {
                                eb.push_back((char)b7v);
                                eb.push_back((char)c7v);
                            } else if (tsA7[s7] == 2) {
                                eb.push_back((char)b7v);
                            }
                            if (tsA7[s7] != 0) {
                                const std::uint32_t kvx = s7 == 0 ? kv : (s7 == 1 ? kvB :
                                                          (s7 == 2 ? kv3 : (s7 == 3 ? kv4 :
                                                           (s7 == 4 ? kv5 : (s7 == 5 ? kv6 : kv7)))));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
                    case VL_OCTAN:
                    case VL_OCTA1:
                    case VL_OCTA2:
                    case VL_OCTA3:
                    case VL_OCTA4:
                    case VL_OCTA5:
                    case VL_OCTA6:
                    case VL_OCTA7: {
                        const int ox8 = lay - VL_OCTAN;
                        const int d8 = ox8 < (int)ir.octaK.size() ? ir.octaK[(size_t)ox8] : 0;
                        const int tsA8[8] = {d8 & 3, (d8 >> 2) & 3, (d8 >> 4) & 3,
                                             (d8 >> 6) & 3, (d8 >> 8) & 3, (d8 >> 10) & 3,
                                             (d8 >> 12) & 3, (d8 >> 14) & 3};
                        for (int s8 = 0; s8 < 8; ++s8) {
                            const int a8v = s8 == 0 ? in.a : (s8 == 1 ? in.a2 :
                                                  (s8 == 2 ? in.a3 : (s8 == 3 ? in.a4 :
                                                   (s8 == 4 ? in.a5 : (s8 == 5 ? in.a6 :
                                                    (s8 == 6 ? in.a7 : in.a8))))));
                            const int b8v = s8 == 0 ? in.b : (s8 == 1 ? in.b2 :
                                                  (s8 == 2 ? in.b3 : (s8 == 3 ? in.b4 :
                                                   (s8 == 4 ? in.b5 : (s8 == 5 ? in.b6 :
                                                    (s8 == 6 ? in.b7 : in.b8))))));
                            const int c8v = s8 == 0 ? in.c : (s8 == 1 ? in.c2 :
                                                  (s8 == 2 ? in.c3 : (s8 == 3 ? in.c4 :
                                                   (s8 == 4 ? in.c5 : (s8 == 5 ? in.c6 :
                                                    (s8 == 6 ? in.c7 : in.c8))))));
                            eb.push_back((char)a8v);
                            if (tsA8[s8] == 0) {
                                eb.push_back((char)b8v);
                                eb.push_back((char)c8v);
                            } else if (tsA8[s8] == 2) {
                                eb.push_back((char)b8v);
                            }
                            if (tsA8[s8] != 0) {
                                const std::uint32_t kvx = s8 == 0 ? kv : (s8 == 1 ? kvB :
                                                          (s8 == 2 ? kv3 : (s8 == 3 ? kv4 :
                                                           (s8 == 4 ? kv5 : (s8 == 5 ? kv6 :
                                                            (s8 == 6 ? kv7 : kv8))))));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
                    case VL_NONAN:
                    case VL_NONA1:
                    case VL_NONA2:
                    case VL_NONA3:
                    case VL_NONA4:
                    case VL_NONA5:
                    case VL_NONA6: {
                        const int nx9 = lay - VL_NONAN;
                        const int d9 = nx9 < (int)ir.nonaK.size() ? ir.nonaK[(size_t)nx9] : 0;
                        const int tsA9[9] = {d9 & 3, (d9 >> 2) & 3, (d9 >> 4) & 3,
                                             (d9 >> 6) & 3, (d9 >> 8) & 3, (d9 >> 10) & 3,
                                             (d9 >> 12) & 3, (d9 >> 14) & 3, (d9 >> 16) & 3};
                        for (int s9 = 0; s9 < 9; ++s9) {
                            const int a9v = s9 == 0 ? in.a : (s9 == 1 ? in.a2 :
                                                  (s9 == 2 ? in.a3 : (s9 == 3 ? in.a4 :
                                                   (s9 == 4 ? in.a5 : (s9 == 5 ? in.a6 :
                                                    (s9 == 6 ? in.a7 : (s9 == 7 ? in.a8 : in.a9)))))));
                            const int b9v = s9 == 0 ? in.b : (s9 == 1 ? in.b2 :
                                                  (s9 == 2 ? in.b3 : (s9 == 3 ? in.b4 :
                                                   (s9 == 4 ? in.b5 : (s9 == 5 ? in.b6 :
                                                    (s9 == 6 ? in.b7 : (s9 == 7 ? in.b8 : in.b9)))))));
                            const int c9v = s9 == 0 ? in.c : (s9 == 1 ? in.c2 :
                                                  (s9 == 2 ? in.c3 : (s9 == 3 ? in.c4 :
                                                   (s9 == 4 ? in.c5 : (s9 == 5 ? in.c6 :
                                                    (s9 == 6 ? in.c7 : (s9 == 7 ? in.c8 : in.c9)))))));
                            eb.push_back((char)a9v);
                            if (tsA9[s9] == 0) {
                                eb.push_back((char)b9v);
                                eb.push_back((char)c9v);
                            } else if (tsA9[s9] == 2) {
                                eb.push_back((char)b9v);
                            }
                            if (tsA9[s9] != 0) {
                                const std::uint32_t kvx = s9 == 0 ? kv : (s9 == 1 ? kvB :
                                                          (s9 == 2 ? kv3 : (s9 == 3 ? kv4 :
                                                           (s9 == 4 ? kv5 : (s9 == 5 ? kv6 :
                                                            (s9 == 6 ? kv7 : (s9 == 7 ? kv8 : kv9)))))));
                                pb1e(kmasked(kvx));
                            }
                        }
                        break;
                    }
                    default: break;
                }
                if (dbgIs) {
                    std::fprintf(stderr, "SRV2|pid=%d|pc=%d|ln=%zu|eb=", pid, (int)ii + 1, eb.size());
                    for (size_t z = 0; z < eb.size(); ++z) std::fprintf(stderr, "%02x", (unsigned)(std::uint8_t)eb[z]);
                    std::fprintf(stderr, "|key=%u\n", key);
                }
                int opPos = 0;
                const bool isaBOn = isaB != 0 && eb.size() >= 2;
                {
                    const int cap = 8 - (int)eb.size();
                    int nghost = 0;
                    if (cap >= 1 && rng.chance(0.45)) nghost = 1;
                    if (nghost == 1 && cap >= 2 && rng.chance(0.25)) nghost = 2;
                    for (int qg = 0; qg < nghost; ++qg)
                        eb.push_back((char)(std::uint8_t)rng.range(256));
                    const int pn = (int)eb.size() - 1;
                    if (pn >= 2 && pn <= 39 && !isaBOn) {

                        int pp[40];
                        for (int m = 1; m <= pn; ++m) pp[m] = m;
                        std::uint32_t st5 = pm.permSeed;
                        for (int m = pn; m >= 2; --m) {
                            st5 = lehmer(st5);
                            int j5 = 1 + (int)(st5 % (std::uint32_t)m);
                            int tmpPP = pp[m]; pp[m] = pp[j5]; pp[j5] = tmpPP;
                        }

                        char tb2[40];
                        const int ebn = (int)eb.size();
                        for (int m = 0; m < ebn; ++m) tb2[m] = eb[(size_t)m];
                        for (int m = 1; m <= pn; ++m)
                            eb[(size_t)pp[m]] = tb2[m];
                        if (dbgPp && pid == 0) {
                            static std::ofstream pf2("/tmp/ppdbg.txt", std::ios::trunc);
                            pf2 << (int)ii + 1 << " key " << key << " pseed " << pm.permSeed
                                << " salt " << (unsigned)pm.saltOp
                                << " lay " << (int)lay << " a " << in.a
                                << " s " << in.s << " pp";
                            for (int m = 1; m <= pn; ++m) pf2 << " " << pp[(size_t)m];
                            pf2 << " ebpre";
                            for (int z = 0; z < ebn; ++z)
                                pf2 << " " << (unsigned)(std::uint8_t)tb2[z];
                            pf2 << " ebfin";
                            for (int z = 0; z < (int)eb.size(); ++z)
                                pf2 << " " << (unsigned)(std::uint8_t)eb[z];
                            pf2 << "\n";
                        }
                    }
                }
                if (isaBOn) {
                    const int ln2 = (int)eb.size();

                    int ol[40];
                    for (int m = 0; m < ln2; ++m) ol[m] = m;
                    std::uint32_t st6 = pm.permSeed2;
                    for (int m = ln2 - 1; m >= 1; --m) {
                        st6 = lehmer(st6);
                        int q6 = (int)(st6 % (std::uint32_t)(m + 1));
                        int tmpOL = ol[m]; ol[m] = ol[q6]; ol[q6] = tmpOL;
                    }
                    char tb3[40];
                    for (int m = 0; m < ln2; ++m) tb3[m] = eb[(size_t)m];
                    for (int m = 0; m < ln2; ++m)
                        eb[(size_t)ol[m]] = tb3[m];
                    opPos = ol[0];
                }
                if (isaBOn) {
                    for (int z = 0; z < (int)eb.size(); ++z) {
                        if (z == opPos) continue;
                        eb[(size_t)z] = (char)((std::uint8_t)eb[(size_t)z] ^ pm.a[(size_t)z]);
                        if (bLayer && z >= 1 && z <= 12)
                            eb[(size_t)z] = (char)((std::uint8_t)eb[(size_t)z] ^ pm.b[(size_t)z - 1]);
                    }
                    eb[(size_t)opPos] = (char)((std::uint8_t)eb[(size_t)opPos] ^ pm.a[0u]);
                } else {
                    if (bLayer) {
                        for (size_t z = 1; z < eb.size() && z <= 12; ++z)
                            eb[z] = (char)((std::uint8_t)eb[z] ^ pm.b[z - 1]);
                    }
                    for (size_t z = 0; z < eb.size(); ++z)
                        eb[z] = (char)((std::uint8_t)eb[z] ^ pm.a[z]);
                }
                {
                    const std::uint32_t pcB = (std::uint32_t)ii + 1u;
                    if (curBs == 0u || blkEnd[(size_t)ii - 1u] || curBs > pcB) {
                        curBs = pcB;
                        chc = chainAnchor(curBs);
                        qCtr = 1u;
                    } else {
                        qCtr += 1u;
                    }
                    const std::uint32_t cc1 = luaMixMX(chc, qCtr * g_bc.bc4 + g_bc.bc5);
                    const std::uint32_t cA = lehmer(cc1);
                    const std::uint32_t cB2 = lehmer(cA);
                    const std::uint32_t cC2 = lehmer(cB2);
                    const std::uint32_t cD2 = lehmer(cC2);
                    const std::uint32_t cE2 = lehmer(cD2);
                    const std::uint32_t cF2 = lehmer(cE2);
                    const std::uint32_t cG2 = lehmer(cF2);
                    const std::uint32_t cH2 = lehmer(cG2);
                    const std::uint32_t cI2 = lehmer(cH2);
                    const std::uint32_t cJ2 = lehmer(cI2);
                    const size_t opWire = isaBOn ? (size_t)opPos : (size_t)0u;
                    for (size_t z = 0; z < eb.size(); ++z) {
                        if (z == opWire) continue;
                        unsigned cbt;
                        if (z < 4) cbt = (cA >> (8 * z)) & 0xFFu;
                        else if (z < 8) cbt = (cB2 >> (8 * (z - 4))) & 0xFFu;
                        else if (z < 12) cbt = (cC2 >> (8 * (z - 8))) & 0xFFu;
                        else if (z < 16) cbt = (cD2 >> (8 * (z - 12))) & 0xFFu;
                        else if (z < 20) cbt = (cE2 >> (8 * (z - 16))) & 0xFFu;
                        else if (z < 24) cbt = (cF2 >> (8 * (z - 20))) & 0xFFu;
                        else if (z < 28) cbt = (cG2 >> (8 * (z - 24))) & 0xFFu;
                        else if (z < 32) cbt = (cH2 >> (8 * (z - 28))) & 0xFFu;
                        else if (z < 36) cbt = (cI2 >> (8 * (z - 32))) & 0xFFu;
                        else cbt = (cJ2 >> (8 * (z - 36))) & 0xFFu;
                        eb[(size_t)z] = (char)((std::uint8_t)eb[(size_t)z] ^ cbt);
                    }
                    std::uint64_t nx = ((std::uint64_t)chc +
                        (std::uint64_t)(std::uint32_t)opid * (std::uint64_t)g_bc.gk1 +
                        (std::uint64_t)qCtr * (std::uint64_t)g_bc.bc3) % 2147483647ull;
                    if (nx < 1ull) nx += 2147483646ull;
                    chc = luaMixMX((std::uint32_t)nx, qCtr * g_bc.bc6 + g_bc.bc7);
                }
                std::uint32_t acc = pck[pid];
                for (size_t z = 0; z < eb.size(); ++z)
                    acc = (std::uint32_t)(((std::uint64_t)acc * (std::uint64_t)g_bc.cmM +
                        (std::uint64_t)(std::uint8_t)eb[z]) & 0xFFFFFFFFull);
                pck[pid] = acc;
                if (std::getenv("EXF_CKDUMP")) {
                    static std::ofstream cf("/tmp/ckdump.txt", std::ios::app);
                    cf << "C++ pid=" << pid << " ii=" << (int)ii + 1 << " ln=" << eb.size() << " acc=" << acc << "\n";
                }
                if (veil0 != 0u) {
                    std::uint64_t wbase = ((std::uint64_t)veil0 +
                        (std::uint64_t)ksd * (std::uint64_t)g_bc.mc) % kMod31;
                    if (wbase < 1ull) wbase += 2147483646ull;
                    std::uint32_t w0 = mixIdx(wbase, (std::uint64_t)((int)ii + 1));
                    std::uint32_t wa = lehmer(w0);
                    std::uint32_t wb = lehmer(wa);
                    std::uint32_t wc = lehmer(wb);
                    std::uint32_t wd = lehmer(wc);
                    std::uint32_t we = lehmer(wd);
                    std::uint32_t wf = lehmer(we);
                    std::uint32_t wg = lehmer(wf);
                    std::uint32_t wh = lehmer(wg);
                    std::uint32_t wi = lehmer(wh);
                    std::uint32_t wj = lehmer(wi);
                    if (dbgVeil && pid == 0 && ii < 6) {
                        std::fprintf(stderr, "VEIL pid%d ii%zu op%d opid%d len%zu key%u veil0%u w0%u wa%u wb%u ebpre",
                                     pid, ii, (int)op, (int)opid, eb.size(), key, veil0, w0, wa, wb);
                        for (size_t z = 0; z < eb.size(); ++z)
                            std::fprintf(stderr, " %u", (unsigned)(std::uint8_t)eb[z]);
                    }
                    std::uint8_t vt[40];
                    vt[0] = (std::uint8_t)(wa & 0xFFu);
                    vt[1] = (std::uint8_t)((wa >> 8) & 0xFFu);
                    vt[2] = (std::uint8_t)((wa >> 16) & 0xFFu);
                    vt[3] = (std::uint8_t)((wa >> 24) & 0xFFu);
                    vt[4] = (std::uint8_t)(wb & 0xFFu);
                    vt[5] = (std::uint8_t)((wb >> 8) & 0xFFu);
                    vt[6] = (std::uint8_t)((wb >> 16) & 0xFFu);
                    vt[7] = (std::uint8_t)((wb >> 24) & 0xFFu);
                    vt[8] = (std::uint8_t)(wc & 0xFFu);
                    vt[9] = (std::uint8_t)((wc >> 8) & 0xFFu);
                    vt[10] = (std::uint8_t)((wc >> 16) & 0xFFu);
                    vt[11] = (std::uint8_t)((wc >> 24) & 0xFFu);
                    vt[12] = (std::uint8_t)(wd & 0xFFu);
                    vt[13] = (std::uint8_t)((wd >> 8) & 0xFFu);
                    vt[14] = (std::uint8_t)((wd >> 16) & 0xFFu);
                    vt[15] = (std::uint8_t)((wd >> 24) & 0xFFu);
                    vt[16] = (std::uint8_t)(we & 0xFFu);
                    vt[17] = (std::uint8_t)((we >> 8) & 0xFFu);
                    vt[18] = (std::uint8_t)((we >> 16) & 0xFFu);
                    vt[19] = (std::uint8_t)((we >> 24) & 0xFFu);
                    vt[20] = (std::uint8_t)(wf & 0xFFu);
                    vt[21] = (std::uint8_t)((wf >> 8) & 0xFFu);
                    vt[22] = (std::uint8_t)((wf >> 16) & 0xFFu);
                    vt[23] = (std::uint8_t)((wf >> 24) & 0xFFu);
                    vt[24] = (std::uint8_t)(wg & 0xFFu);
                    vt[25] = (std::uint8_t)((wg >> 8) & 0xFFu);
                    vt[26] = (std::uint8_t)((wg >> 16) & 0xFFu);
                    vt[27] = (std::uint8_t)((wg >> 24) & 0xFFu);
                    vt[28] = (std::uint8_t)(wh & 0xFFu);
                    vt[29] = (std::uint8_t)((wh >> 8) & 0xFFu);
                    vt[30] = (std::uint8_t)((wh >> 16) & 0xFFu);
                    vt[31] = (std::uint8_t)((wh >> 24) & 0xFFu);
                    vt[32] = (std::uint8_t)(wi & 0xFFu);
                    vt[33] = (std::uint8_t)((wi >> 8) & 0xFFu);
                    vt[34] = (std::uint8_t)((wi >> 16) & 0xFFu);
                    vt[35] = (std::uint8_t)((wi >> 24) & 0xFFu);
                    vt[36] = (std::uint8_t)(wj & 0xFFu);
                    vt[37] = (std::uint8_t)((wj >> 8) & 0xFFu);
                    vt[38] = (std::uint8_t)((wj >> 16) & 0xFFu);
                    vt[39] = (std::uint8_t)((wj >> 24) & 0xFFu);
                    if (isaBOn) {
                        for (size_t z = 0; z < eb.size(); ++z)
                            if ((int)z != opPos)
                                eb[(size_t)z] = (char)((std::uint8_t)eb[(size_t)z] ^ vt[z]);
                        eb[(size_t)opPos] = (char)((std::uint8_t)eb[(size_t)opPos] ^ vt[(size_t)opPos]);
                    } else {
                        for (size_t z = 0; z < eb.size(); ++z)
                            eb[(size_t)z] = (char)((std::uint8_t)eb[(size_t)z] ^ vt[z]);
                    }
                }
                if (dbgIs) {
                    std::fprintf(stderr, "SRV|pid=%d|pc=%d|ln=%d|opPos=%d|eb=", pid, (int)ii + 1, (int)eb.size(), opPos);
                    for (size_t z = 0; z < eb.size(); ++z) std::fprintf(stderr, "%02x", (unsigned)(std::uint8_t)eb[z]);
                    std::fprintf(stderr, "|opid=%d|key=%u\n", opid, key);
                }
                lens[ii] = (std::uint8_t)eb.size();
                ebs[ii] = std::move(eb);
                if (isJumpOp(op)) {
                    std::uint32_t v = (std::uint32_t)(((delta + (std::int64_t)jumpMask(key, (int)ii + 1, opid) +
                        (std::int64_t)jumpDyn(key, (int)ii + 1, opid)) % kMask24 + kMask24) % kMask24);
                    {
                        std::uint8_t j0 = (std::uint8_t)((v >> 16) & 0xFFu) ^ pm.j[0];
                        std::uint8_t j1 = (std::uint8_t)((v >> 8) & 0xFFu) ^ pm.j[1];
                        std::uint8_t j2 = (std::uint8_t)(v & 0xFFu) ^ pm.j[2];
                        v = ((std::uint32_t)j0 << 16) | ((std::uint32_t)j1 << 8) | (std::uint32_t)j2;
                    }
                    jts.push_back({(int)ii + 1, v});
                }
            }
            if (std::getenv("EXF_LENSDUMP")) { static std::ofstream lf2("/tmp/lensdump.txt", std::ios::app); lf2 << "W P" << pid << " pre_lns=" << w.b.size() << "\n"; }
            const size_t niN = p.code.size();
            std::uint32_t ost = mixIdx(key, (std::uint64_t)g_bc.ikS);
            std::vector<int> ord(niN);
            for (size_t k = 0; k < niN; ++k) ord[k] = (int)k;
            for (size_t k = niN; k >= 2; --k) {
                ost = lehmer(ost);
                size_t j = (size_t)(ost % (std::uint32_t)k);
                std::swap(ord[k - 1], ord[j]);
            }
            std::string ib;
            ib.reserve(p.code.size() * 10);
            for (size_t k = 0; k < niN; ++k) {
                ib += ebs[(size_t)ord[k]];
            }
            auto nibOf = [](unsigned L) -> unsigned {
                if (L == 19u) return 0u;
                if (L == 16u) return 1u;
                if (L == 20u) return 9u;
                if (L == 21u) return 11u;
                if (L == 22u) return 12u;
                if (L == 23u) return 14u;
                if (L == 24u) return 15u;
                return L;
            };
            std::vector<unsigned> lnibs;
            lnibs.reserve(niN * 2 + 16);
            for (size_t k = 0; k < niN; ++k) {
                const unsigned L = lens[k];
                if (L == 10u || L > 24u) {
                    lnibs.push_back(10u);
                    lnibs.push_back((L >> 4) & 15u);
                    lnibs.push_back(L & 15u);
                } else {
                    lnibs.push_back(nibOf(L));
                }
            }
            {
                const size_t nn = lnibs.size();
                for (size_t k = 0; k < nn; k += 2) {
                    unsigned lo2 = lnibs[k];
                    unsigned hi2 = (k + 1 < nn) ? lnibs[k + 1] : 0u;
                    w.u1((std::uint32_t)(lo2 | (hi2 << 4)));
                }
            }
            if (std::getenv("EXF_LENSDUMP")) {
                static std::ofstream lf("/tmp/lensdump.txt", std::ios::app);
                lf << "P" << pid << " ni=" << niN << " nn=" << lnibs.size() << " lens:";
                for (size_t k = 0; k < niN; ++k) lf << " " << (unsigned)lens[k];
                lf << "\n";
            }
            static const bool lensDbg = std::getenv("EXF_LENSDBG") != nullptr;
            if (lensDbg) {
                static std::unordered_map<unsigned, long long> hist;
                for (size_t k = 0; k < niN; ++k) hist[lens[k]] += 1;
                static long long totN = 0;
                totN += (long long)niN;
                static bool dumped = false;
                if (!dumped && totN > 1500) {
                    dumped = true;
                    std::fprintf(stderr, "LENSHIST total=%lld\n", totN);
                    for (int L = 1; L <= 32; ++L) {
                        auto it = hist.find((unsigned)L);
                        if (it != hist.end() && it->second > 0)
                            std::fprintf(stderr, "  len %-3d x%-7lld %5.2f%%\n", L,
                                         it->second, 100.0 * it->second / (double)totN);
                    }
                }
            }
            if (std::getenv("EXF_LENSDUMP")) { static std::ofstream lf3("/tmp/lensdump.txt", std::ios::app); lf3 << "W P" << pid << " post_lns=" << w.b.size() << "\n"; }
            w.raw(ib);
            if (std::getenv("EXF_IBDUMP")) {
                static std::ofstream idf("/tmp/ibdump.txt", std::ios::app);
                idf << "IB key=" << key << " ni=" << niN << " ib=";
                for (size_t k = 0; k < ib.size(); ++k)
                    idf << (char)("0123456789abcdef")[ (std::uint8_t)ib[k] >> 4 ]
                       << (char)("0123456789abcdef")[ (std::uint8_t)ib[k] & 15 ];
                idf << "\n";
            }
            {
                const int dnjt = (int)rng.range(4);
                if (dnjt > 0 && niN > 0) {
                    std::vector<char> jpc(niN + 1, 0);
                    for (const auto& jtE : jts)
                        if (jtE.first >= 1 && jtE.first <= (int)niN)
                            jpc[(size_t)jtE.first] = 1;
                    for (int qd3 = 0; qd3 < dnjt; ++qd3) {
                        int rj = 1 + (int)rng.range((std::uint64_t)niN);
                        if (jpc[(size_t)rj]) continue;
                        jpc[(size_t)rj] = 1;
                        std::uint32_t dv2 = (std::uint32_t)rng.range(kMask24);
                        {
                            PcMask pj3 = pcMaskOf(key, key2, rj, bLayer, true);
                            std::uint8_t d0 = (std::uint8_t)((dv2 >> 16) & 0xFFu) ^ pj3.j[0];
                            std::uint8_t d1 = (std::uint8_t)((dv2 >> 8) & 0xFFu) ^ pj3.j[1];
                            std::uint8_t d2 = (std::uint8_t)(dv2 & 0xFFu) ^ pj3.j[2];
                            dv2 = ((std::uint32_t)d0 << 16) | ((std::uint32_t)d1 << 8) |
                                  (std::uint32_t)d2;
                        }
                        jts.push_back({rj, dv2});
                    }
                }
            }
            w.u2((std::uint32_t)jts.size());
            for (const auto& jt : jts) {
                w.u2((std::uint32_t)jt.first);
                w.u3(jt.second);
            }
            for (const auto& f : p.flat) {
                w.u4((std::uint32_t)f.first);
                w.u4((std::uint32_t)(f.second + 1));
            }
            for (size_t k = 0; k < niN; k += 8) {
                unsigned byteV = 0;
                for (unsigned bt = 0; bt < 8 && k + bt < niN; ++bt)
                    if (blkEnd[(size_t)k + bt]) byteV |= (1u << bt);
                w.u1(byteV);
            }
            tLoop += stick() - tl0;
            {
                double tp0 = stick();
                payload = azPack(w.b);
                {
                    const std::string rt9 = azUnpack(payload);
                    if (rt9.size() != w.b.size() || rt9 != w.b) {
                        payload.assign(1, '\0');
                        payload.push_back((char)((w.b.size() >> 24) & 0xFFu));
                        payload.push_back((char)((w.b.size() >> 16) & 0xFFu));
                        payload.push_back((char)((w.b.size() >> 8) & 0xFFu));
                        payload.push_back((char)(w.b.size() & 0xFFu));
                        payload += w.b;
                    }
                }
                tAz += stick() - tp0;


                if (std::getenv("EXF_NOHUFF") == nullptr &&
                    std::getenv("EXF_NOSECHUFF") == nullptr) {
                    const std::uint32_t hblk =
                        4096 + (std::uint32_t)rng.range(8192);
                    const std::string preH = payload;
                    payload = huffPack(payload, hblk, 0u);
                    if (huffUnpack(payload) != preH)
                        throw AstraError("internal: huff round-trip failed (proto " +
                                         std::to_string(pid) + ")");
                    if (std::getenv("EXF_HUFFDBG") != nullptr && pid == 0)
                        std::fprintf(stderr, "HUFFDBG pid0 pos=%d key=%u wire=%zu\n",
                                     pos, key, payload.size());
                }
                double te0 = stick();
                encryptStreamInPlace(payload, key);
                tEnc += stick() - te0;
                double ts0 = stick();
                sboxApplyInPlace(payload, sbox);
                tSbox += stick() - ts0;
                {
                    std::uint32_t snvC = mixIdx(key, g_bc.px2);
                    std::uint32_t skw[8];
                    for (int j = 1; j <= 8; ++j)
                        skw[j - 1] = luaMixMX(xor32(key, snvC), g_bc.kcb + (std::uint32_t)(j * g_bc.kcbS));
                    std::vector<std::uint8_t> cks;
                    chachaKeystreamC(skw, snvC, 0u, (std::uint32_t)payload.size(), cks);
                    for (size_t pi = 0; pi < payload.size(); ++pi)
                        payload[pi] = (char)((std::uint8_t)payload[pi] ^ cks[pi]);
                    const size_t pn2 = payload.size();
                    for (size_t pi = 0; pi < pn2; ++pi)
                        payload[pi] = (char)((std::uint8_t)payload[pi] ^ cks[pn2 - 1u - pi]);
                }
            }
            if (dbgOp && pid == 0) {
                static std::ofstream od("/tmp/opdbg.txt", std::ios::trunc);
                for (size_t kk2 = 0; kk2 < p.ks.size(); ++kk2)
                    od << "K" << (kk2 + 1) << " t " << (int)p.ks[kk2].t
                       << " n " << std::setprecision(17) << p.ks[kk2].n
                       << " sign " << (p.ks[kk2].t == VConst::NUM && std::signbit(p.ks[kk2].n) ? 1 : 0)
                       << " s " << p.ks[kk2].s << "\n";
                for (size_t ii2 = 0; ii2 < p.code.size(); ++ii2) {
                    int opid2 = out.opId[p.code[ii2].op];
                    od << (ii2 + 1) << " opid " << opid2 << " t " << p2[opid2]
                       << " lay " << layOpid[opid2] << " a " << p.code[ii2].a
                       << " b " << p.code[ii2].b << " c " << p.code[ii2].c
                       << " s " << p.code[ii2].s << " k " << p.code[ii2].k
                       << " canon " << canonOf[(size_t)opid2]
                       << " s9f a2=" << p.code[ii2].a2 << " b2=" << p.code[ii2].b2
                       << " a3=" << p.code[ii2].a3 << " b3=" << p.code[ii2].b3
                       << " a4=" << p.code[ii2].a4 << " b4=" << p.code[ii2].b4
                       << " a5=" << p.code[ii2].a5 << " b5=" << p.code[ii2].b5
                       << " a6=" << p.code[ii2].a6 << " b6=" << p.code[ii2].b6
                       << " a7=" << p.code[ii2].a7 << " b7=" << p.code[ii2].b7
                       << " a8=" << p.code[ii2].a8 << " b8=" << p.code[ii2].b8
                       << " a9=" << p.code[ii2].a9 << " b9=" << p.code[ii2].b9 << " k9=" << p.code[ii2].k9 << "\n";
                }
            }
        } else if (sl.kind == 1) {
            poolPos = pos;
            std::uint32_t poolKey = (poolBaseV + poolDelta) % kMod31;
            if (poolKey < 1u) poolKey += 2147483646u;
            poolKey = (std::uint32_t)(((std::uint64_t)poolKey + pv) % kMod31);
            if (poolKey < 1u) poolKey += 2147483646u;
            out.poolKey = poolBaseV;
            std::vector<std::string> encs(poolFrag.size());
            for (size_t gi = 0; gi < poolFrag.size(); ++gi)
                encs[(size_t)gi] = encryptStr(poolFrag[(size_t)gi], strKeyOf(poolKey, (int)gi + 1));


            std::vector<int> poolPhys(poolFrag.size());
            for (size_t i = 0; i < poolPhys.size(); ++i) poolPhys[i] = (int)i;
            if (std::getenv("EXF_NOPOOLPERM") == nullptr) {
                Rng prng(seed ^ 0xB0571E5AULL);
                for (size_t i = poolPhys.size(); i > 1; --i) {
                    size_t j = (size_t)prng.range((std::uint64_t)i);
                    std::swap(poolPhys[(size_t)i - 1], poolPhys[j]);
                }
            }
            W sp;
            sp.u2((std::uint32_t)poolFrag.size());
            if (std::getenv("EXF_NOPOOLPERM")) {

                for (size_t gi = 0; gi < poolFrag.size(); ++gi)
                    sp.u2((std::uint32_t)encs[gi].size() |
                          (fragFlag[gi] ? 0x8000u : 0u));
                for (size_t gi = 0; gi < poolFrag.size(); ++gi)
                    sp.raw(encs[gi]);
            } else {
                for (size_t r = 0; r < poolPhys.size(); ++r) {
                    size_t gi = (size_t)poolPhys[r];
                    sp.u2((std::uint32_t)encs[gi].size() |
                          (fragFlag[gi] ? 0x8000u : 0u));
                }
                for (size_t r = 0; r < poolPhys.size(); ++r)
                    sp.u2((std::uint32_t)poolPhys[r] + 1u);
                for (size_t r = 0; r < poolPhys.size(); ++r)
                    sp.raw(encs[(size_t)poolPhys[r]]);
            }
            payload = sp.b;
            for (size_t pi = 0; pi < payload.size(); ++pi) {
                KStream ks = kStreamOf(poolKey, (int)pi + 1);
                payload[(size_t)pi] =
                    (char)((std::uint8_t)payload[(size_t)pi] ^
                           (std::uint8_t)(ks.k[(size_t)(pi % 5)] ^ ks.k2[(size_t)(pi % 5)]));
            }
            sboxApplyInPlace(payload, sbox);
{
                std::uint32_t snv = mixIdx(poolKey, g_bc.px1);
                std::uint32_t skw[8];
                for (int j = 1; j <= 8; ++j)
                    skw[j - 1] = luaMixMX(poolKey ^ snv, g_bc.kcb + (std::uint32_t)(j * g_bc.kcbS));
                std::vector<std::uint8_t> cks;
                chachaKeystreamC(skw, snv, 0u, (std::uint32_t)payload.size(), cks);
                for (size_t pi = 0; pi < payload.size(); ++pi)
                    payload[(size_t)pi] = (char)((std::uint8_t)payload[(size_t)pi] ^ cks[pi]);
                const size_t pn2 = payload.size();
                for (size_t pi = 0; pi < pn2; ++pi)
                    payload[pi] = (char)((std::uint8_t)payload[pi] ^ cks[pn2 - 1u - pi]);
            }
        } else if (sl.kind == 3) {
            const int fpos = pos;
            std::uint32_t fkey = protoKeyOf(out.buildSeed, 8000 + fpos * 173);
            fkey = (std::uint32_t)(((std::uint64_t)fkey + pv) % kMod31);
            if (fkey < 1u) fkey += 2147483646u;
            const int fcnt = 2 + (int)rng.range(4);
            W fp;
            fp.u2((std::uint32_t)fcnt);
            std::vector<std::string> fencs((size_t)fcnt);
            for (int gi = 0; gi < fcnt; ++gi) {
                int flen = 6 + (int)rng.range(28);
                std::string fe;
                for (int zb = 0; zb < flen; ++zb)
                    fe.push_back((char)(33 + (int)rng.range(90)));
                fencs[(size_t)gi] = fe;
            }
            for (int gi = 0; gi < fcnt; ++gi)
                fp.u2((std::uint32_t)fencs[(size_t)gi].size());
            for (int gi = 0; gi < fcnt; ++gi)
                fp.raw(fencs[(size_t)gi]);
            payload = fp.b;
            for (size_t pi = 0; pi < payload.size(); ++pi) {
                KStream fks = kStreamOf(fkey, (int)pi + 1);
                payload[(size_t)pi] = (char)((std::uint8_t)payload[(size_t)pi] ^
                                             (std::uint8_t)fks.k[(size_t)(pi % 5)]);
            }
            sboxApplyInPlace(payload, sbox);
        } else {
            const int dpos = pos;
            std::uint32_t dkey = protoKeyOf(out.buildSeed, 9000 + pos * 131);
            dkey = (std::uint32_t)(((std::uint64_t)dkey + kd[(size_t)(dpos % (int)nprotos)] + pv) % kMod31);
            if (dkey < 1u) dkey += 2147483646u;
            std::vector<int> dp2(VOP_COUNT + 1, 0);
            protoShuffle(dp2, dkey);
            std::uint32_t dkey2 = 0;
            std::vector<int> dp2b(VOP_COUNT + 1, 0);
            if (bLayer) {
                dkey2 = key2Of(dkey, out.blobSalt);
                protoShuffle(dp2b, dkey2);
            }
            const std::uint32_t dafs0 = (dkey + g_bc.sc) % kMod31;
            const std::uint32_t dafA = 3u + lehmer(dafs0) % 247u;
            const std::uint32_t dafB = lehmer(dafs0 + g_bc.sd) % 251u;
            W w;
            w.u2((std::uint32_t)rng.range(4));
            w.u1(rng.chance(0.3) ? 1u : 0u);
            w.u1((std::uint32_t)rng.range(8));
            w.u2((std::uint32_t)rng.range(3));
            w.u2((std::uint32_t)(8 + rng.range(14)));
            w.u2((std::uint32_t)(2 + rng.range(6)));
            w.u2((std::uint32_t)rng.range(3));
            const int dni = 8 + (int)rng.range(30);
            w.u2((std::uint32_t)dni);
            w.u2((std::uint32_t)rng.range(4));
            for (int iu = 0; iu < (int)rng.range(3); ++iu) {
                w.u1((std::uint32_t)rng.range(2));
                w.u2((std::uint32_t)rng.range(40));
            }
            for (int ik = 0; ik < 2 + (int)rng.range(6); ++ik) {
                if (rng.chance(0.4) && !pool.empty()) {
                    w.u1(5);
                    w.u2((std::uint32_t)(1 + rng.range((std::uint64_t)pool.size())));
                } else {
                    w.u1(4);
                    w.u1((std::uint32_t)rng.range(2));
                    pushVarint(w, (std::uint64_t)rng.range(1000000));
                }
            }
            std::vector<int> dch;
            for (int icc = 0; icc < (int)rng.range(3); ++icc) {
                int chv = (int)rng.range((std::uint64_t)(nprotos + 2));
                dch.push_back(chv);
                w.u2((std::uint32_t)(chv + 1));
            }
            std::string dib;
            const std::uint32_t dkmv = kMaskOf(dkey, 251);
            for (int ii = 0; ii < dni; ++ii) {
                int dop;
                if (!dch.empty() && rng.chance(0.2)) dop = VOP_CLOSURE;
                else {
                    do {
                        dop = (int)rng.range((std::uint64_t)VOP_DECOY11 + 1);
                    } while ((dop >= VOP_SEPTAN && dop <= VOP_SEPTA7) ||
                             (dop >= VOP_OCTAN && dop <= VOP_OCTA7) ||
                             (dop >= VOP_NONAN && dop <= VOP_NONA6));
                }
                int dopid = out.opId[dop];
                int dob = dp2[(size_t)dopid];
                if (bLayer) dob = dp2b[(size_t)dob];
                dob = (int)(((std::uint64_t)dob * dafA + dafB) % 251u);
                VLayout dlay = (VLayout)out.opLayout[dop];
                int dlen = layoutSize(dlay);
                PcMask dpm = pcMaskOf(dkey, dkey2, ii + 1, bLayer);
                dob = (int)(((std::uint32_t)dob + dpm.saltOp) % 251u);
                int da = 1 + (int)rng.range(20);
                int dbb = (int)rng.range(20);
                int dcc = (int)rng.range(20);
                std::uint32_t dkv;
                if (dop == VOP_CLOSURE && !dch.empty())
                    dkv = (std::uint32_t)dch[(size_t)rng.range(dch.size())];
                else if (rng.chance(0.6) && !pool.empty())
                    dkv = 1 + (std::uint32_t)rng.range((std::uint64_t)pool.size());
                else
                    dkv = (std::uint32_t)rng.range(100000);
                auto dkM = [&](std::uint32_t vv) -> std::uint32_t {
                    return (vv ^ dkmv) & 0xFFFFu;
                };
                std::string deb;
                deb.push_back((char)(std::uint8_t)dob);
                auto dpb1 = [&](std::uint32_t vv) {
                    deb.push_back((char)(std::uint8_t)((vv >> 8) & 0xFFu));
                    deb.push_back((char)(std::uint8_t)(vv & 0xFFu));
                };
                auto djunk = [&](int n) {
                    for (int qj = 0; qj < n; ++qj)
                        deb.push_back((char)(std::uint8_t)rng.range(256));
                };
                switch (dlay) {
                    case VL_ABC4: deb.push_back((char)da); deb.push_back((char)dbb); deb.push_back((char)dcc); break;
                    case VL_BAC4: deb.push_back((char)dbb); deb.push_back((char)da); deb.push_back((char)dcc); break;
                    case VL_AB3: deb.push_back((char)da); deb.push_back((char)dbb); break;
                    case VL_BA3: deb.push_back((char)dbb); deb.push_back((char)da); break;
                    case VL_A2: deb.push_back((char)da); break;
                    case VL_AK3: deb.push_back((char)da); dpb1(dkM(dkv)); break;
                    case VL_KA3: dpb1(dkM(dkv)); deb.push_back((char)da); break;
                    case VL_S24:
                        deb.push_back((char)da);
                if (isJumpOp(dop)) djunk(3);
                        else {
                            std::uint32_t m2x = loadMask(dkey, ii + 1);
                            std::int64_t vv2 = ((rng.range(2000) + (std::int64_t)m2x) % kMask24 + kMask24) % kMask24;
                            deb.push_back((char)(std::uint8_t)((vv2 >> 16) & 0xFFu));
                            deb.push_back((char)(std::uint8_t)((vv2 >> 8) & 0xFFu));
                            deb.push_back((char)(std::uint8_t)(vv2 & 0xFFu));
                        }
                        break;
                    case VL_ABK5: deb.push_back((char)da); deb.push_back((char)dbb); dpb1(dkM(dkv)); break;
                    case VL_KK6: deb.push_back((char)da); dpb1(dkM(dkv)); dpb1(dkM(dbb)); break;
                    case VL_S16C5:
                        deb.push_back((char)da);
                        deb.push_back((char)dcc);
                        if (isJumpOp(dop)) djunk(2);
                        else {
                            std::uint32_t m2x = jumpMask(dkey, ii + 1, dopid) % kMask16;
                            std::int64_t vv2 = (((std::int64_t)rng.range(600) + (std::int64_t)m2x) % kMask16 + kMask16) % kMask16;
                            deb.push_back((char)(std::uint8_t)((vv2 >> 8) & 0xFFu));
                            deb.push_back((char)(std::uint8_t)(vv2 & 0xFFu));
                        }
                        break;
                    case VL_ABS24: deb.push_back((char)da); deb.push_back((char)dbb); djunk(3); break;
                    case VL_SCA7: deb.push_back((char)da); deb.push_back((char)dbb); deb.push_back((char)dcc); deb.push_back((char)(std::uint8_t)rng.range(256)); dpb1(dkM(dkv)); break;
                    case VL_SCK7: deb.push_back((char)da); dpb1(dkM(dbb)); deb.push_back((char)dcc); deb.push_back((char)(std::uint8_t)rng.range(256)); dpb1(dkM(dkv)); break;
                    case VL_ABSK7: deb.push_back((char)da); djunk(3); dpb1(dkM(dkv)); break;
                    case VL_ABS6: {
                        deb.push_back((char)da);
                        deb.push_back((char)dbb);
                        std::uint32_t m2x = loadMask(dkey, ii + 1);
                        std::int64_t vv2 = ((rng.range(2000) + (std::int64_t)m2x) % kMask24 + kMask24) % kMask24;
                        deb.push_back((char)(std::uint8_t)((vv2 >> 16) & 0xFFu));
                        deb.push_back((char)(std::uint8_t)((vv2 >> 8) & 0xFFu));
                        deb.push_back((char)(std::uint8_t)(vv2 & 0xFFu));
                        break;
                    }
                    case VL_AKK6: deb.push_back((char)da); dpb1(dkM(dkv)); dpb1(dkM(dbb)); break;
                    default: djunk(dlen - 1); break;
                }
                while ((int)deb.size() < dlen) deb.push_back((char)(std::uint8_t)rng.range(256));
                if (bLayer)
                    for (size_t zb = 1; zb < deb.size() && zb <= 8; ++zb)
                        deb[(size_t)zb] = (char)((std::uint8_t)deb[(size_t)zb] ^ dpm.b[zb - 1]);
                for (size_t zb = 0; zb < deb.size(); ++zb)
                    deb[(size_t)zb] = (char)((std::uint8_t)deb[(size_t)zb] ^ dpm.a[zb]);
                dib += deb;
            }
            w.raw(dib);
            for (int q = 0; q < 8; ++q) w.u1(0);
            const int dnj = dni / 4 + (int)rng.range(3);
            w.u2((std::uint32_t)dnj);
            for (int qd = 0; qd < dnj; ++qd) {
                int dji = 1 + (int)rng.range((std::uint64_t)dni);
                std::uint32_t dv = (std::uint32_t)((((std::int64_t)rng.range(kMask24) - (std::int64_t)(kMask24 / 2) +
                    (std::int64_t)jumpMask(dkey, dji, 0) + (std::int64_t)jumpDyn(dkey, dji, 0)) % kMask24 + kMask24) % kMask24);
                {
                    PcMask pmj = pcMaskOf(dkey, dkey2, dji, bLayer, true);
                    std::uint8_t j0 = (std::uint8_t)((dv >> 16) & 0xFFu) ^ pmj.j[0];
                    std::uint8_t j1 = (std::uint8_t)((dv >> 8) & 0xFFu) ^ pmj.j[1];
                    std::uint8_t j2 = (std::uint8_t)(dv & 0xFFu) ^ pmj.j[2];
                    dv = ((std::uint32_t)j0 << 16) | ((std::uint32_t)j1 << 8) | (std::uint32_t)j2;
                }
                w.u2((std::uint32_t)dji);
                w.u3(dv);
            }
            for (int qf = 0; qf < (int)rng.range(4); ++qf) {
                w.u4((std::uint32_t)rng.range(1000000));
                w.u4((std::uint32_t)(1 + rng.range((std::uint64_t)dni)));
            }
            {
                double tp0 = stick();
                payload = azPack(w.b);
                {
                    const std::string rt9 = azUnpack(payload);
                    if (rt9.size() != w.b.size() || rt9 != w.b) {
                        payload.assign(1, '\0');
                        payload.push_back((char)((w.b.size() >> 24) & 0xFFu));
                        payload.push_back((char)((w.b.size() >> 16) & 0xFFu));
                        payload.push_back((char)((w.b.size() >> 8) & 0xFFu));
                        payload.push_back((char)(w.b.size() & 0xFFu));
                        payload += w.b;
                    }
                }
                tAz += stick() - tp0;


                if (std::getenv("EXF_NOHUFF") == nullptr &&
                    std::getenv("EXF_NOSECHUFF") == nullptr) {
                    const std::uint32_t hblk =
                        4096 + (std::uint32_t)rng.range(8192);
                    const std::string preH = payload;
                    payload = huffPack(payload, hblk, 0u);
                    if (huffUnpack(payload) != preH)
                        throw AstraError("internal: huff round-trip failed (decoy)");
                }
                double te0 = stick();
                encryptStreamInPlace(payload, dkey);
                tEnc += stick() - te0;
                double ts0 = stick();
                sboxApplyInPlace(payload, sbox);
                tSbox += stick() - ts0;
            }
        }
        std::uint32_t salt = sectionSalt(out.blobSalt, pos);
        cs[(size_t)pos] = checksum32(payload, salt);
        secPay[(size_t)pos] = payload;
    }

    W vb;
    vb.u2((std::uint32_t)nprotos);
    for (size_t i = 0; i < nprotos; ++i) vb.u4(kd[i]);
    vb.u4(poolDelta);
    vb.u2((std::uint32_t)poolPos);
    for (size_t i = 0; i < nprotos; ++i) vb.u2((std::uint32_t)posOfProto[(size_t)i]);
    for (size_t i = 0; i < nprotos; ++i) {
        pck[i] = xor32(pck[i], pck[i] >> 11);
        pck[i] = (std::uint32_t)(((std::uint64_t)pck[i] * g_bc.cmM2 + g_bc.ivM2) & 0xFFFFFFFFull);
    }
    for (size_t i = 0; i < nprotos; ++i) vb.u4(pck[i]);
    for (size_t i = 0; i < nprotos; ++i) vb.u1((std::uint32_t)keArr[i]);
    std::string vbEnc;
    {
        std::uint32_t vk = vaultKeyOf(out.blobSalt, out.buildSeed);
        std::uint32_t vk2 = (std::uint32_t)(((std::uint64_t)vk +
            cs[(size_t)(totalMiddle + 1)]) % kMod31);
        if (vk2 < 1u) vk2 += 2147483646u;
        vbEnc = sboxApply(encryptStream(vb.b, vk2), sbox);
        cs[(size_t)(totalMiddle + 2)] =
            checksum32(vbEnc, sectionSalt(out.blobSalt, totalMiddle + 2));
    }

    if (std::getenv("EXF_RUNDBG")) {
        std::fprintf(stderr, "DBG frames:");
        for (int pos = 2; pos <= totalMiddle + 2; ++pos)
            std::fprintf(stderr, " s%d=%zu", pos, secPay[(size_t)pos].size());
        std::fprintf(stderr, " totalMiddle=%d nprotos=%zu\n", totalMiddle, nprotos);
    }
    for (int pos = 2; pos <= totalMiddle + 1; ++pos) {
        const std::string& payload = secPay[(size_t)pos];
        W fh;
        fh.u4((std::uint32_t)payload.size());
        fh.u4(cs[(size_t)pos] ^ cs[(size_t)pos + 1]);
        for (size_t q = 0; q < fh.b.size(); ++q) {
            hdrSt = lehmer(hdrSt);
            fh.b[(size_t)q] = (char)((std::uint8_t)fh.b[(size_t)q] ^ (std::uint8_t)(hdrSt & 0xFFu));
        }
        afterMeta.append(fh.b);
        afterMeta.append(payload);
    }
    {
        W fh;
        fh.u4((std::uint32_t)vbEnc.size());
        fh.u4(cs[(size_t)(totalMiddle + 2)] ^ out.blobSalt);
        for (size_t q = 0; q < fh.b.size(); ++q) {
            hdrSt = lehmer(hdrSt);
            fh.b[(size_t)q] = (char)((std::uint8_t)fh.b[(size_t)q] ^ (std::uint8_t)(hdrSt & 0xFFu));
        }
        afterMeta.append(fh.b);
        afterMeta.append(vbEnc);
    }

    W meta;
    meta.u4((std::uint32_t)(totalMiddle + 2));
    meta.u4((std::uint32_t)ir.entry);
    meta.u4((std::uint32_t)ir.protos.size());
    meta.u4((std::uint32_t)out.flush);
    meta.u4(checksum32(afterMeta, out.blobSalt));
    {
        std::string metaEnc =
            sboxApply(encryptStream(meta.b, vaultKeyOf(out.blobSalt, out.buildSeed)), sbox);
        std::uint32_t metaCk = checksum32(metaEnc, sectionSalt(out.blobSalt, 1));
        {
            std::string fv;
            {
                W fh;
                fh.u4((std::uint32_t)metaEnc.size());
                fh.u4(metaCk ^ cs[(size_t)2]);
                fv.append(fh.b);
            }
            fv.append(metaEnc);
            for (int pos = 2; pos <= totalMiddle + 1; ++pos) {
                W fh;
                fh.u4((std::uint32_t)secPay[(size_t)pos].size());
                fh.u4(cs[(size_t)pos] ^ cs[(size_t)pos + 1]);
                fv.append(fh.b);
                fv.append(secPay[(size_t)pos]);
            }
            {
                W fh;
                fh.u4((std::uint32_t)vbEnc.size());
                fh.u4(cs[(size_t)(totalMiddle + 2)] ^ out.blobSalt);
                fv.append(fh.b);
                fv.append(vbEnc);
            }
            out.foldView = fv;
        }
        W fh;
        fh.u4((std::uint32_t)metaEnc.size());
        fh.u4(metaCk ^ cs[(size_t)2]);
        for (size_t q = 0; q < fh.b.size(); ++q)
            fh.b[(size_t)q] = (char)((std::uint8_t)fh.b[(size_t)q] ^ metaHs[q]);
        out.blob = fh.b + metaEnc + afterMeta;
    }

    out.digest = checksum32(afterMeta, out.blobSalt);
    if (std::getenv("EXF_RUNDBG"))
        std::fprintf(stderr, "DBG blob=%zu foldview=%zu\n", out.blob.size(), out.foldView.size());
    if (std::getenv("EXF_NO_SIGN") == nullptr) {
        const std::uint8_t* pk = ed25519::publisherPubkey();
        std::uint32_t pkw[8];
        for (int j = 0; j < 8; ++j)
            pkw[j] = ((std::uint32_t)pk[j * 4] << 24) | ((std::uint32_t)pk[j * 4 + 1] << 16) |
                     ((std::uint32_t)pk[j * 4 + 2] << 8) | (std::uint32_t)pk[j * 4 + 3];
        std::vector<std::uint8_t> seal;
        chachaKeystreamC(pkw, out.blobSalt, 0u, 64u, seal);
        out.sig.assign(reinterpret_cast<const char*>(seal.data()), 64);
    }
    out.stringsIdx = poolPos;

    if (kvm) {
        Rng krng(seed ^ 0x6C13C0DEULL);
        const int kNop = 30;
        out.kOpIds.assign(kNop, 0);
        {
            std::vector<int> kp(kNop);
            for (int i = 0; i < kNop; ++i) kp[(size_t)i] = i + 1;
            for (int i = kNop - 1; i > 0; --i) {
                int j = (int)krng.range((std::uint64_t)(i + 1));
                std::swap(kp[(size_t)i], kp[(size_t)j]);
            }
            for (int i = 0; i < kNop; ++i) out.kOpIds[(size_t)i] = kp[(size_t)i];
        }
        out.kLay = (int)krng.range(3);
        out.kSlot = (int)krng.range(2);
        out.kW = 5 + (int)krng.range(3);
        out.kWG = 5 + (int)krng.range(3);

        enum { K_LDI, K_LDK, K_LG, K_MOV, K_ADD, K_SUB, K_MUL, K_MOD, K_ADDC,
               K_MULC, K_JMP, K_JLT, K_JGE, K_JEQ, K_ST, K_LDS, K_BOOT,
               K_HALT, K_DCY0, K_DCY1, K_XOR, K_OR, K_AND, K_SHL, K_SHR,
               K_JNE, K_NEG, K_XCHG, K_LD2, K_ST2, K_KCOUNT };
        auto isKJump = [](int op) {
            return op == K_JMP || op == K_JLT || op == K_JGE || op == K_JEQ ||
                   op == K_JNE;
        };
        struct KIns {
            int op = 0;
            int a = 0;
            int b = 0;
            int c = 0;
            int tgt = -1;
        };
        const std::uint32_t M = kMod31;
        const std::uint32_t M1 = kMod31 - 1;
        const int NREG = 24 + (int)krng.range(8);

        std::uint32_t Cg1 = 1 + (std::uint32_t)krng.range(M - 2);
        std::uint32_t vkExp = vaultKeyOf(out.blobSalt, out.buildSeed);
        std::uint32_t g1v = (vkExp + Cg1) % M;
        if (g1v < 1u) g1v += M1;
        out.kG1 = g1v;

        auto pickRegs = [&](Rng& r, int n) {
            std::vector<int> v(NREG);
            for (int i = 0; i < NREG; ++i) v[(size_t)i] = i + 1;
            for (int i = NREG - 1; i > 0; --i) {
                int j = (int)r.range((std::uint64_t)(i + 1));
                std::swap(v[(size_t)i], v[(size_t)j]);
            }
            v.resize((size_t)n);
            return v;
        };
        auto decoyTail = [&](std::vector<KIns>& p, Rng& r, std::vector<std::uint32_t>& cs) {
            std::vector<int> rg = pickRegs(r, 4);
            p.push_back({K_LDI, rg[0], (int)(1000 + r.range(60000)), 0, -1});
            p.push_back({K_LDI, rg[1], (int)(1 + r.range(900)), 0, -1});
            p.push_back({K_SUB, rg[0], rg[1], 0, -1});
            if (r.chance(0.5)) p.push_back({K_DCY0, rg[0], rg[1], 0, -1});
            else {
                cs.push_back(1 + (std::uint32_t)r.range(4294967294u));
                p.push_back({K_DCY1, rg[0], (int)cs.size(), 0, -1});
            }
            int dsel = (int)r.range(6);
            if (dsel == 0) p.push_back({K_XOR, rg[2], rg[3], 0, -1});
            else if (dsel == 1) p.push_back({K_OR, rg[2], rg[3], 0, -1});
            else if (dsel == 2) p.push_back({K_AND, rg[2], rg[3], 0, -1});
            else if (dsel == 3) p.push_back({K_SHL, rg[2], rg[3], 0, -1});
            else if (dsel == 4) { p.push_back({K_NEG, rg[2], 0, 0, -1}); p.push_back({K_XCHG, rg[2], rg[3], 0, -1}); }
            else p.push_back({K_SHR, rg[2], rg[3], 0, -1});
            p.push_back({K_XCHG, rg[0], rg[2], 0, -1});
            p.push_back({K_HALT, rg[0], 0, 0, -1});
        };

        std::vector<std::vector<KIns>> progs(5);
        std::vector<std::vector<std::uint32_t>> kcs(5);
        std::vector<int> order = {0, 1, 2, 3, 4};
        for (int i = 4; i > 0; --i) {
            int j = (int)krng.range((std::uint64_t)(i + 1));
            std::swap(order[(size_t)i], order[(size_t)j]);
        }
        out.kPA = (int)(std::find(order.begin(), order.end(), 0) - order.begin()) + 1;
        out.kPB = (int)(std::find(order.begin(), order.end(), 1) - order.begin()) + 1;
        out.kPC = (int)(std::find(order.begin(), order.end(), 2) - order.begin()) + 1;
        out.kPS = (int)(std::find(order.begin(), order.end(), 3) - order.begin()) + 1;
        out.kPK = (int)(std::find(order.begin(), order.end(), 4) - order.begin()) + 1;
        out.veilGate = 256 + (int)krng.range(768);
        out.nsf = totalMiddle + 2;

        for (int phase = 0; phase < 5; ++phase) {
            std::vector<KIns> p;
            std::vector<std::uint32_t>& cs = kcs[(size_t)phase];
            auto cidx = [&](std::uint32_t v) {
                for (size_t i = 0; i < cs.size(); ++i)
                    if (cs[i] == v) return (int)i + 1;
                cs.push_back(v);
                return (int)cs.size();
            };
            int cM = cidx(M);
            int cM1 = cidx(M1);
            std::vector<int> rg = pickRegs(krng, 23);
            int rV = rg[2], rT = rg[3], rO = rg[4];
            if (phase == 0) {
                int cVA = cidx(g_bc.va);
                int cVB = cidx(g_bc.vb2);
                int cVC = cidx(g_bc.vc);
                int cEF = cidx(envFoldSig());
                int c3 = cidx(3);
                int cCg1 = cidx(Cg1);
                int rK1 = 1, rK2 = 2, rO = 3, rV = 5, rA = 6, rG = 7;
                p.push_back({K_LG, rK1, 1, 0, -1});
                p.push_back({K_LG, rK2, 3, 0, -1});
                p.push_back({K_MOV, rV, rK1, 0, -1});
                p.push_back({K_MULC, rV, cVA, 0, -1});
                p.push_back({K_MOV, rA, rK2, 0, -1});
                p.push_back({K_MULC, rA, cVB, 0, -1});
                p.push_back({K_ADD, rV, rA, 0, -1});
                p.push_back({K_ADDC, rV, cVC, 0, -1});
                p.push_back({K_ADDC, rV, cEF, 0, -1});
                p.push_back({K_MOD, rV, cM, 0, -1});
                p.push_back({K_MOV, rA, rK2, 0, -1});
                p.push_back({K_MULC, rA, c3, 0, -1});
                p.push_back({K_ADD, rA, rK1, 0, -1});
                p.push_back({K_MOD, rA, cM, 0, -1});
                p.push_back({K_MOV, rG, rV, 0, -1});
                p.push_back({K_ADDC, rG, cCg1, 0, -1});
                p.push_back({K_MOD, rG, cM, 0, -1});
                p.push_back({K_LDI, rO, 1, 0, -1});
                int j1 = (int)p.size();
                p.push_back({K_JGE, rV, 0, rO, -1});
                p.push_back({K_ADDC, rV, cM1, 0, -1});
                int l1 = (int)p.size();
                int j2 = (int)p.size();
                p.push_back({K_JGE, rA, 0, rO, -1});
                p.push_back({K_ADDC, rA, cM1, 0, -1});
                int l2 = (int)p.size();
                int j3 = (int)p.size();
                p.push_back({K_JGE, rG, 0, rO, -1});
                p.push_back({K_ADDC, rG, cM1, 0, -1});
                int l3 = (int)p.size();
                p.push_back({K_BOOT, rV, 1 + 3 * 256, 0, -1});
                p[(size_t)j1].tgt = l1 + 1;
                p[(size_t)j2].tgt = l2 + 1;
                p[(size_t)j3].tgt = l3 + 1;
                decoyTail(p, krng, cs);
            } else if (phase == 1) {
                p.push_back({K_LDS, rV, 1, 0, -1});
                p.push_back({K_LDS, rT, 4, 0, -1});
                p.push_back({K_ADD, rV, rT, 0, -1});
                p.push_back({K_MOD, rV, cM, 0, -1});
                p.push_back({K_LDI, rO, 1, 0, -1});
                int j1 = (int)p.size();
                p.push_back({K_JGE, rV, 0, rO, -1});
                p.push_back({K_ADDC, rV, cM1, 0, -1});
                int l1 = (int)p.size();
                p.push_back({K_BOOT, rV, 5 + 256, 0, -1});
                p[(size_t)j1].tgt = l1 + 1;
                decoyTail(p, krng, cs);
            } else if (phase == 2) {
                std::uint32_t pkA = 1 + (std::uint32_t)krng.range(M - 2);
                std::uint32_t pkB = (out.poolKey + M - pkA) % M;
                if (pkB < 1u) pkB += M1;
                int cPKA = cidx(pkA);
                int cPKB = cidx(pkB);
                p.push_back({K_LDS, rV, 7, 0, -1});
                p.push_back({K_LD2, rV, cPKA, cPKB, -1});
                p.push_back({K_MOD, rV, cM, 0, -1});
                p.push_back({K_LDS, rT, 8, 0, -1});
                p.push_back({K_ADD, rV, rT, 0, -1});
                p.push_back({K_MOD, rV, cM, 0, -1});
                p.push_back({K_LDI, rO, 1, 0, -1});
                int j1 = (int)p.size();
                p.push_back({K_JGE, rV, 0, rO, -1});
                p.push_back({K_ADDC, rV, cM1, 0, -1});
                int l1 = (int)p.size();
                p.push_back({K_BOOT, rV, 9 + 256, 0, -1});
                p[(size_t)j1].tgt = l1 + 1;
                decoyTail(p, krng, cs);
            } else if (phase == 3) {
                std::uint32_t sC1 = 1 + (std::uint32_t)krng.range(46340);
                std::uint32_t sC2 = (std::uint32_t)krng.range(M - 1);
                int cC1 = cidx(sC1);
                std::uint32_t sC2a = 1 + (std::uint32_t)krng.range(M - 2);
                std::uint32_t sC2b = (sC2 + M - sC2a) % M;
                if (sC2b < 1u) sC2b += M1;
                int cC2a = cidx(sC2a);
                int cC2b = cidx(sC2b);
                p.push_back({K_LDS, rV, 12, 0, -1});
                p.push_back({K_MULC, rV, cC1, 0, -1});
                p.push_back({K_LD2, rV, cC2a, cC2b, -1});
                p.push_back({K_MOD, rV, cM, 0, -1});
                p.push_back({K_LDI, rO, 1, 0, -1});
                int j1 = (int)p.size();
                p.push_back({K_JGE, rV, 0, rO, -1});
                p.push_back({K_ADDC, rV, cM1, 0, -1});
                int l1 = (int)p.size();
                p.push_back({K_BOOT, rV, 11 + 256, 0, -1});
                p[(size_t)j1].tgt = l1 + 1;
                decoyTail(p, krng, cs);
            } else {
                int cA = cidx(g_bc.me);
                int cM6 = cidx(2147483646);
                int cM7 = cidx(kMod31);
                int cS4A = cidx(g_bc.s4a);
                int cS4B = cidx(g_bc.s4b);
                int cOne = cidx(1);
                int cM4 = cidx(g_bc.m4);
                int cSd = cidx(g_bc.sd);
                int cM31sd = cidx(kMod31 - g_bc.sd);
                int cM1 = cidx(kMod31 - 1);
                int rW = rg[5], rSh = rg[6];
                int rA2 = rg[7], rB2 = rg[8], rLO = rg[9], rKXB = rg[10], rSh2 = rg[11];
                p.push_back({K_LDI, rO, 1, 0, -1});


                int shRem = (int)g_bc.lmS;

                p.push_back({K_LDI, rSh2, 7, 0, -1});
                p.push_back({K_LDI, rLO, 255, 0, -1});
                p.push_back({K_LDI, rKXB, (int)(g_bc.lmKxb & 0xFFu), 0, -1});
                std::vector<int> rShC;
                for (int sv = 1; sv <= 11; ++sv) {
                    int rq = (int)rg[(size_t)(11 + sv)];
                    p.push_back({K_LDI, rq, sv, 0, -1});
                    rShC.push_back(rq);
                }


                auto emitShr = [&](int dst, int src, int amount) {


                    p.push_back({K_MOV, dst, src, 0, -1});
                    int rem = amount;
                    while (rem > 0) {
                        int k = rem > 11 ? 11 : rem;
                        p.push_back({K_SHR, dst, rShC[(size_t)(k - 1)], 0, -1});
                        rem -= k;
                    }
                };
                auto emitKLehmer = [&](void) {
                    if (g_bc.lmOrd == 0u) {
                        p.push_back({K_MULC, rV, cM4, 0, -1});
                        p.push_back({K_MOD, rV, cM7, 0, -1});
                        emitShr(rW, rV, (int)g_bc.lmS);
                        p.push_back({K_XOR, rV, rW, 0, -1});
                    } else {
                        emitShr(rW, rV, (int)g_bc.lmS);
                        p.push_back({K_XOR, rV, rW, 0, -1});
                        p.push_back({K_MULC, rV, cM4, 0, -1});
                        p.push_back({K_MOD, rV, cM7, 0, -1});
                    }
                    auto foldLow = [&](void) {
                        p.push_back({K_MOV, rA2, rV, 0, -1});
                        p.push_back({K_AND, rA2, rLO, 0, -1});
                        p.push_back({K_MOV, rB2, rA2, 0, -1});
                        p.push_back({K_XOR, rB2, rKXB, 0, -1});
                        p.push_back({K_SUB, rV, rA2, 0, -1});
                        p.push_back({K_ADD, rV, rB2, 0, -1});
                    };
                    if (g_bc.lmMode == 2u) foldLow();
                    if (g_bc.lmMode == 1u) p.push_back({K_ADDC, rV, cM31sd, 0, -1});
                    else p.push_back({K_ADDC, rV, cSd, 0, -1});
                    p.push_back({K_MOD, rV, cM7, 0, -1});
                    if (g_bc.lmMode == 3u) foldLow();
                    {
                        int jg = (int)p.size();
                        p.push_back({K_JGE, rV, 0, rO, -1});
                        p.push_back({K_ADDC, rV, cM1, 0, -1});
                        p[(size_t)jg].tgt = (int)p.size() + 1;
                    }
                };
                p.push_back({K_LDS, rT, 9, 0, -1});
                p.push_back({K_LDS, rV, 14, 0, -1});
                p.push_back({K_MULC, rV, cA, 0, -1});
                p.push_back({K_ADD, rV, rT, 0, -1});
                p.push_back({K_MOD, rV, cM6, 0, -1});
                emitKLehmer();
                p.push_back({K_MULC, rV, cS4A, 0, -1});
                p.push_back({K_ADDC, rV, cS4B, 0, -1});
                p.push_back({K_MOD, rV, cM6, 0, -1});
                emitKLehmer();
                p.push_back({K_MOV, rW, rV, 0, -1});
                p.push_back({K_SHR, rW, rSh2, 0, -1});
                p.push_back({K_XOR, rV, rW, 0, -1});
                p.push_back({K_MOD, rV, cM6, 0, -1});
                p.push_back({K_ADDC, rV, cOne, 0, -1});
                p.push_back({K_BOOT, rV, 16 + 256, 0, -1});
                decoyTail(p, krng, cs);
            }
            for (KIns& q : p)
                if (q.tgt < 0 && !isKJump(q.op) && q.op != K_BOOT && q.op != K_HALT &&
                    q.op != K_LD2 && q.op != K_ST2)
                    q.c = (int)krng.range(256);
            progs[(size_t)phase] = p;
        }

        out.kLayG = (int)krng.range(3);
        auto serializeKInner = [&](W& inn, int lay, int wd) {
            int ord5[3][5] = {{1, 2, 3, 4, 5}, {5, 2, 3, 1, 4}, {3, 5, 1, 4, 2}};
            int ord6[3][6] = {{1, 2, 3, 4, 5, 0}, {5, 0, 2, 3, 1, 4}, {3, 5, 0, 1, 4, 2}};
            int ord7[3][7] = {{1, 2, 3, 4, 5, 0, 0}, {5, 0, 2, 3, 1, 4, 0}, {0, 3, 5, 0, 1, 4, 2}};
            const int* ordp = wd == 5 ? ord5[lay] : wd == 6 ? ord6[lay] : ord7[lay];
            inn.u2(5);
            inn.u1((std::uint32_t)wd);
            for (int oi = 0; oi < 5; ++oi) {
                const int phase = order[(size_t)oi];
                const std::vector<KIns>& p = progs[(size_t)phase];
                const std::vector<std::uint32_t>& cs = kcs[(size_t)phase];
                std::uint32_t pkey = 1 + (std::uint32_t)krng.range(M - 2);
                inn.u2((std::uint32_t)p.size());
                inn.u2((std::uint32_t)cs.size());
                inn.u1((std::uint32_t)NREG);
                inn.u4(pkey);
                for (std::uint32_t cv : cs) inn.u4(cv);
                for (size_t pc = 1; pc <= p.size(); ++pc) {
                    const KIns& q = p[(size_t)(pc - 1)];
                    int opid = out.kOpIds[(size_t)q.op];
                    int b16;
                    if (isKJump(q.op)) {
                        int delta = q.tgt - ((int)pc + 1);
                        std::uint32_t jm = kMaskOf(pkey, (int)pc);
                        b16 = (int)(((delta + (std::int64_t)jm) % kMask16 + kMask16) % kMask16);
                    } else {
                        b16 = q.b & 0xFFFFu;
                    }
                    int x8a = (out.kSlot == 0) ? q.a : q.c;
                    int x8c = (out.kSlot == 0) ? q.c : q.a;
                    unsigned char fv[6];
                    fv[0] = (unsigned char)krng.range(256);
                    fv[1] = (unsigned char)opid;
                    fv[2] = (unsigned char)x8a;
                    fv[3] = (unsigned char)((b16 >> 8) & 0xFFu);
                    fv[4] = (unsigned char)(b16 & 0xFFu);
                    fv[5] = (unsigned char)x8c;
                    unsigned char f[7];
                    for (int z = 0; z < wd; ++z) f[z] = fv[ordp[z]];
                    KStream ks5 = kStreamOf(pkey, (int)pc);
                    for (int z = 0; z < wd; ++z) f[z] = (unsigned char)(f[z] ^ ks5.k[z]);
                    for (int z = 0; z < wd; ++z) inn.u1(f[z]);
                }
            }
        };
        W inner;
        double tk0 = stick();
        serializeKInner(inner, out.kLay, out.kW);
        W innerG;
        serializeKInner(innerG, out.kLayG, out.kWG);
        tKvm += stick() - tk0;

        const int kNsec = 3;
        auto buildKFrames = [&](const std::string& realPayload, int& sidxOut,
                                std::string& framesOut, std::string& plainOut) {
            int realAt = (int)krng.range(kNsec);
            sidxOut = realAt + 1;
            std::vector<std::string> payloads(kNsec);
            payloads[(size_t)realAt] = realPayload;
            for (int i = 0; i < kNsec; ++i) {
                if (i == realAt) continue;
                int dl = 24 + (int)krng.range(40);
                for (int q = 0; q < dl; ++q)
                    payloads[(size_t)i].push_back(
                        (char)(std::uint8_t)krng.range(256));
            }
            std::string frames;
            std::string plain;
            std::uint32_t hdrSt2 = mixIdx(out.blobSalt, 4444ull);
            for (int i = 0; i < kNsec; ++i) {
                std::string pay = encryptStream(
                    payloads[(size_t)i], kSectKeyOf(out.blobSalt, out.buildSeed, i + 1, envF));
                std::uint32_t salt = sectionSalt(out.blobSalt, i + 1);
                W fh;
                fh.u4((std::uint32_t)pay.size());
                fh.u4(checksum32(pay, salt));
                plain.append(fh.b);
                plain.append(pay);
                for (size_t q = 0; q < fh.b.size(); ++q) {
                    hdrSt2 = lehmer(hdrSt2);
                    fh.b[(size_t)q] = (char)((std::uint8_t)fh.b[(size_t)q] ^ (std::uint8_t)(hdrSt2 & 0xFFu));
                }
                frames.append(fh.b);
                frames.append(pay);
            }
            framesOut = frames;
            plainOut = plain;
        };
        double tf0 = stick();
        buildKFrames(inner.b, out.kSIdx, out.kblob, out.kFoldView);
        buildKFrames(innerG.b, out.kSIdxG, out.ghostBlob, out.kFoldViewG);
        tKvm += stick() - tf0;

        if (std::getenv("EXF_INNER_DBG")) {
            std::ofstream inf(std::getenv("EXF_INNER_DBG"), std::ios::binary);
            inf << inner.b;
        }
        if (std::getenv("EXF_KDBG")) {
            std::ofstream kf(std::getenv("EXF_KDBG"), std::ios::binary);
            kf << out.kblob;
            std::cerr << "kSlot=" << out.kSlot << " kLay=" << out.kLay
                      << " kSIdx=" << out.kSIdx
                      << " kPA=" << out.kPA << " kPB=" << out.kPB
                      << " kPC=" << out.kPC << " kPS=" << out.kPS
                      << " kPK=" << out.kPK << " kG1=" << out.kG1 << "\n";
            std::cerr << "sectKeys:"
                      << " k1=" << kSectKeyOf(out.blobSalt, out.buildSeed, 1, envF)
                      << " k2=" << kSectKeyOf(out.blobSalt, out.buildSeed, 2, envF)
                      << " k3=" << kSectKeyOf(out.blobSalt, out.buildSeed, 3, envF)
                      << " salt=" << out.blobSalt << " seed=" << out.buildSeed
                      << " csMid=" << cs[(size_t)(totalMiddle + 1)]
                      << " csVb=" << cs[(size_t)(totalMiddle + 2)] << "\n";
            for (int c = 0; c < kNop; ++c)
                std::cerr << "canon" << c << "->" << out.kOpIds[(size_t)c] << "\n";
            for (int phase = 0; phase < 5; ++phase) {
                std::cerr << "prog" << phase << ":\n";
                for (size_t pc2 = 1; pc2 <= progs[(size_t)phase].size(); ++pc2) {
                    const KIns& q = progs[(size_t)phase][(size_t)(pc2 - 1)];
                    std::cerr << "  " << pc2 << ": op=" << q.op << " a=" << q.a
                              << " b=" << q.b << " c=" << q.c << " tgt=" << q.tgt << "\n";
                }
            }
        }
    }

    double s1 = stick();
    if (std::getenv("EXF_DUMP_BLOB")) {
        std::ofstream df(std::getenv("EXF_DUMP_BLOB"), std::ios::binary);
        df << out.blob;
    }
    double s2 = stick();


    for (const VProto& p : ir.protos) {
        for (const VInstr& in : p.code) {
            if (in.op >= 0 && in.op < 256)
                out.usedCanon[(size_t)in.op] = 1;
        }
    }
    if (stiming) {
        std::fprintf(stderr, "TIME3 protoLoop=%.1f packFinal=%.1f | instr=%.1f az=%.1f enc=%.1f sbox=%.1f kvm=%.1f\n",
                     s1 - s0, s2 - s1, tLoop, tAz, tEnc, tSbox, tKvm);
    }
    return out;
}

}
}
