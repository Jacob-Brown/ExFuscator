/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/vm/VmEmitter.hpp"
#include "astra/vm/VmMath.hpp"
#include <chrono>
#include <cstdio>

#include "astra/NameGen.hpp"
#include "astra/vm/VmPack.hpp"

#include "astra/encode/EncodingService.hpp"

#include "astra/vm/Ed25519.hpp"
#include "astra/vm/LuaCryptoConsts.hpp"

#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <unordered_set>

#include "astra/vm/VmCrypto.hpp"
#include "astra/vm/EnvLock.hpp"

namespace astra {
namespace vm {

static std::string vmTexture(const std::string& in, Rng& rng) {
    auto idch = [](char x) {
        return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
               (x >= '0' && x <= '9') || x == '_';
    };
    auto isKw = [](const std::string& t) {
        static const char* kws[] = {"and", "break", "do", "else", "elseif", "end",
            "false", "for", "function", "if", "in", "local", "nil", "not", "or",
            "repeat", "return", "then", "true", "until", "while"};
        for (const char* k : kws)
            if (t == k) return true;
        return false;
    };
    auto isEnder = [&](const std::string& t) {
        if (t.empty()) return false;
        if (t == "end" || t == "true" || t == "false" || t == "nil") return true;
        if (t == ")" || t == "]" || t == "}" || t == "\"") return true;
        if (t[0] == '"' || t[0] == '\'') return true;
        if (!isKw(t) && idch(t[0])) return true;
        return false;
    };
    std::string o;
    o.reserve(in.size() * 2);
    std::vector<char> st;
    std::string prev = "\x01";
    bool exprDone = false;
    bool cap = false;
    bool pendingWs = false;
    bool justSemi = false;
    size_t baseFrames = 0;
    std::string rhs;
    size_t i = 0, n = in.size();
    auto blkTop = [&]() {
        if (st.empty()) return true;
        char t = st.back();
        return t == 'F' || t == 'D' || t == 'T' || t == 'R';
    };
    auto atBase = [&]() {
        return cap && blkTop() && st.size() == baseFrames && exprDone;
    };
    auto put = [&](const std::string& s) {
        if (pendingWs) {
            pendingWs = false;
            if (!justSemi && !s.empty()) {
                char pv = cap ? (rhs.empty() ? ' ' : rhs.back()) : (o.empty() ? ' ' : o.back());
                if (idch(pv) && idch(s[0])) { if (cap) rhs += ' '; else o += ' '; }
            }
        }
        justSemi = false;
        if (cap) rhs += s; else o += s;
    };
    auto flushRhs = [&]() {
        pendingWs = false;
        justSemi = false;
        if (!cap || rhs.empty()) { cap = false; rhs.clear(); return; }
        cap = false;
        int dep = 2;
        int r = (int)rng.range(100);
        if (r < 18) dep = 3;
        else if (r >= 94) dep = 1;
        for (int q = 0; q < dep; ++q) o += '(';
        o += rhs;
        for (int q = 0; q < dep; ++q) o += ')';
        rhs.clear();
        prev = ")";
        exprDone = true;
    };
    auto insertSep = [&]() {
        if (!cap && blkTop() && isEnder(prev) && !o.empty()) {
            pendingWs = false;
            o += ';';
            justSemi = true;
            prev = ";";
        }
    };
    auto skipWs = [&](size_t from) {
        size_t j = from;
        while (j < n && (in[j] == ' ' || in[j] == '\t' || in[j] == '\r' || in[j] == '\n')) ++j;
        return j;
    };
    auto nextNw = [&](size_t from) {
        size_t j = skipWs(from);
        return j < n ? in[j] : (char)0;
    };

    static const std::string kCryB = "\"\\251\\252\\249\\248\"";
    static const std::string kCryE = "\"\\247\\246\\245\\244\"";
    while (i < n) {
        if (in.compare(i, kCryB.size(), kCryB) == 0) {
            size_t j = in.find(kCryE, i + kCryB.size());
            if (j == std::string::npos) j = n; else j += kCryE.size();
            flushRhs();
            cap = false;
            rhs.clear();
            o.append(in, i, j - i);
            i = j;
            exprDone = true;
            prev = "\"";
            continue;
        }
        char c = in[i];
        if (c == '-' && i + 1 < n && in[i + 1] == '-') {
            size_t j = i;
            while (j < n && in[j] != '\n') ++j;
            i = j;
            continue;
        }
        if (c == '"' || c == '\'') {
            size_t j = i + 1;
            while (j < n) {
                if (in[j] == '\\') { j += 2; continue; }
                if (in[j] == c) { ++j; break; }
                ++j;
            }
            if (j > n) j = n;
            put(in.substr(i, j - i));
            i = j;
            exprDone = true;
            prev = "\"";
            continue;
        }
        if (idch(c)) {
            size_t j = i;
            while (j < n && idch(in[j])) ++j;
            std::string tok = in.substr(i, j - i);
            i = j;
            if (tok == "function") {
                if (atBase()) flushRhs();
                insertSep();
                put("function");
                st.push_back('F');
                size_t j = skipWs(i);
                if (!(j < n && in[j] == '(')) {
                    while (j < n && (idch(in[j]) || in[j] == '.' || in[j] == ':')) ++j;
                    j = skipWs(j);
                }
                if (j < n && in[j] == '(') {
                    int d = 0;
                    while (j < n) {
                        if (in[j] == '(') ++d;
                        else if (in[j] == ')') { --d; ++j; if (d == 0) break; continue; }
                        ++j;
                    }
                }
                put(in.substr(i, j - i));
                i = j;
                exprDone = false;
                prev = "\x02";
                continue;
            }
            if (tok == "local") {
                if (atBase()) flushRhs();
                insertSep();
                put("local");
                size_t j = skipWs(i);
                int names = 0;
                bool eq = false;
                bool kwName = false;
                size_t rhsStart = n;
                size_t j2 = j;
                while (j2 < n && idch(in[j2])) {
                    size_t k = j2;
                    while (k < n && idch(in[k])) ++k;
                    std::string nm = in.substr(j2, k - j2);
                    if (isKw(nm)) { kwName = true; break; }
                    ++names;
                    size_t j3 = skipWs(k);
                    if (j3 < n && in[j3] == ',') { j2 = skipWs(j3 + 1); continue; }
                    if (j3 < n && in[j3] == '=' && (j3 + 1 >= n || in[j3 + 1] != '=')) {
                        eq = true;
                        rhsStart = skipWs(j3 + 1);
                    }
                    break;
                }
                if (!kwName && eq && names == 1 && !cap) {
                    put(in.substr(i, rhsStart - i));
                    cap = true;
                    baseFrames = st.size();
                    rhs.clear();
                    i = rhsStart;
                } else {
                    if (j > i) put(in.substr(i, j - i));
                    i = j;
                }
                exprDone = false;
                prev = "\x02";
                continue;
            }
            if (tok == "if" || tok == "while" || tok == "for" || tok == "repeat" ||
                tok == "return" || tok == "break" || tok == "continue") {
                if (atBase()) flushRhs();
                insertSep();
                put(tok);
                if (tok == "repeat") st.push_back('R');
                if (tok == "while" || tok == "for") st.push_back('W');
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "then") {
                st.push_back('T');
                put(tok);
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "do") {
                if (!st.empty() && st.back() == 'W') {
                    st.pop_back();
                    put(tok);
                    st.push_back('D');
                } else {
                    if (atBase()) flushRhs();
                    insertSep();
                    st.push_back('D');
                    put(tok);
                }
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "else") {


                if (cap && exprDone && st.size() == baseFrames) flushRhs();
                if (!st.empty() && st.back() == 'T') { st.pop_back(); st.push_back('T'); }
                put(tok);
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "elseif") {
                if (cap && exprDone && st.size() == baseFrames) flushRhs();
                if (!st.empty() && st.back() == 'T') st.pop_back();
                put(tok);
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "until") {
                if (cap && exprDone && st.size() == baseFrames) flushRhs();
                if (!st.empty() && st.back() == 'R') st.pop_back();
                put(tok);
                exprDone = false;
                prev = tok;
                continue;
            }
            if (tok == "end") {
                if (cap) {


                    bool rhsOwnsEnd = !st.empty() && st.size() > baseFrames &&
                                      (st.back() == 'F' || st.back() == 'D' || st.back() == 'T');
                    if (rhsOwnsEnd) {
                        if (pendingWs) {
                            pendingWs = false;
                            if (!justSemi && !rhs.empty() && idch(rhs.back())) rhs += ' ';
                        }
                        justSemi = false;
                        rhs += "end";
                        st.pop_back();
                        exprDone = true;
                        if (atBase()) flushRhs();
                        else prev = "end";
                        continue;
                    }
                    flushRhs();
                }
                put("end");
                if (!st.empty() && (st.back() == 'F' || st.back() == 'D' || st.back() == 'T'))
                    st.pop_back();
                char nc = nextNw(i);
                if (nc != ')' && nc != '}' && nc != ']' && nc != ',' && nc != ';' &&
                    nc != '.' && nc != ':' && nc != 0) {
                    o += ';';
                    justSemi = true;
                    prev = ";";
                } else {
                    prev = "end";
                }
                continue;
            }
            if (tok == "and" || tok == "or" || tok == "not" || tok == "in") {
                put(tok);
                exprDone = false;
                prev = tok;
                continue;
            }
            if (atBase()) flushRhs();
            insertSep();
            put(tok);
            exprDone = true;
            prev = tok;
            continue;
        }
        char c2 = (i + 1 < n) ? in[i + 1] : (char)0;
        std::string tok;
        size_t nl = 1;
        if (c == '.' && c2 == '.' && i + 2 < n && in[i + 2] == '.') {
            tok = "...";
            nl = 3;
        } else if ((c == '=' && c2 == '=') || (c == '~' && c2 == '=') ||
                   (c == '<' && c2 == '=') || (c == '>' && c2 == '=')) {
            tok = in.substr(i, 2);
            nl = 2;
        } else if (c == '.' && c2 == '.') {
            tok = "..";
            nl = 2;
        } else {
            tok = std::string(1, c);
        }
        i += nl;
        if (tok == "," || tok == ";") {
            if (atBase()) flushRhs();
            pendingWs = false;
            put(tok);
            if (tok == ";") justSemi = true;
            exprDone = false;
            prev = tok;
            continue;
        }
        if (tok == "(") { st.push_back('P'); put(tok); exprDone = false; prev = tok; continue; }
        if (tok == "[") { st.push_back('B'); put(tok); exprDone = false; prev = tok; continue; }
        if (tok == "{") { st.push_back('C'); put(tok); exprDone = false; prev = tok; continue; }
        if (tok == ")") {
            if (!st.empty() && st.back() == 'P') st.pop_back();
            pendingWs = false;
            put(tok);
            exprDone = true;
            prev = tok;
            continue;
        }
        if (tok == "]") {
            if (!st.empty() && st.back() == 'B') st.pop_back();
            pendingWs = false;
            put(tok);
            exprDone = true;
            prev = tok;
            continue;
        }
        if (tok == "}") {
            if (!st.empty() && st.back() == 'C') st.pop_back();
            pendingWs = false;
            put(tok);
            exprDone = true;
            prev = tok;
            continue;
        }
        if (tok.size() == 1 && (tok[0] == ' ' || tok[0] == '\n' || tok[0] == '\t' || tok[0] == '\r')) {
            pendingWs = true;
            continue;
        }


        if (cap && exprDone && st.size() == baseFrames) flushRhs();
        put(tok);
        exprDone = (tok == "...");
        prev = tok;
        continue;
    }
    if (cap) flushRhs();
    return o;
}

struct GenHole {
    std::uint32_t value;
    std::string dec;
    int idx;
};

static std::string genesisHolePass(
    const std::string& src,
    const std::vector<GenHole>& holes,
    const std::string& holeFn) {
    if (holes.empty()) return src;


    std::unordered_map<unsigned long long, int> byDec;
    for (const GenHole& h : holes) {
        unsigned long long v = 0;
        bool ok = !h.dec.empty() && h.dec.size() <= 10;
        for (char c : h.dec) {
            if (c < '0' || c > '9') { ok = false; break; }
            v = v * 10ull + (unsigned long long)(c - '0');
        }
        if (ok) byDec[v] = h.idx;
    }
    auto idch = [](char x) {
        return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
               (x >= '0' && x <= '9') || x == '_';
    };
    char numbuf[16];
    std::string o;
    o.reserve(src.size() + 512);
    bool inStr = false;
    char q = 0;
    size_t i = 0;
    const size_t n = src.size();
    while (i < n) {
        char c = src[i];
        if (inStr) {
            o.push_back(c);
            if (c == '\\') {
                if (i + 1 < n) o.push_back(src[i + 1]);
                i += 2;
                continue;
            }
            if (c == q) inStr = false;
            ++i;
            continue;
        }
        if (c == '"' || c == '\'') {
            inStr = true;
            q = c;
            o.push_back(c);
            ++i;
            continue;
        }
        if (c >= '0' && c <= '9') {
            size_t j = i;
            while (j < n && src[j] >= '0' && src[j] <= '9') ++j;
            char pv = i > 0 ? src[i - 1] : 0;
            char nx = j < n ? src[j] : 0;
            bool bnd = !((pv && (idch(pv) || pv == '.')) ||
                         (nx && (idch(nx) || nx == '.')));
            bool hit = false;
            if (bnd && j - i <= 10) {
                unsigned long long v = 0;
                for (size_t t2 = i; t2 < j; ++t2)
                    v = v * 10ull + (unsigned long long)(src[t2] - '0');
                auto it = byDec.find(v);
                if (it != byDec.end()) {
                    o += holeFn + "(" +
                         std::string(numbuf, (size_t)std::snprintf(
                                         numbuf, sizeof(numbuf), "%d", it->second)) +
                         ")";
                    hit = true;
                }
            }
            if (!hit) o.append(src, i, j - i);
            i = j;
            continue;
        }
        o.push_back(c);
        ++i;
    }
    return o;
}

static std::string emitGenesisFile(const std::string& payloadSrc,
                                   const std::vector<GenHole>& holes,
                                   const std::string& holeFn,
                                   const std::string& s2EnvName,
                                   const std::string& s2EnvLit,
                                   NameGen& ng, Rng& rng) {
    const std::uint32_t M31 = 2147483647u;
    std::string calpha;
    for (int c = 33; c <= 126; ++c)
        if (c != 34 && c != 92 && c != 64) calpha.push_back((char)c);

    std::string comp = azPack(payloadSrc);

    if (std::getenv("EXF_SIZEDBG") != nullptr)
        std::fprintf(stderr, "SIZEDBG payload=%zu comp=%zu ratio=%.3f\n",
                     payloadSrc.size(), comp.size(),
                     comp.size() > 0 ? (double)comp.size() / (double)payloadSrc.size() : 0.0);

    int wire[11];
    for (int i2 = 0; i2 < 11; ++i2) wire[i2] = i2;
    for (int i2 = 10; i2 > 0; --i2) {
        int j2 = (int)rng.range((std::uint32_t)(i2 + 1));
        std::swap(wire[i2], wire[j2]);
    }

    std::uint32_t ksA = 1000003u + 2u * (std::uint32_t)rng.range(500000u);
    std::uint32_t ksB = (std::uint32_t)rng.range(4294967295u);
    std::uint32_t ksSeed = 1u + (std::uint32_t)rng.range(M31 - 2u);
    std::uint32_t ordSeed = 1u + (std::uint32_t)rng.range(M31 - 2u);


    std::uint32_t glm = 0;
    for (int t5 = 0; t5 < 4096; ++t5) {
        std::uint32_t cand = 1000003u + 2u * (std::uint32_t)rng.range(107300000u);
        if (cand % 3u && cand % 5u && cand % 7u && cand % 11u && cand % 31u &&
            cand % 151u && cand % 331u) {
            glm = cand;
            break;
        }
    }
    if (!glm) glm = 1103515245u;
    const std::uint32_t gad = 1u + (std::uint32_t)rng.range(M31 - 2u);
    std::uint32_t rseed[4];
    for (int i2 = 0; i2 < 4; ++i2)
        rseed[i2] = 1u + (std::uint32_t)rng.range(M31 - 2u);

    int feedLen = 320 + 64 * (int)rng.range(8);
    std::string feed;
    feed.reserve((size_t)feedLen);
    for (int i2 = 0; i2 < feedLen; ++i2)
        feed.push_back((char)(rng.range(256)));
    std::string fbs = b85Encode(feed, calpha);

    int hn = (int)holes.size();
    std::string prog;
    std::uint32_t R[4] = {rseed[0], rseed[1], rseed[2], rseed[3]};
    std::vector<std::uint32_t> trOp, trRa, trC;
    std::vector<std::array<std::uint32_t, 4>> trR;
    auto putOp = [&](int semantic, int ra, std::uint32_t C) {
        prog.push_back((char)(wire[semantic] * 16 + ra));
        prog.push_back((char)(C & 0xFFu));
        prog.push_back((char)((C >> 8) & 0xFFu));
        prog.push_back((char)((C >> 16) & 0xFFu));
        prog.push_back((char)((C >> 24) & 0xFFu));
        trOp.push_back((std::uint32_t)semantic);
        trRa.push_back((std::uint32_t)ra);
        trC.push_back(C);
        trR.push_back({R[0], R[1], R[2], R[3]});
    };
    int nop = 64 + (int)rng.range(48);
    for (int i2 = 0; i2 < nop; ++i2) {
        int pick = (int)rng.range(100);
        int ra = (int)rng.range(4);
        if (pick < 10) {
            std::uint32_t C = rng.range(2147483646u);
            putOp(0, ra, C);
            R[ra] = C % M31;
        } else if (pick < 26) {
            std::uint32_t C = rng.range(2147483646u);
            putOp(1, ra, C);
            R[ra] = (R[ra] + C % M31) % M31;
        } else if (pick < 34) {
            std::uint32_t C = rng.range(2147483646u);
            putOp(2, ra, C);
            std::int64_t t = (std::int64_t)R[ra] - (std::int64_t)(C % M31);
            if (t < 0) t += M31;
            R[ra] = (std::uint32_t)t;
        } else if (pick < 46) {
            std::uint32_t C = rng.range(2147483646u);
            putOp(3, ra, C);
            std::uint32_t c9 = C % M31;
            std::uint64_t lo = R[ra] % 65536u, hi = R[ra] / 65536u;
            R[ra] = (std::uint32_t)((lo * c9 + (hi * c9 % M31) * 65536ull) % M31);
        } else if (pick < 58) {
            int rb = (int)rng.range(4);
            putOp(4, ra, (std::uint32_t)rb);
            R[ra] = (R[ra] + R[rb]) % M31;
        } else if (pick < 66) {
            int rb = (int)rng.range(4);
            putOp(5, ra, (std::uint32_t)rb);
            std::uint32_t c9 = R[rb];
            std::uint64_t lo = R[ra] % 65536u, hi = R[ra] / 65536u;
            R[ra] = (std::uint32_t)((lo * c9 + (hi * c9 % M31) * 65536ull) % M31);
        } else if (pick < 76) {
            int rb = (int)rng.range(4);
            putOp(6, ra, (std::uint32_t)rb);
            R[ra] = R[ra] ^ R[rb];
        } else if (pick < 84) {
            std::uint32_t C = rng.range(2147483646u);
            putOp(7, ra, C);
            R[ra] = R[ra] ^ (C % M31);
        } else if (pick < 94) {
            int rb = (int)rng.range(4);
            std::uint32_t C = (std::uint32_t)rb |
                              ((std::uint32_t)rng.range(134217728u) << 2);
            putOp(8, ra, C);
            R[ra] = (std::uint32_t)(unsigned char)fbs[(size_t)(
                R[rb] % fbs.size())];
        } else {
            putOp(9, ra, 0);
            std::uint64_t lo = R[ra] % 65536u, hi = R[ra] / 65536u;
            R[ra] = (std::uint32_t)((lo * glm +
                                     (hi * glm % M31) * 65536ull +
                                     gad) % M31);
        }
    }
    for (int i2 = 0; i2 < hn + 2; ++i2) {
        int rr = (int)rng.range(4);
        std::uint32_t target = i2 < hn ? holes[(size_t)i2].value
                                       : (i2 == hn ? ksSeed : ordSeed);
        std::uint32_t C = R[rr] ^ target;
        putOp(7, rr, C);
        R[rr] = R[rr] ^ (C % M31);
        putOp(10, rr, (std::uint32_t)(i2 + 1));
    }

    std::string prs = b85Encode(prog, calpha);

    int F = 3 + (int)rng.range(4);
    if (comp.size() < 96) F = 1;
    std::vector<std::uint64_t> w((size_t)F);
    std::uint64_t wsum = 0;
    for (int i2 = 0; i2 < F; ++i2) {
        w[(size_t)i2] = 1 + rng.range(1000);
        wsum += w[(size_t)i2];
    }
    std::vector<size_t> szs((size_t)F, 0);
    size_t acc2 = 0;
    for (int i2 = 0; i2 < F; ++i2) {
        szs[(size_t)i2] = (size_t)((std::uint64_t)comp.size() * w[(size_t)i2] / wsum);
        acc2 += szs[(size_t)i2];
    }
    szs[(size_t)F - 1] += comp.size() - acc2;
    std::vector<std::string> pieces((size_t)F);
    size_t off2 = 0;
    for (int i2 = 0; i2 < F; ++i2) {
        pieces[(size_t)i2] = comp.substr(off2, szs[(size_t)i2]);
        off2 += szs[(size_t)i2];
    }
    std::vector<int> perm((size_t)F);
    for (int i2 = 0; i2 < F; ++i2) perm[(size_t)i2] = i2;
    std::uint32_t ost = ordSeed % M31;
    for (int i2 = F; i2 >= 2; --i2) {
        std::uint64_t lo = ost % 65536u, hi = ost / 65536u;
        ost = (std::uint32_t)((lo * glm +
                               (hi * glm % M31) * 65536ull +
                               gad) % M31);
        if (ost < 1u) ost += M31 - 1u;
        int j2 = (int)(ost % (std::uint32_t)i2);
        std::swap(perm[(size_t)i2 - 1], perm[(size_t)j2]);
    }
    std::vector<std::string> frag((size_t)F);

    std::uint32_t st = ksSeed;
    std::string cip = comp;
    for (size_t i2 = 0; i2 < cip.size(); ++i2) {
        st = (st * ksA + ksB) % 4294967296u;
        cip[i2] = (char)((std::uint8_t)cip[i2] ^
                         (std::uint8_t)((st >> 24) & 0xFFu));
    }
    off2 = 0;
    for (int i2 = 0; i2 < F; ++i2) {
        size_t o3 = 0;
        for (int q2 = 0; q2 < perm[(size_t)i2]; ++q2) o3 += szs[(size_t)q2];
        frag[(size_t)i2] = b85Encode(
            cip.substr(o3, szs[(size_t)perm[(size_t)i2]]), calpha);
        off2 += szs[(size_t)i2];
    }

    std::string dbg;
    (void)dbg;
    if (std::getenv("EXF_GEN_DEBUG")) {
        {
            std::ofstream hf("/tmp/gen_H.txt");
            for (const GenHole& h : holes)
                hf << h.idx << "=" << h.value << "\n";
            hf << (hn + 1) << "=" << ksSeed << "\n";
            hf << (hn + 2) << "=" << ordSeed << "\n";
        }
        {
            std::ofstream kf("/tmp/gen_ks.txt");
            kf << ksSeed << " " << ordSeed << " " << ksA << " " << ksB
               << " " << F << "\nperm";
            for (int i2 = 0; i2 < F; ++i2) kf << " " << perm[(size_t)i2];
            kf << "\nsizes";
            for (int i2 = 0; i2 < F; ++i2) kf << " " << szs[(size_t)i2];
            kf << "\n";
        }
        {
            std::ofstream pf("/tmp/gen_payload.txt", std::ios::binary);
            pf << payloadSrc;
        }
        {
            std::ofstream bf("/tmp/gen_prog.bin", std::ios::binary);
            bf << prog;
        }
        {
            std::ofstream ff("/tmp/gen_feed.bin", std::ios::binary);
            ff << feed;
        }
        {
            std::ofstream cf("/tmp/gen_comp.bin", std::ios::binary);
            cf << comp;
        }
        {
            std::ofstream xf("/tmp/gen_cip.bin", std::ios::binary);
            xf << cip;
        }
        {
            std::ofstream tf("/tmp/gen_trace.txt");
            tf << "seeds";
            for (int i2 = 0; i2 < 4; ++i2) tf << " " << rseed[i2];
            tf << "\n";
            for (size_t i2 = 0; i2 < trOp.size(); ++i2)
                tf << trOp[i2] << " " << trRa[i2] << " " << trC[i2] << " "
                   << trR[i2][0] << " " << trR[i2][1] << " " << trR[i2][2]
                   << " " << trR[i2][3] << "\n";
        }
    }

    auto nN = [&ng]() { return ng.next(); };
    auto seedExpr = [&](std::uint32_t v) {
        int f2 = (int)rng.range(3);
        if (f2 == 0) {
            std::uint32_t a1 = 1 + rng.range(1000000u);
            std::int64_t c2 = (std::int64_t)v - (std::int64_t)a1;
            return "(" + std::to_string(a1) + (c2 < 0 ? "-" : "+") +
                   std::to_string(c2 < 0 ? -c2 : c2) + ")";
        } else if (f2 == 1) {
            std::uint32_t a1 = 2 + rng.range(46339u);
            std::uint64_t prod = (std::uint64_t)a1 * a1;
            std::int64_t c2 = (std::int64_t)v - (std::int64_t)prod;
            return "(" + std::to_string(a1) + "*" + std::to_string(a1) +
                   (c2 < 0 ? "-" : "+") + std::to_string(c2 < 0 ? -c2 : c2) + ")";
        }
        std::uint32_t b1 = 3 + rng.range(99991u);
        std::int64_t c1 = 1 + (std::int64_t)rng.range(99991u);
        std::int64_t a1 = (std::int64_t)v - (std::int64_t)b1 * c1;
        return "(" + std::to_string(a1) + "+" + std::to_string(b1) + "*" +
               std::to_string(c1) + ")";
    };

    std::string vSby = nN(), vSch = nN(), vSsub = nN(), vScat = nN(),
        vFlr = nN(), vD92 = nN(), vXt = nN(), vXrf = nN(), vFb = nN(),
        vPrs = nN(), vStor = nN(), vH = nN(), vPb = nN(), vR = nN(),
        vP2 = nN(), vOrd = nN(), vOst = nN(), vOi = nN(), vOj = nN(),
        vParts = nN(), vCt = nN(), vCi2 = nN(), vCstr = nN(), vSt1 = nN(),
        vDtab = nN(), vDo2 = nN(), vDstr = nN(), vLzs = nN(), vSrc = nN(),
        vEnv = nN(), vLd = nN(), vFn = nN(), vHi = nN(), vT1 = nN(),
        vT2 = nN(), vT3 = nN(), vT4 = nN(), vT5 = nN(), vW1 = nN();
    std::vector<std::string> vF((size_t)F);
    for (int i2 = 0; i2 < F; ++i2) vF[(size_t)i2] = nN();

    std::string o;
    o.reserve(payloadSrc.size() / 3 + 4096);
    int wpick = (int)rng.range(100);
    std::string pre, suf;
    if (wpick < 55) {
        pre = "return (function(...)";
        suf = " end)(...)";
    } else if (wpick < 85) {
        pre = "(function(...)";
        suf = " end)(...)";
    } else if (wpick < 92) {
        pre = "return ({[1]=function(...)";
        suf = " end})[1](...)";
    } else {
        pre = "return (function(...) return (function(...)";
        suf = " end)(...) end)(...)";
    }
    o = pre;

    int nj = 1 + (int)rng.range(3);
    for (int jq = 0; jq < nj; ++jq) {
        std::string j1 = nN(), j2 = nN();
        std::uint64_t c1 = 1000 + rng.range(999999);
        std::uint64_t c2 = 3 + rng.range(94);
        std::uint64_t c3 = 1000 + rng.range(999999);
        o += "do local " + j1 + "=(" + std::to_string(c1) + "+" +
             std::to_string(c2) + "*" + std::to_string(c3) + ") local " + j2 +
             "=(" + j1 + "%" + std::to_string(3 + rng.range(99991u)) +
             ")*" + std::to_string(2 + rng.range(99991u)) + " end ";
    }

    o += "local " + vSby + "=string.byte local " + vSch + "=string.char local " +
         vSsub + "=string.sub local " + vScat + "=table.concat local " + vFlr +
         "=math.floor ";
    o += "local function " + vD92 + "(s2) local bt={} local bn=0 local nn2=#s2 "
         "local bp2=0 while bp2<nn2 do local be2=bp2+1020 if be2>nn2 then "
         "be2=nn2 end local cs2={" + vSby + "(s2,bp2+1,be2)} for cq2=1,be2-bp2 "
         "do local cv2=cs2[cq2] local bv2=0 if cv2<35 then bv2=cv2-33 elseif "
         "cv2<65 then bv2=cv2-34 elseif cv2<93 then bv2=cv2-35 else bv2=cv2-36 "
         "end bn=bn+1 bt[bn]=bv2 end bp2=be2 end local t2={} local o2=1 local "
         "p52=1 while p52+4<=bn do local vv2=bt[p52]+bt[p52+1]*91+bt[p52+2]*"
         "8281+bt[p52+3]*753571+bt[p52+4]*68574961 p52=p52+5 t2[o2]=" + vSch +
         "(vv2%256) t2[o2+1]=" + vSch + "(" + vFlr + "(vv2/256)%256) t2[o2+2]=" +
         vSch + "(" + vFlr + "(vv2/65536)%256) t2[o2+3]=" + vSch + "(" + vFlr +
         "(vv2/16777216)%256) o2=o2+4 end local m2=bn-p52+1 if m2>1 then local "
         "kb2=m2-1 local vv2=bt[p52] if kb2>0 then vv2=vv2+bt[p52+1]*91 end if "
         "kb2>1 then vv2=vv2+bt[p52+2]*8281 end if kb2>2 then vv2=vv2+bt[p52+3]"
         "*753571 end t2[o2]=" + vSch + "(vv2%256) if kb2>1 then t2[o2+1]=" +
         vSch + "(" + vFlr + "(vv2/256)%256) end if kb2>2 then t2[o2+2]=" +
         vSch + "(" + vFlr + "(vv2/65536)%256) end o2=o2+kb2 end local c2={} "
         "local ci2=0 for base=1,o2-1,65536 do local hi2=base+65535 if hi2>o2-1 "
         "then hi2=o2-1 end ci2=ci2+1 c2[ci2]=" + vScat + "(t2,\"\",base,hi2) "
         "end return " + vScat + "(c2) end ";
    o += "local " + vXt + "={} for " + vT1 + "=0,15 do " + vXt + "[" + vT1 +
         "]={} for " + vT2 + "=0,15 do local t32=0 for " + vT3 + "=0,3 do t32="
         "t32+((" + vFlr + "(" + vT1 + "/2^" + vT3 + ")%2+" + vFlr + "(" + vT2 +
         "/2^" + vT3 + ")%2)%2)*2^" + vT3 + " end " + vXt + "[" + vT1 + "][" +
         vT2 + "]=t32 end end ";
    o += "local function " + vXrf + "(x,y) return " + vXt + "[x%16][y%16]+16*" +
         vXt + "[" + vFlr + "(x/16)%16][" + vFlr + "(y/16)%16]+256*" + vXt +
         "[" + vFlr + "(x/256)%16][" + vFlr + "(y/256)%16]+4096*" + vXt + "[" +
         vFlr + "(x/4096)%16][" + vFlr + "(y/4096)%16]+65536*" + vXt + "[" +
         vFlr + "(x/65536)%16][" + vFlr + "(y/65536)%16]+1048576*" + vXt + "[" +
         vFlr + "(x/1048576)%16][" + vFlr + "(y/1048576)%16]+16777216*" + vXt +
         "[" + vFlr + "(x/16777216)%16][" + vFlr + "(y/16777216)%16]+268435456*" +
         vXt + "[" + vFlr + "(x/268435456)%16][" + vFlr + "(y/268435456)%16] end ";
    o += "local " + vFb + "=\"" + fbs + "\" local " + vPrs + "=\"" + prs + "\" ";
    {
        std::vector<int> decl((size_t)F);
        for (int i2 = 0; i2 < F; ++i2) decl[(size_t)i2] = i2;
        for (int i2 = F - 1; i2 > 0; --i2) {
            int j2 = (int)rng.range((std::uint32_t)(i2 + 1));
            std::swap(decl[(size_t)i2], decl[(size_t)j2]);
        }
        for (int i2 = 0; i2 < F; ++i2)
            o += "local " + vF[(size_t)decl[(size_t)i2]] + "=\"" +
                 frag[(size_t)decl[(size_t)i2]] + "\" ";
    }
    o += "local " + vStor + "={" + vFb;
    for (int i2 = 0; i2 < F; ++i2) o += "," + vF[(size_t)i2];
    o += "} local " + vH + "={} ";
    o += "do local " + vPb + "=" + vD92 + "(" + vPrs + ") local " + vR + "={" +
         seedExpr(rseed[0]) + "," + seedExpr(rseed[1]) + "," +
         seedExpr(rseed[2]) + "," + seedExpr(rseed[3]) + "} local " + vP2 +
         "=1 local pn3=#" + vPb + " ";
    o += "while " + vP2 + "<=pn3 do local " + vW1 + "=" + vSby + "(" + vPb +
         "," + vP2 + ") local w22=" + vSby + "(" + vPb + "," + vP2 + "+1) local "
         "w32=" + vSby + "(" + vPb + "," + vP2 + "+2) local w42=" + vSby + "(" +
         vPb + "," + vP2 + "+3) local w52=" + vSby + "(" + vPb + "," + vP2 +
         "+4) " + vP2 + "=" + vP2 + "+5 local op2=" + vFlr + "(" + vW1 +
         "/16) local ra2=" + vW1 + "%16 local C2=w22+w32*256+w42*65536+w52*"
         "16777216 ";

    o += "if op2==" + std::to_string(wire[0]) + " then " + vR +
         "[ra2+1]=C2%2147483647 ";

    o += "elseif op2==" + std::to_string(wire[1]) + " then " + vR +
         "[ra2+1]=(" + vR + "[ra2+1]+C2%2147483647)%2147483647 ";

    o += "elseif op2==" + std::to_string(wire[2]) + " then local t32=" + vR +
         "[ra2+1]-C2%2147483647 if t32<0 then t32=t32+2147483647 end " + vR +
         "[ra2+1]=t32 ";

    o += "elseif op2==" + std::to_string(wire[3]) + " then local c92=C2%"
         "2147483647 local x2=" + vR + "[ra2+1] local lo2=x2%65536 local hi2=" +
         vFlr + "(x2/65536) " + vR + "[ra2+1]=(lo2*c92+(hi2*c92)%2147483647*"
         "65536)%2147483647 ";

    o += "elseif op2==" + std::to_string(wire[4]) + " then local rb2=C2%4 " +
         vR + "[ra2+1]=(" + vR + "[ra2+1]+" + vR + "[rb2+1])%2147483647 ";

    o += "elseif op2==" + std::to_string(wire[5]) + " then local rb2=C2%4 "
         "local c92=" + vR + "[rb2+1] local x2=" + vR + "[ra2+1] local lo2=x2%"
         "65536 local hi2=" + vFlr + "(x2/65536) " + vR +
         "[ra2+1]=(lo2*c92+(hi2*c92)%2147483647*65536)%2147483647 ";

    o += "elseif op2==" + std::to_string(wire[6]) + " then local rb2=C2%4 " +
         vR + "[ra2+1]=" + vXrf + "(" + vR + "[ra2+1]," + vR + "[rb2+1]) ";

    o += "elseif op2==" + std::to_string(wire[7]) + " then " + vR +
         "[ra2+1]=" + vXrf + "(" + vR + "[ra2+1],C2%2147483647) ";

    o += "elseif op2==" + std::to_string(wire[8]) + " then local rb2=C2%4 "
         "local fi2=" + vFlr + "(C2/536870912)%8+1 local fs2=" + vStor +
         "[fi2] if fs2 and #fs2>0 then " + vR + "[ra2+1]=" + vSby + "(fs2," +
         vR + "[rb2+1]%#fs2+1) else " + vR + "[ra2+1]=0 end ";

    o += "elseif op2==" + std::to_string(wire[9]) + " then local x2=" + vR +
         "[ra2+1] local lo2=x2%65536 local hi2=" + vFlr + "(x2/65536) " + vR +
         "[ra2+1]=(lo2*" + std::to_string(glm) + "+(hi2*" + std::to_string(glm) +
         ")%2147483647*65536+" + std::to_string(gad) + ")%"
         "2147483647 ";

    o += "else " + vH + "[C2]=" + vR + "[ra2+1] end end end ";

    o += "local " + vOrd + "={";
    for (int i2 = 1; i2 <= F; ++i2) {
        if (i2 > 1) o += ",";
        o += std::to_string(i2);
    }
    o += "} local " + vOst + "=" + vH + "[" + std::to_string(hn + 2) + "] ";
    o += "for " + vOi + "=" + std::to_string(F) + ",2,-1 do " + vOst + "=(" +
         vOst + "%65536*" + std::to_string(glm) + "+(" + vFlr + "(" + vOst + "/65536)*"
         "" + std::to_string(glm) + ")%2147483647*65536+" + std::to_string(gad) + ")%2147483647 if " + vOst +
         "<1 then " + vOst + "=" + vOst + "+2147483646 end local " + vOj +
         "=1+" + vOst + "%" + vOi + " " + vOrd + "[" + vOi + "]," + vOrd +
         "[" + vOj + "]=" + vOrd + "[" + vOj + "]," + vOrd + "[" + vOi +
         "] end ";

    o += "local " + vParts + "={} for " + vOi + "=1," + std::to_string(F) +
         " do " + vParts + "[" + vOrd + "[" + vOi + "]]=" + vD92 + "(" + vStor +
         "[" + vOi + "+1]) end ";
    o += "local " + vCt + "={} local " + vCi2 + "=0 for " + vOi + "=1," +
         std::to_string(F) + " do " + vCi2 + "=" + vCi2 + "+1 " + vCt + "[" +
         vCi2 + "]=" + vParts + "[" + vOi + "] end local " + vCstr + "=" +
         vScat + "(" + vCt + ") ";

    o += "local " + vSt1 + "=" + vH + "[" + std::to_string(hn + 1) + "] local " +
         vDtab + "={} local " + vDo2 + "=1 local nn4=#" + vCstr +
         " local bp4=0 while bp4<nn4 do local be4=bp4+4096 if be4>nn4 then "
         "be4=nn4 end local cs4={" + vSby + "(" + vCstr + ",bp4+1,be4)} for "
         "cq4=1,be4-bp4 do " + vSt1 + "=(" + vSt1 + "*" +
         seedExpr(ksA) + "+" + seedExpr(ksB) + ")%4294967296 " + vDtab + "[" +
         vDo2 + "]=" + vSch + "(" + vXrf + "(cs4[cq4]," + vFlr + "(" + vSt1 +
         "/16777216)%256)) " + vDo2 + "=" + vDo2 + "+1 end bp4=be4 end local " +
         vDstr + "=" + vScat + "(" + vDtab + ") ";


    o += "local function " + vLzs + "(p2) local md8=" + vSby +
         "(p2,1) local rl8=" + vSby +
         "(p2,2)*16777216+" + vSby + "(p2,3)*65536+" + vSby + "(p2,4)*256+" +
         vSby + "(p2,5) if md8==0 then return " + vSsub + "(p2,6,5+rl8) end "
         "local cl8=" + vSby + "(p2,6)*16777216+" + vSby + "(p2,7)*65536+" +
         vSby + "(p2,8)*256+" + vSby + "(p2,9) local s23=" + vSsub +
         "(p2,10,9+cl8) local n23=#s23 local bt2={} local bn2=0 local bp2=0 "
         "while bp2<n23 do local be2=bp2+4096 if be2>n23 then be2=n23 end "
         "local cs2={" + vSby + "(s23,bp2+1,be2)} for cq2=1,be2-bp2 do "
         "bn2=bn2+1 bt2[bn2]=cs2[cq2] end bp2=be2 end "
         "local out2={} local o22=1 local i22=1 "
         "while bn2>=i22 do local tkn=bt2[i22] i22=i22+1 "
         "local ln2=" + vFlr + "(tkn/16) "
         "if ln2==15 then repeat local e8=bt2[i22] i22=i22+1 ln2=ln2+e8 until e8<255 end "
         "while ln2>0 do out2[o22]=" + vSch + "(bt2[i22]) i22=i22+1 o22=o22+1 ln2=ln2-1 end "
         "local ml8=tkn%16 "
         "if ml8>0 then local off2=bt2[i22]+bt2[i22+1]*256 i22=i22+2 "
         "if ml8==15 then repeat local e9=bt2[i22] i22=i22+1 ml8=ml8+e9 until e9<255 end "
         "local st32=o22-off2 for q22=1,ml8+3 do out2[o22]=out2[st32] o22=o22+1 st32=st32+1 end end end "
         "local c92={} local ci22=0 for base=1,o22-1,65536 do local hi2=base+"
         "65535 if hi2>o22-1 then hi2=o22-1 end ci22=ci22+1 c92[ci22]=" + vScat +
         "(out2,\"\",base,hi2) end return " + vScat + "(c92) end ";
    o += "local " + vSrc + "=" + vLzs + "(" + vDstr + ") ";

    o += "local " + vEnv + "=getfenv and getfenv(1) or _G local " + vT4 +
         "=setmetatable({}, {__index=" + vEnv + "}) " + vT4 + "[\"" + holeFn +
         "\"]=function(" + vHi + ") return " + vH + "[" + vHi + "] end ";


    if (!s2EnvName.empty() && !s2EnvLit.empty())
        o += vT4 + "[\"" + s2EnvName + "\"]=\"" + s2EnvLit + "\" ";
    o += "local " + vLd + "=loadstring or load local " + vFn + "=" + vLd + "(" +
         vSrc + ") if not " + vFn + " then error(" +
         std::to_string(100000u + rng.range(900000u)) + ",0) end if setfenv "
         "then setfenv(" + vFn + "," + vT4 + ") end ";
    std::string wipe;
    {
        std::vector<std::string> wl;
        wl.push_back(vStor);
        wl.push_back(vPrs);
        wl.push_back(vFb);
        wl.push_back(vParts);
        wl.push_back(vCt);
        wl.push_back(vCstr);
        wl.push_back(vDstr);
        wl.push_back(vSrc);
        for (int i2 = 0; i2 < F; ++i2) wl.push_back(vF[(size_t)i2]);
        for (size_t i2 = 0; i2 < wl.size(); ++i2) {
            if (i2) wipe += ",";
            wipe += wl[i2];
        }
        wipe += "=nil";
        for (size_t i2 = 1; i2 < wl.size(); ++i2) wipe += ",nil";
    }
    o += wipe + " ";
    o += "return " + vFn + "(...)";
    o += suf;
    return o;
}

std::string emitVmOutput(VmBuild b, std::uint64_t seed,
                         const std::string& watermark) {
    Rng rng(seed ^ 0xE11177ULL);
    std::unordered_set<std::string> tmplNames = {
        "t1", "t2", "t3", "t4", "i", "j", "x", "y", "st", "s", "h", "g", "e",
        "v", "P", "fr", "tp", "vo", "rg", "c", "id", "sc", "key", "src", "buf",
        "d", "cur", "r1", "r2", "r4", "np", "va", "nu", "nr", "nk", "nc", "ni",
        "nf", "kd", "ix", "uvs", "ks", "kse", "ty", "ln", "el", "pl", "kids",
        "code", "op", "L", "a", "b", "k", "m", "fl", "stt", "pp", "args", "r",
        "pc", "tk", "ins", "out", "rs", "off", "rt", "ar", "\119", "cp", "cells",
        "ds", "c0", "cb", "pos", "n", "l", "mc", "mg", "mp", "m0", "e0", "t",
        "uv", "f", "ds", "o", "md", "rl", "cl", "tkn", "ll", "ml", "kb", "gi",
        "cnt", "q1", "q2", "alpha", "hd", "h2", "s1"
    };
    static const char* extraList[] = {
        "m1", "m2", "dm", "ord", "pv", "pq", "f0", "acc", "lnT", "ofT",
        "rwT", "vs0", "pc2", "j2", "mj", "wa", "wb", "kk", "cd", "sa", "jt",
        "sb", "z", "z2", "pk", "kt", "\113", "mr", "ws", "wj", "zz", "P2",
        "pi", "R", "base", "s0", "s2", "c4", "c5", "a8", "b16", "c8",
        "jm", "b3", "s3", "n5", "q0", "pg", "vk", "vb", "px", "p", "lv",
        "tot", "ac", "rws", "ckv", "nj", "ji", "jv", "t0", "h1", "h2",
        "h3", "key2", "wv2", "wq2", "ws2", "fk", "tv", "nv", "tw", "qx",
        "qy", "qz", "s5", "m6", "b2v", "c2v", "sv", "kv", "w0", "mp",
        "vs", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "b1", "b2",
        "b4", "b5", "b6", "b7", "b8", "c1", "c2", "c3", "MR",
        "kk2", "kk3", "kv2", "kv3", "Pq", "kc", "qd",
        "afa", "afb", "afi", "abq", "aeq", "asq", "zc3", "zo3", "mt", "vt",
        "pf", "pn", "lb", "ps4", "x5", "y5", "w1", "w2", "w3", "w4", "w5",
        "w6", "w7", "w8", "qp", "s2", "v9"
    };
    for (const char* exn : extraList) tmplNames.insert(exn);
    std::string tmplT = R"TMPL(
local @K31@=@E31@ local @K31B@=@E31B@ local @K31H@=@E31H@ local @K32@=@E32@
local @K24@=@E24@ local @K23@=@E23@ local @K16@=@E16@
local @ENV@=getfenv and getfenv(1) or _G
local @STR@,@MTH@,@TBL@,@SEL@,@BYT@,@CHR@,@SUB@,@CAT@,@FLR@,@UPK@,@SLN@,@SRP@,@ERR@,@NXT@,@GMTM@,@XP@,@TFN@,@TTB@,@TST@,@GTB@,@GTF@
@JK1@
@STR@=string or @ENV@[@SRL@] or (getmetatable and getmetatable("").__index or nil)
@BYT@=@STR@.byte @CHR@=@STR@.char @SUB@=@STR@.sub @SLN@=@STR@.len @SRP@=@STR@.rep
local function @D1@(v,n) local r="" for i=1,n do r=@CHR@(v%256)..r v=(v-v%256)/256 end return r end
local @TFN@=@TFNX@ local @TTB@=@TTBX@ local @TST@=@TSTX@ local @GTB@={[@TTB@]=1} local @GTF@={[@TFN@]=1}
@TBL@=@TBLFE@ @CAT@=@CATFE@ @MTH@=@MTHFE@ @FLR@=@FLRFE@
@ERR@=@ERRFE@ @NXT@=@NXTFE@ @GMTM@=@GMTFE@ @XP@=@XPFE@
local function @WPE@() @ERR@(@WPEV@,0) end
@GUARD_ENV@
@GUARD_STRM@
@GUARD_FNA@
@GUARD_FNB@
local @XT@={}
for t1=0,15 do @XT@[t1]={} for t2=0,15 do local t3=0 for t4=0,3 do t3=t3+((@FLR@(t1/2^t4)%2+@FLR@(t2/2^t4)%2)%2)*2^t4 end @XT@[t1][t2]=t3 end end
local function @BX@(x,y) return @XT@[x%16][y%16]+16*@XT@[@FLR@(x/16)%16][@FLR@(y/16)%16] end
local function @KX@(x,y) return @BX@(x%256,y%256)+256*@BX@(@FLR@(x/256)%256,@FLR@(y/256)%256)+65536*@BX@(@FLR@(x/65536)%256,@FLR@(y/65536)%256)+16777216*@BX@(@FLR@(x/16777216),@FLR@(y/16777216)) end
local @AT@={} local @OT@={}
for t1=0,15 do @AT@[t1]={} @OT@[t1]={} for t2=0,15 do local t3=0 local t4b=0 for t5=0,3 do local ba=@FLR@(t1/2^t5)%2 local bb=@FLR@(t2/2^t5)%2 t3=t3+ba*bb*2^t5 t4b=t4b+(ba+bb-ba*bb)*2^t5 end @AT@[t1][t2]=t3 @OT@[t1][t2]=t4b end end
local function @A8@(x,y) return @AT@[x%16][y%16]+16*@AT@[@FLR@(x/16)%16][@FLR@(y/16)%16] end
local function @O8@(x,y) return @OT@[x%16][y%16]+16*@OT@[@FLR@(x/16)%16][@FLR@(y/16)%16] end
@GUARD_TABS@
local function @ANDF@(x,y) return @A8@(x%256,y%256)+256*@A8@(@FLR@(x/256)%256,@FLR@(y/256)%256)+65536*@A8@(@FLR@(x/65536)%256,@FLR@(y/65536)%256)+16777216*@A8@(@FLR@(x/16777216),@FLR@(y/16777216)) end
local function @ORF@(x,y) return @O8@(x%256,y%256)+256*@O8@(@FLR@(x/256)%256,@FLR@(y/256)%256)+65536*@O8@(@FLR@(x/65536)%256,@FLR@(y/65536)%256)+16777216*@O8@(@FLR@(x/16777216),@FLR@(y/16777216)) end
local function @X8@(x,y) return @XT@[x%16][y%16]+16*@XT@[@FLR@(x/16)%16][@FLR@(y/16)%16] end
local function @XRF@(x,y) return @X8@(x%256,y%256)+256*@X8@(@FLR@(x/256)%256,@FLR@(y/256)%256)+65536*@X8@(@FLR@(x/65536)%256,@FLR@(y/65536)%256)+16777216*@X8@(@FLR@(x/16777216),@FLR@(y/16777216)) end

local function @LM@(k)
 local a=k
@LMBODY@
 return a
end
local function @KX2@(x,y) return @BX@(@FLR@(x/256),@FLR@(y/256))*256+@BX@(x%256,y%256) end
local function @MX@(k,i)
 local im=@KMA@%4294967296
 local a=(k%4294967296+(@FLR@(i/65536)*im)%4294967296*65536+(i%65536)*im)%4294967296
 a=a-(a%256)+@BX@(a%256,@FLR@(a/16777216))
 a=@KX@(a,@FLR@(a/8192))
 a=(a+@KMB@)%2147483647@MXTAIL@
 if a<1 then a=a+2147483646 end
 return a
end
local @K@=@KDEF@
@PROBE_A@
local @ALN@="" local @APL@={} local @APC@=0 for t1=33,126 do if t1~=34 and t1~=92 and t1~=64 then @APC@=@APC@+1 @APL@[@APC@]=@CHR@(t1) end end
local @AST@=@MX@(@K@[3],@ALS@)
for t1=90,1,-1 do @AST@=@LM@(@AST@) local aj=@AST@%(t1+1) @APL@[t1+1],@APL@[aj+1]=@APL@[aj+1],@APL@[t1+1] end
for t1=1,91 do @ALN@=@ALN@..@APL@[t1] end
local @RB@={}
for t1=1,#@ALN@ do @RB@[@BYT@(@ALN@,t1)]=t1-1 end
local function @D8@(s)
 local n=#s local t={} local o=1
 local rb=@RB@ local cm={}
 for cz=0,255 do cm[cz]=@CHR@(cz) end
 local F9=@FLR@
 local carry={} local cn=0
 local bp=0
 while bp<n do
  local be=bp+1020 if be>n then be=n end
  local cs={@BYT@(s,bp+1,be)}
  local ce=be-bp
  local cq=1
  while cq+4<=ce do
   local d1=rb[cs[cq]] if not d1 then @WPE@() end
   local d2=rb[cs[cq+1]] if not d2 then @WPE@() end
   local d3=rb[cs[cq+2]] if not d3 then @WPE@() end
   local d4=rb[cs[cq+3]] if not d4 then @WPE@() end
   local d5=rb[cs[cq+4]] if not d5 then @WPE@() end
   local v=d1+d2*91+d3*8281+d4*753571+d5*68574961
   t[o]=cm[v%256] t[o+1]=cm[F9(v/256)%256] t[o+2]=cm[F9(v/65536)%256] t[o+3]=cm[F9(v/16777216)%256]
   o=o+4 cq=cq+5
  end
  while cq<=ce do
   local dv=rb[cs[cq]] if not dv then @WPE@() end
   cn=cn+1 carry[cn]=dv cq=cq+1
  end
  bp=be
 end
 local m=cn
 if m>1 then
  local kb=m-1
  local v=carry[1]
  if kb>0 then v=v+carry[2]*91 end
  if kb>1 then v=v+carry[3]*8281 end
  if kb>2 then v=v+carry[4]*753571 end
  t[o]=cm[v%256]
  if kb>1 then t[o+1]=cm[F9(v/256)%256] end
  if kb>2 then t[o+2]=cm[F9(v/65536)%256] end
  o=o+kb
 end
 local c={} local ci=0
 for base=1,o-1,65536 do
  local hi=base+65535 if hi>o-1 then hi=o-1 end
  ci=ci+1 c[ci]=@CAT@(t,"",base,hi)
 end
 return @CAT@(c)
end
local function @RC4U@(@R4S@,@R4K@,@R4D@)
 local @R4T5@={} for @R4I@=0,255 do @R4T5@[@R4I@]=@R4I@ end
 local @R4KBA@={} local @R4KN@=0
 for @R4W1@=1,8 do local @R4WV@=@R4K@[@R4W1@] @R4KBA@[@R4KN@+1]=@R4WV@%256 @R4KBA@[@R4KN@+2]=@FLR@(@R4WV@/256)%256 @R4KBA@[@R4KN@+3]=@FLR@(@R4WV@/65536)%256 @R4KBA@[@R4KN@+4]=@FLR@(@R4WV@/16777216)%256 @R4KN@=@R4KN@+4 end
 local @R4J@=0
 for @R4I@=0,255 do @R4J@=(@R4J@+@R4T5@[@R4I@]+@R4KBA@[@R4I@%32+1])%256 local @R4TM@=@R4T5@[@R4I@] @R4T5@[@R4I@]=@R4T5@[@R4J@] @R4T5@[@R4J@]=@R4TM@ end
 local @R4I@=0 @R4J@=0
 for @R4DI@=1,@R4D@ do @R4I@=(@R4I@+1)%256 @R4J@=(@R4J@+@R4T5@[@R4I@])%256 local @R4TM@=@R4T5@[@R4I@] @R4T5@[@R4I@]=@R4T5@[@R4J@] @R4T5@[@R4J@]=@R4TM@ end
 local @R4O@={} local @R4OI@=1 local @R4LN@=#@R4S@ local @R4BP@=0
 local X9=@XT@ local F9=@FLR@ local C9=@CHR@
 while @R4BP@<@R4LN@ do
  local @R4BE@=@R4BP@+4096 if @R4BE@>@R4LN@ then @R4BE@=@R4LN@ end
  local @R4CS@={@BYT@(@R4S@,@R4BP@+1,@R4BE@)}
  for @R4CQ@=1,@R4BE@-@R4BP@ do
   @R4I@=(@R4I@+1)%256 @R4J@=(@R4J@+@R4T5@[@R4I@])%256
   local @R4TM2@=@R4T5@[@R4I@] @R4T5@[@R4I@]=@R4T5@[@R4J@] @R4T5@[@R4J@]=@R4TM2@
   local @R4YV@=@R4T5@[(@R4T5@[@R4I@]+@R4T5@[@R4J@])%256] local @R4XV@=@R4CS@[@R4CQ@]
   @R4O@[@R4OI@]=C9(X9[@R4XV@%16][@R4YV@%16]+16*X9[F9(@R4XV@/16)%16][F9(@R4YV@/16)%16])
   @R4OI@=@R4OI@+1 end
  @R4BP@=@R4BE@ end
 local @R4OC@={} local @R4OCI@=0
 for @R4OB@=1,@R4OI@-1,65536 do local @R4OH@=@R4OB@+65535 if @R4OH@>@R4OI@-1 then @R4OH@=@R4OI@-1 end @R4OCI@=@R4OCI@+1 @R4OC@[@R4OCI@]=@CAT@(@R4O@,"",@R4OB@,@R4OH@) end
 return @CAT@(@R4OC@)
end
local @B@=@D8@("@B85@")
if not @B@ then @WPE@() end
local @FD2@=0
for t1=1,#@B@,13 do @FD2@=(@FD2@*@SFM@+@KX@(@BYT@(@B@,t1)*(t1%89+3)+t1,@FLR@(@FD2@/65536)))%4294967296 end
@FD2@=@KX@(@FD2@,@FLR@(@FD2@/2048))
@FD2@=(@FD2@*@CMM2@+@IVM2@)%4294967296
@K@[2]=@MX@(@K@[2],@FD2@)
local @WMD@=@WENC@
local @WMP@=(function() local w9=(@FD2@*@WCMM@+@WP7@)%4294967296 local tt={} for @WMI@=1,#@WMD@ do w9=(w9*@WLG@+@WLC@)%4294967296 tt[@WMI@]=@CHR@(@FLR@(w9/16777216)%256) end return @CAT@(tt) end)()
if #@WMD@>0 then
 local @WMA@=0
 for @WMI@=1,#@WMD@ do @WMA@=(@WMA@*@WCMM@+@BX@(@BYT@(@WMD@,@WMI@),@BYT@(@WMP@,@WMI@))+@WMI@*@WP7@)%4294967296 end
 if @WMA@~=@WSEAL@ then @WPE@() end
end
local @WMFN@=0
if #@WMD@>0 and @WMON@==1 then
 local wq7=0
 for wq8=1,#@WMD@ do wq7=(wq7*@WFC1@+@BX@(@BYT@(@WMD@,wq8),@BYT@(@WMP@,wq8))+wq8)%2147483647 end
 if wq7<1 then wq7=wq7+2147483646 end
 @WMFN@=wq7
end
local @NMD@=@D8@("@NB85@")
if not @NMD@ then @WPE@() end
@RC4NB@
local @NMS@=@MX@((@K@[1]+@K@[3])%2147483647,62)
local @NMA@={}
do
 local nd2={}
 for i=1,#@NMD@ do @NMS@=@LM@(@NMS@) nd2[i]=@BX@(@BYT@(@NMD@,i),@NMS@%256) end
 local np2=1 local nc2=0
 while np2<=#nd2 do
  local l2=nd2[np2] np2=np2+1
  if np2+l2-1>#nd2 then @WPE@() end
  local nm2=""
  for j2=1,l2 do nm2=nm2..@CHR@(nd2[np2]) np2=np2+1 end
  nc2=nc2+1 @NMA@[nc2]=nm2
 end
end
@SINKDEF@
@SEL@=@ENV@[@NMA@[1]]
@UPK@=@ENV@[@NMA@[2]] or @TBL@[@NMA@[4]]
@GUARD_SU@
@GUARD_XP@
@PININI@
local @CCB@ local @KSBB@
function @CCB@(kw,n1,n2,n3,ctr)
 local M=4294967296
 local x0,x1,x2,x3=1634760805,857760878,2036477234,1797285236
 local x4,x5,x6,x7,x8,x9,x10,x11=kw[1],kw[2],kw[3],kw[4],kw[5],kw[6],kw[7],kw[8]
 local x12,x13,x14,x15=ctr%M,n1%M,n2%M,n3%M
 local o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,o11,o12,o13,o14,o15=x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15
 for rd=1,10 do
  x0=(x0+x4)%M x12=@KX@(x12,x0) x12=(x12%65536)*65536+@FLR@(x12/65536)
  x8=(x8+x12)%M x4=@KX@(x4,x8) x4=(x4%1048576)*4096+@FLR@(x4/1048576)
  x0=(x0+x4)%M x12=@KX@(x12,x0) x12=(x12%16777216)*256+@FLR@(x12/16777216)
  x8=(x8+x12)%M x4=@KX@(x4,x8) x4=(x4%33554432)*128+@FLR@(x4/33554432)
  x1=(x1+x5)%M x13=@KX@(x13,x1) x13=(x13%65536)*65536+@FLR@(x13/65536)
  x9=(x9+x13)%M x5=@KX@(x5,x9) x5=(x5%1048576)*4096+@FLR@(x5/1048576)
  x1=(x1+x5)%M x13=@KX@(x13,x1) x13=(x13%16777216)*256+@FLR@(x13/16777216)
  x9=(x9+x13)%M x5=@KX@(x5,x9) x5=(x5%33554432)*128+@FLR@(x5/33554432)
  x2=(x2+x6)%M x14=@KX@(x14,x2) x14=(x14%65536)*65536+@FLR@(x14/65536)
  x10=(x10+x14)%M x6=@KX@(x6,x10) x6=(x6%1048576)*4096+@FLR@(x6/1048576)
  x2=(x2+x6)%M x14=@KX@(x14,x2) x14=(x14%16777216)*256+@FLR@(x14/16777216)
  x10=(x10+x14)%M x6=@KX@(x6,x10) x6=(x6%33554432)*128+@FLR@(x6/33554432)
  x3=(x3+x7)%M x15=@KX@(x15,x3) x15=(x15%65536)*65536+@FLR@(x15/65536)
  x11=(x11+x15)%M x7=@KX@(x7,x11) x7=(x7%1048576)*4096+@FLR@(x7/1048576)
  x3=(x3+x7)%M x15=@KX@(x15,x3) x15=(x15%16777216)*256+@FLR@(x15/16777216)
  x11=(x11+x15)%M x7=@KX@(x7,x11) x7=(x7%33554432)*128+@FLR@(x7/33554432)
  x0=(x0+x5)%M x15=@KX@(x15,x0) x15=(x15%65536)*65536+@FLR@(x15/65536)
  x10=(x10+x15)%M x5=@KX@(x5,x10) x5=(x5%1048576)*4096+@FLR@(x5/1048576)
  x0=(x0+x5)%M x15=@KX@(x15,x0) x15=(x15%16777216)*256+@FLR@(x15/16777216)
  x10=(x10+x15)%M x5=@KX@(x5,x10) x5=(x5%33554432)*128+@FLR@(x5/33554432)
  x1=(x1+x6)%M x12=@KX@(x12,x1) x12=(x12%65536)*65536+@FLR@(x12/65536)
  x11=(x11+x12)%M x6=@KX@(x6,x11) x6=(x6%1048576)*4096+@FLR@(x6/1048576)
  x1=(x1+x6)%M x12=@KX@(x12,x1) x12=(x12%16777216)*256+@FLR@(x12/16777216)
  x11=(x11+x12)%M x6=@KX@(x6,x11) x6=(x6%33554432)*128+@FLR@(x6/33554432)
  x2=(x2+x7)%M x13=@KX@(x13,x2) x13=(x13%65536)*65536+@FLR@(x13/65536)
  x8=(x8+x13)%M x7=@KX@(x7,x8) x7=(x7%1048576)*4096+@FLR@(x7/1048576)
  x2=(x2+x7)%M x13=@KX@(x13,x2) x13=(x13%16777216)*256+@FLR@(x13/16777216)
  x8=(x8+x13)%M x7=@KX@(x7,x8) x7=(x7%33554432)*128+@FLR@(x7/33554432)
  x3=(x3+x4)%M x14=@KX@(x14,x3) x14=(x14%65536)*65536+@FLR@(x14/65536)
  x9=(x9+x14)%M x4=@KX@(x4,x9) x4=(x4%1048576)*4096+@FLR@(x4/1048576)
  x3=(x3+x4)%M x14=@KX@(x14,x3) x14=(x14%16777216)*256+@FLR@(x14/16777216)
  x9=(x9+x14)%M x4=@KX@(x4,x9) x4=(x4%33554432)*128+@FLR@(x4/33554432)
 end
 return {(x0+o0)%M,(x1+o1)%M,(x2+o2)%M,(x3+o3)%M,(x4+o4)%M,(x5+o5)%M,(x6+o6)%M,(x7+o7)%M,(x8+o8)%M,(x9+o9)%M,(x10+o10)%M,(x11+o11)%M,(x12+o12)%M,(x13+o13)%M,(x14+o14)%M,(x15+o15)%M}
end
function @KSBB@(kw,pid,i,n)
 local s9={}
 local bi=0
 local kw2={}
 for j9=1,8 do kw2[j9]=@MX@(@KX@(kw[j9],@KSC1@+j9*@KSCS@),@KCB@+j9*@KCBS@) end
 local pid2=@KX@(pid,@KSC2@)
 while bi*64<n do
  local bl=@CCB@(kw,pid,0,0,i*16+bi)
  local bl2=@CCB@(kw2,pid2,0,0,i*16+bi)
  for wd=1,16 do
   local w=@KX@(bl[wd],bl2[wd]) local q9=bi*64+(wd-1)*4
   s9[q9+1]=w%256 s9[q9+2]=@FLR@(w/256)%256 s9[q9+3]=@FLR@(w/65536)%256 s9[q9+4]=@FLR@(w/16777216)%256
  end
  bi=bi+1
 end
 return s9
end
function @KSBB1@(kw,pid,i,n)
 local s9={}
 local bi=0
 while bi*64<n do
  local bl=@CCB@(kw,pid,0,0,i*16+bi)
  for wd=1,16 do
   local w=bl[wd] local q9=bi*64+(wd-1)*4
   s9[q9+1]=w%256 s9[q9+2]=@FLR@(w/256)%256 s9[q9+3]=@FLR@(w/65536)%256 s9[q9+4]=@FLR@(w/16777216)%256
  end
  bi=bi+1
 end
 return s9
end
@SIGEAGER@
local @MHV@=@MTH@ local @SLV@=@SEL@ local @UKV@=@UPK@
@ENVLOCK@
@MATHGATE@
local @EF@=(@K@[4]*@EFC@+@K@[5]+@EFD@+@SGF@+@WMFN@*@WFC2@@MGTERM@@EVTERM@)%2147483647
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG ef="..tostring(@EF@)..(" k4=%d k5=%d sgf=%d"):format(@K@[4],@K@[5],(@K@[10]+@K@[7])%2147483647)) end
@RC4B@
local function @IZ@(d)
 local md=@BYT@(d,1)
 local rl=@BYT@(d,2)*16777216+@BYT@(d,3)*65536+@BYT@(d,4)*256+@BYT@(d,5)
 if md==0 then
  if 5+rl~=#d then @WP@() end
  return @SUB@(d,6,5+rl)
 end
 local cl=@BYT@(d,6)*16777216+@BYT@(d,7)*65536+@BYT@(d,8)*256+@BYT@(d,9)
 if 9+cl~=#d then @WP@() end
 if rl>256*#d+4096 then @WP@() end
 local s=@SUB@(d,10,9+cl)
 local n=#s local t={} local o=1 local i=1
 local cm2={}
 for cz=0,255 do cm2[cz]=@CHR@(cz) end
 while i<=n do
  local tkn=@BYT@(s,i) i=i+1
  local ll=@FLR@(tkn/16)
  if ll==15 then repeat if i>n then @WP@() end local e=@BYT@(s,i) i=i+1 ll=ll+e until e<255 end
  if i+ll-1>n or o-1+ll>rl then @WP@() end
  if ll>0 then
   local ls=@SUB@(s,i,i+ll-1)
   local li=1
   while li<=ll do
    local le=li+4095 if le>ll then le=ll end
    local lb={@BYT@(ls,li,le)}
    for lj=1,le-li+1 do t[o]=cm2[lb[lj]] o=o+1 end
    li=le+1
   end
   i=i+ll
  end
  local ml=tkn%16
  if ml>0 then
   if i+1>n then @WP@() end
   local off=@BYT@(s,i)+@BYT@(s,i+1)*256 i=i+2
   if ml==15 then repeat if i>n then @WP@() end local e=@BYT@(s,i) i=i+1 ml=ml+e until e<255 end
   local src=o-off
   if src<1 or o-1+ml+3>rl then @WP@() end
   for j=1,ml+3 do t[o]=t[src] o=o+1 src=src+1 end
  end
 end
 if i<=n then @WP@() end
 if o-1~=rl then @WP@() end
 return @CAT@(t)
end
@HUFFDEF@
local @SPM@=0
local @SBX@ local @SIX@
local function @MKSBX@(k) local t={} local iv={} for i=0,255 do t[i]=i end local st=k for i=255,1,-1 do st=@LM@(st) local j=st%(i+1) t[i],t[j]=t[j],t[i] end local st2=@MX@(k%2147483647,@SBXM@) for i=255,1,-1 do st2=@LM@(st2) local j=st2%(i+1) t[i],t[j]=t[j],t[i] end for i=0,255 do iv[t[i]]=i end return t,iv end
local function @DM@(s,k) if not @SIX@ then @WP@() end local sa=k local sb=@MX@(k,@SMX@) local t={} for i=1,#s do local st if i%2==1 then sa=@LM@(sa) st=sa else sb=@LM@(sb) st=sb end t[i]=@CHR@(@BX@(@SIX@[@BYT@(s,i)],st%256)) end return @CAT@(t) end
local function @CK@(s,g)
 local h=g%4294967296
 local n=#s
 local bp=0
 while bp<n do
  local be=bp+128 if be>n then be=n end
  local bt={@BYT@(s,bp+1,be)}
  for bq=1,be-bp do
   local bi=bp+bq
   h=(h+bt[bq]*(bi%@CKW@+@CKA@)+bi)%4294967296
   if bi%16==0 then h=@KX@(h,(@FLR@(h/65536)+bi)%4294967296) end
  end
  bp=be
 end
 h=@KX@(h,@FLR@(h/32768))
 h=(h*@CMM@+@IVM@)%4294967296
 h=@KX@(h,@FLR@(h/8192))
 h=(h*@CMM2@+@IVM2@)%4294967296
 h=@KX@(h,@FLR@(h/65536))
 return h
end
local @A1@=@SC1@ local @A2@=@SC2@ local @A3@=@SC3@
if (@A1@*3+@A2@)%@KPR@~=@A3@ then @WP@() end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d1-sc") end
local function @BT@(src,md)
 local t={}
 local pos=1
 local n=#src
 local hs=@MX@(@BSALT@,4444)
 while pos+8<=n do
  hs=@LM@(hs) local q1=hs
  hs=@LM@(hs) local q2=hs
  hs=@LM@(hs) local q3=hs
  hs=@LM@(hs) local q4=hs
  hs=@LM@(hs) local q5=hs
  hs=@LM@(hs) local q6=hs
  hs=@LM@(hs) local q7=hs
  hs=@LM@(hs) local q8=hs
  local l=@BX@(@BYT@(src,pos),q1%256)*16777216+@BX@(@BYT@(src,pos+1),q2%256)*65536+@BX@(@BYT@(src,pos+2),q3%256)*256+@BX@(@BYT@(src,pos+3),q4%256)
  local cb=@BX@(@BYT@(src,pos+4),q5%256)*16777216+@BX@(@BYT@(src,pos+5),q6%256)*65536+@BX@(@BYT@(src,pos+6),q7%256)*256+@BX@(@BYT@(src,pos+7),q8%256)
  if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG bt pos="..tostring(pos).." l="..tostring(l).." n="..tostring(n)) end
  if l<=0 or pos+8+l>n+1 then @WP@() end
  t[#t+1]={l,cb,@SUB@(src,pos+8,pos+7+l)}
  pos=pos+8+l
 end
 if pos~=n+1 then @WP@() end
 return t
end
local @SS@=@BT@(@B@,1)
if not @SS@ or #@SS@<1 then @WP@() end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d1b-ss n="..tostring(#@SS@)) end
local @CKU@={}
local @NSC@=#@SS@
@CKU@[@NSC@]=@KX@(@SS@[@NSC@][2],@K@[1]%4294967296)
for @Q4@=@NSC@-1,1,-1 do @CKU@[@Q4@]=@KX@(@SS@[@Q4@][2],@CKU@[@Q4@+1]) end
local m0=@SS@[1]
if not m0 then @WP@() end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d1c-cku") end
local @AGGV@=0
for i=1,#@SS@ do @AGGV@=(@AGGV@*@CMM@+@CK@(@SS@[i][3],(@K@[1]+i*@KMC@)%4294967296)+i)%4294967296 end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d1d-preagg got="..tostring(@AGGV@).." want="..tostring(@AGG@)) end
if @AGGV@~=@AGG@ then @WP@() end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d2-agg") end
local @EV@=@ENV@ local @SV@=@STR@ local @SB@=@BYT@ local @TT@=@TBL@ local @TC@=@CAT@ local @FRV@=@FLR@ local @SUV@=@SUB@
@KVM@
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d3-kvm") end
local @FM@={} local @OP@={} local @DC@={} local @JS@={} local @SN@={} local @VAR@={} local @SMP@={} local @RDV@={}
local @TB@=@D8@("@TB85@")
if not @TB@ then @WP@() end
@RC4TB@
local @TBS@=@MX@((@K@[1]+@K@[3])%2147483647,60)
do
 local tb2={}
 for i=1,#@TB@ do @TBS@=@LM@(@TBS@) tb2[i]=@BX@(@BYT@(@TB@,i),@TBS@%256) end
 local rp=1
 local function rd2(cc2) local v2=0 for z2=1,cc2 do if rp>#tb2 then @WP@() end v2=v2*256+tb2[rp] rp=rp+1 end return v2 end
 local cnt2=rd2(2)
 for z2=1,cnt2 do
  local oid=rd2(2)
  if rp>#tb2 then @WP@() end
  local lay2=tb2[rp] rp=rp+1
  if rp+4>#tb2 then @WP@() end
  @FM@[oid]=lay2
  local sl2={} for q2=1,5 do sl2[q2]=tb2[rp] rp=rp+1 end
  @SMP@[oid]=sl2
  if lay2>=71 then @RDV@[oid]=rd2(2) end
 end
 cnt2=rd2(2) for z2=1,cnt2 do @JS@[rd2(2)]=1 end
 cnt2=rd2(2) for z2=1,cnt2 do @DC@[z2]=rd2(2) end
 cnt2=rd2(2) for z2=1,cnt2 do @SN@[z2]=rd2(2) end
 cnt2=rd2(2) for z2=1,cnt2 do @OP@[z2]=rd2(2) end
end
local @D@
local @IV@=0
for t1=1,#@OP@ do @IVUP@ end
if @IV@~=@IVV@ then @WP@() end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d4-iv") end
local @MWLN@={[0]=4,3,2,4,5,4,3,4,5,6,3,3,7,8,7,6,6,[17]=7,[18]=8,[19]=10,[20]=10,[21]=10,[22]=10,[23]=13,[24]=13,[25]=13,[26]=13,[27]=13,[28]=13,[29]=13,[30]=13,[31]=13,[32]=13,[33]=13,[34]=13,[35]=13,[36]=13,[37]=13,[38]=13}
for @MWLN9@=39,70 do @MWLN@[@MWLN9@]=16 end
for @MWLN9@=71,134 do @MWLN@[@MWLN9@]=19 end
for @MWLN9@=135,142 do @MWLN@[@MWLN9@]=22 end
for @MWLN9@=143,150 do @MWLN@[@MWLN9@]=25 end
for @MWLN9@=151,156 do @MWLN@[@MWLN9@]=28 end
@QPSLN@
@HEXALN@
local @DS@ local @IST@={nc=0,sc={},pr={}}
local @CL@ local @KS@ local @GS@ local @GNV@ local @SNV@ local @PL@ local @MC@ local @RT@ local @RN@ local @TRP@ local @WPD@ local @CKVF@ local @CMF@ local @BLDR@ local @RNA@ local @RNB@ local @RNC@ local @TW@
local @CRA@ local @JR@ local @KCT@ local @KCD@
local @UV0@={}
@CSARR@
local @MK@={}
local @PK@=function(...) return {n=@SEL@('#',...),...} end
function @CL@(vo,r,m,tp)
 if not vo then return end
 for rg,c in pairs(vo) do if rg>=tp then c.v=r[rg+m] c.r=nil c.m=nil vo[rg]=nil end end
end
function @KS@(P,i) local v=P[@FK@][i] if v~=nil then return v end local v2=P[@FK2@][i] if v2~=nil then return v2-P[@FKM@] end local e=P[@FKS@][i] if e then v=@GS@(e,P.st) P[@FK@][i]=v return v end local ct=P[@FKCT@][i] if not ct then return nil end v=@KCD@(P[@FKE@],P[@FPR@],i,ct) if type(v)==@TNNM@ and v%1==0 and (v~=0 or 1/v>0) and v>-1099511627776 and v<1099511627776 then P[@FK2@][i]=v+P[@FKM@] else P[@FK@][i]=v end return v end

function @KCT@(key,pid,i,pl)
 local kw={}
 for j=1,8 do kw[j]=@MX@(@BX@(key,@AN2@),@KCB@+j*@KCBS@) end
 local n=#pl
 local s9=@KSBB1@(kw,pid,i,n)
 local out={}
 for k=1,n do out[k]=@CHR@(@BX@(@BX@(pl[k],s9[k]),s9[n+1-k])) end
 return @CAT@(out)
end
function @KCD@(key,pid,i,ct)
 local n=#ct
 local kw={}
 for j=1,8 do kw[j]=@MX@(@BX@(key,@AN2@),@KCB@+j*@KCBS@) end
 local s9=@KSBB1@(kw,pid,i,n)
 local out={}
 for k=1,n do out[k]=@BX@(@BX@(@BYT@(ct,k),s9[k]),s9[n+1-k]) end
 local tag=out[1]
 if tag==1 then return true end
 if tag==2 then return false end
 if tag==6 then
  local b1,b2,b3,b4,b5,b6,b7,b8=out[2],out[3],out[4],out[5],out[6],out[7],out[8],out[9]
  local Ez=(b1%128)*16+@FLR@(b2/16)
  local Fz=(b2%16)*281474976710656+b3*1099511627776+b4*4294967296+b5*16777216+b6*65536+b7*256+b8
  local ldx=@MTH@[@LDXIDX@]
  if Ez==2047 then
   if Fz==0 then if b1>=128 then return -(1/0) end return (1/0) end
   if b1>=128 then return -(0/0) end return (0/0)
  end
  local v
  if Ez==0 then v=ldx(Fz,-1074) else v=ldx(Fz+4503599627370496,Ez-1075) end
  if b1>=128 then v=-v end
  return v
 end
 if tag==3 then
  local t9={}
  for k=2,n do t9[k-1]=@CHR@(out[k]) end
  return tonumber(@CAT@(t9))
 end
 if tag==4 then
  local sg=out[2] local mv=0 local sh=1 local k=3
  while true do local bb=out[k] mv=mv+(bb%128)*sh if bb<128 then break end sh=sh*128 k=k+1 end
  k=k+1
  if sg==1 then return -mv end
  local ci=out[k]+out[k+1]*256+out[k+2]*65536+out[k+3]*16777216
  local vu=@KX@(mv,ci)
  if vu>=2147483648 then vu=vu-4294967296 end
  return vu
 end
 return nil
end
local function @PD@(s,a,b,k)
 local t={} local n=0
 if a<1 or b>#s then @WP@() end
 local k2=@MX@(k,@PDKC@)
 local X9=@XT@ local F9=@FLR@ local C9=@CHR@ local S9=@SIX@ local B9=@BYT@
 local bp=a-1
 while bp<b do
  local be=bp+4096 if be>b then be=b end
  local cs={B9(s,bp+1,be)}
  for cq=1,be-bp do
   local i=bp+cq
   local s0=@MX@(k,i)
   local s1=@LM@(s0) local s2=@LM@(s1)
   local q=(i-1)%5 local kb
   if q==0 then kb=s1%256 elseif q==1 then kb=F9(s1/256)%256 elseif q==2 then kb=F9(s1/65536)%256 elseif q==3 then kb=F9(s1/16777216)%256 else kb=s2%256 end
   local t0=@MX@(k2,i)
   local t1=@LM@(t0) local t3=@LM@(t1)
   local kb2
   if q==0 then kb2=t1%256 elseif q==1 then kb2=F9(t1/256)%256 elseif q==2 then kb2=F9(t1/65536)%256 elseif q==3 then kb2=F9(t1/16777216)%256 else kb2=t3%256 end
   n=n+1
   local xv=S9[cs[cq]] local yv=kb
   local z0=X9[xv%16][yv%16]+16*X9[F9(xv/16)%16][F9(yv/16)%16]
   t[n]=C9(X9[z0%16][kb2%16]+16*X9[F9(z0/16)%16][F9(kb2/16)%16])
  end
  bp=be
 end
 return @CAT@(t)
end
function @GS@(gi,ist)
 local v=ist.sc[gi]
 if v~=nil then return v end
 local sc=@SS@[@PPV@]
 if not sc then @WP@() end
 local pd3=sc[3]
 if not ist.cc then
  local snv=@MX@(@PE@,@PX1@)
  local kw={} for j9=1,8 do kw[j9]=@MX@(@KX@(@PE@,snv),@KCB@+j9*@KCBS@) end
  local s9=@KSBB@(kw,snv,0,#pd3)
  local tn2=#pd3
  local t5={} for t1=1,tn2 do t5[t1]=@CHR@(@BX@(@BX@(@BYT@(pd3,t1),s9[tn2+1-t1]),s9[t1])) end
  ist.cc=@CAT@(t5)
 end
 pd3=ist.cc
 if not ist.lt then
  local h2=@PD@(pd3,1,2,@PE@)
  if #h2<2 then @WP@() end
  local cnt=@BYT@(h2,1)*256+@BYT@(h2,2)
  if cnt<1 then @WP@() end
@PLPARSE@
 ist.lt=L
 ist.ltf=fl2
 ist.lp=lp
 end
 local rowp=ist.lp[gi]
 if not rowp then @WP@() end
 local fr=ist.lt[rowp]
 if not fr then @WP@() end
 local s=@PD@(pd3,fr[1],fr[1]+fr[2]-1,@PE@)
 if not s or #s~=fr[2] then @WP@() end
 @STT@[14]=gi
 @STT2@[14]=gi
 @KVMR@(@KPK@)
 @KVMR2@(@KPK@)
 local st=@STT@[16]
 if not st or st~=@STT2@[16] then @WP@() end
 @STT@[14]=nil @STT2@[14]=nil @STT@[16]=nil @STT2@[16]=nil
 local t={}
 local X9=@XT@ local F9=@FLR@ local C9=@CHR@ local B9=@BYT@
 local ln9=#s local bp9=0
 while bp9<ln9 do
  local be9=bp9+4096 if be9>ln9 then be9=ln9 end
  local cs9={B9(s,bp9+1,be9)}
  for cq9=1,be9-bp9 do
   st=@LM@(st)
   local yv9=st%256 local xv9=cs9[cq9]
   t[bp9+cq9]=C9(X9[xv9%16][yv9%16]+16*X9[F9(xv9/16)%16][F9(yv9/16)%16])
  end
  bp9=be9
 end
 local v=@CAT@(t)
 if ist.ltf[rowp]==1 then
  local rowp2=ist.lp[gi+1]
  if not rowp2 then @WP@() end
  local fr2=ist.lt[rowp2]
  if not fr2 then @WP@() end
  local s2=@PD@(pd3,fr2[1],fr2[1]+fr2[2]-1,@PE@)
  if not s2 or #s2~=fr2[2] then @WP@() end
  @STT@[14]=gi+1
  @STT2@[14]=gi+1
  @KVMR@(@KPK@)
  @KVMR2@(@KPK@)
  local st2=@STT@[16]
  if not st2 or st2~=@STT2@[16] then @WP@() end
  @STT@[14]=nil @STT2@[14]=nil @STT@[16]=nil @STT2@[16]=nil
  local t2={}
  local ln2=#s2 local bp2=0
  while bp2<ln2 do
   local be2=bp2+4096 if be2>ln2 then be2=ln2 end
   local cs2={B9(s2,bp2+1,be2)}
   for cq2=1,be2-bp2 do
    st2=@LM@(st2)
    local yv2=st2%256 local xv2=cs2[cq2]
    t2[bp2+cq2]=C9(X9[xv2%16][yv2%16]+16*X9[F9(xv2/16)%16][F9(yv2/16)%16])
   end
   bp2=be2
  end
  v=v..@CAT@(t2)
 end
 ist.sc[gi]=v
 return v
end
function @GNV@(nm,ist)
 local gm=ist.gm
 if not gm then gm={} ist.gm=gm end
 local v=gm[nm]
 if v~=nil then return v[1] end
 v=@PIN@[nm]
 gm[nm]={v}
 return v
end
function @SNV@(nm,val,ist)
 local gm=ist.gm
 if not gm then gm={} ist.gm=gm end
 gm[nm]={val}@GWR@
end
function @MC@(P,uv) return function(...) return @RN@(P,uv,P.st,...) end end
function @TRP@(Pq,st)
 local bq=st.nc+Pq[@FPH@]
 local tq={} local ts=@MX@((Pq[@FKE@]+bq*@KMA@)%2147483647,34)
 for v=1,@NOP@ do tq[v]=v end
 for v=@NOP@,2,-1 do ts=@LM@(ts) local tj=1+ts%v tq[v],tq[tj]=tq[tj],tq[v] end
 Pq[@FTP@]=tq
 local dmq=Pq[@FDM@] local dq=Pq[@FDQ@]
 local s2v9={}
 for v2=1,@NOP@ do s2v9[tq[dq[v2]]]=v2 end
 Pq[@FDMK@][1]=s2v9
 if @KMAP@==1 then
  for kk9 in pairs(dmq) do dmq[kk9]=nil end
 else
  for v2=1,@NOP@ do local vv2=@VAR@[v2] if vv2 then dmq[tq[dq[v2]]]=vv2[1+@LM@(ts+v2*@KMB@)%#vv2] else dmq[tq[dq[v2]]]=@D@[v2] end end
 end
 Pq[@FTN@]=bq%4
 local mpq={}
 local wsq=(Pq[@FKE@]*7+bq*13+@KSB@)%2147483646+1
 if wsq<1 then wsq=wsq+2147483646 end
 for pv=1,3 do
  wsq=@LM@(wsq) if wsq<1 then wsq=wsq+2147483646 end
  mpq[pv]=1+wsq%12
 end
 Pq[@FMP@]=mpq
 local zq8=Pq[@FCLR@] if zq8 then zq8() end
end
local @PSF@=0
local @PSD@=0
local @PSD2@=0
function @WPD@(st)
 @PSF@=@PSF@+1
 if @PSF@==1 then
  local d9=@MX@(@K@[3]+st.nc,917)%997+3
  @PSD@=st.nc+d9*@ROT@
  @PSD2@=@PSD@+(3+@MX@(@K@[2]+st.nc,919)%7)*@ROT@
 end
end
function @RT@(st)
 st.nc=st.nc+1
 local c1=@SN@[(st.nc%#@SN@)+1]
 if @D@[c1]~=@DS@[c1] then @WPD@(st) end
 local ndc=#@DC@
 if ndc>0 then
  local c2=@DC@[(st.nc%ndc)+1]
  if @D@[c2]~=@DS@[c2] then @WPD@(st) end
 end
 if st.nc%@PFQ@==0 then
  if @CK@(@ALN@,(@K@[2]+@PS@)%2147483646+1)~=@PV@ then @WPD@(st) end
  if not rawequal(@ENV@,@EV@) or not rawequal(@STR@,@SV@) or not rawequal(@BYT@,@SB@) then @WPD@(st) end
  if not rawequal(@TBL@,@TT@) or not rawequal(@CAT@,@TC@) then @WPD@(st) end
  if not rawequal(@FLR@,@FRV@) or not rawequal(@SUB@,@SUV@) then @WPD@(st) end
  if not rawequal(@MTH@,@MHV@) or not rawequal(@SEL@,@SLV@) or not rawequal(@UPK@,@UKV@) then @WPD@(st) end
  @PROBE_B@
  @AEGIS@
  @EPOCH@
 end
 if st.nc%4==0 then for kk2,kv2 in pairs(st.sc) do st.sc[kk2]=nil end end
 if #@WMD@>0 then
  local @WMA2@=0
  for @WMI@=1,#@WMD@ do @WMA2@=(@WMA2@*@WCMM@+@BX@(@BYT@(@WMD@,@WMI@),@BYT@(@WMP@,@WMI@))+@WMI@*@WP7@)%4294967296 end
  if @WMA2@~=@WSEAL@ then @WP@() end
 end
end
function @CRA@(r,m,a,b)
 local t={} local w=0
 for i=a,b do w=w+1 t[w]=r[i+m] end
 return t
end
local function @ST0@(P,pc)
 local key=P[@FKE@]
 local s0=@MX@(key,pc)
 local sa=@LM@(s0) local sb=@LM@(sa)
 local zc3=@LM@(sb)
 local w1=sa%256
 return w1,zc3%251
end
function @JR@(P,jc,pc,op)
 local i=pc-1
 local ph9=P[@FVC@]
 if type(jc)~=@TBTB@ or jc.ph~=ph9 then jc={} jc.ph=ph9 end
 local s=jc[i]
 if s then return s,jc end
 local v=P[@FJT@][i]
 if not v then @WP@() end
 local key=P[@FKE@]
 local m1 local m2
@JMFORM@ local m3=@MX@(key,ph9*@GK1@+@FJTS@)%16777216
 s=(v-m1-m2-m3)%16777216
 if s>=8388608 then s=s-16777216 end
 jc[i]=s
 return s,jc
end
local function @MV@(P,nv,st)
 local vs=P[@FVE@][1]
 local rw=P[@FRW@] local lens=P[@FLN@] local off=P[@FOF@]
 local rot=P[@FW2@]
 local rotOk=(P[@FIB@] or 0)~=1
 local mtb=(P[@FMS@] and P[@FMS@].t) or {}
 local accn=0
 for pc=1,#lens do
  local o=off[pc] local ln=lens[pc]
  local ua=0 local ub=0 local uc=0 local ud=0 local ue=0 local uf=0 local ug=0 local uh=0 local ui=0 local uj=0
  if vs~=0 then
   local s1=(vs+P[@FKSD@]*@KMC@)%2147483647 if s1<1 then s1=s1+2147483646 end
   s1=(s1+pc*@KMA@)%4294967296
   s1=s1-(s1%256)+@BX@(s1%256,@FLR@(s1/16777216))
   s1=@KX@(s1,@FLR@(s1/8192))
   s1=(s1+@KMB@)%2147483647@MIXT1@ if s1<1 then s1=s1+2147483646 end
   @LMSTEP1@
   @LMSTEP2@
   @LMSTEP3@
   @LMSTEP4@
   ue=@LM@(ud)
   uf=@LM@(ue)
   ug=@LM@(uf)
   uh=@LM@(ug)
   ui=@LM@(uh)
   uj=@LM@(ui)
  end
  local na=0 local nb=0 local ncw=0 local ndw=0 local ne=0 local nf=0 local ng=0 local nh=0 local ni=0 local nj=0
  if nv~=0 then
   local s2=(nv+P[@FKSD@]*@KMC@)%2147483647 if s2<1 then s2=s2+2147483646 end
   s2=(s2+pc*@KMA@)%4294967296
   s2=s2-(s2%256)+@BX@(s2%256,@FLR@(s2/16777216))
   s2=@KX@(s2,@FLR@(s2/8192))
   s2=(s2+@KMB@)%2147483647@MIXT2@ if s2<1 then s2=s2+2147483646 end
   @LMSTEP5@
   @LMSTEP6@
   @LMSTEP7@
   @LMSTEP8@
   ne=@LM@(ndw)
   nf=@LM@(ne)
   ng=@LM@(nf)
   nh=@LM@(ng)
   ni=@LM@(nh)
   nj=@LM@(ni)
  end
  for j=0,ln-1 do
   local ov
   if j<4 then ov=@FLR@(ua/256^j)%256 elseif j<8 then ov=@FLR@(ub/256^(j-4))%256 elseif j<12 then ov=@FLR@(uc/256^(j-8))%256 elseif j<16 then ov=@FLR@(ud/256^(j-12))%256 elseif j<20 then ov=@FLR@(ue/256^(j-16))%256 elseif j<24 then ov=@FLR@(uf/256^(j-20))%256 elseif j<28 then ov=@FLR@(ug/256^(j-24))%256 elseif j<32 then ov=@FLR@(uh/256^(j-28))%256 elseif j<36 then ov=@FLR@(ui/256^(j-32))%256 else ov=@FLR@(uj/256^(j-36))%256 end
   local nwv
   if j<4 then nwv=@FLR@(na/256^j)%256 elseif j<8 then nwv=@FLR@(nb/256^(j-4))%256 elseif j<12 then nwv=@FLR@(ncw/256^(j-8))%256 elseif j<16 then nwv=@FLR@(ndw/256^(j-12))%256 elseif j<20 then nwv=@FLR@(ne/256^(j-16))%256 elseif j<24 then nwv=@FLR@(nf/256^(j-20))%256 elseif j<28 then nwv=@FLR@(ng/256^(j-24))%256 elseif j<32 then nwv=@FLR@(nh/256^(j-28))%256 elseif j<36 then nwv=@FLR@(ni/256^(j-32))%256 else nwv=@FLR@(nj/256^(j-36))%256 end
   rw[o+j]=@BX@(rw[o+j],ov)
   if rot and rotOk and j==0 then
    local st0v,zov=@ST0@(P,pc)
    local pb=@BX@(rw[o],st0v)
    local x5=(pb-zov)%251
    local y5=((x5-P[@FAFB@]+502)*P[@FAFI@])%251
    local y6
    if P[@FEP@]==0 then y6=P[@FW2I@][y5] elseif P[@FEP@]==1 then y6=P[@FW3I@][P[@FW2@][y5]] else y6=P[@FW3@][y5] end
    if y6 then
     local x6=(y6*P[@FAII@]+P[@FAFB@]-502)%251
     rw[o]=@BX@((x6+zov)%251,st0v)
    end
   end
   rw[o+j]=@BX@(rw[o+j],nwv)
   mtb[o+j]=nwv
   accn=(accn*@CMM@+@BX@(rw[o+j],nwv))%4294967296
  end
 end
 P[@FVE@][1]=nv
 P[@FMS@]={ve=nv,t=mtb}
 accn=(@KX@(accn,@FLR@(accn/2048))*@CMM2@+@IVM2@)%4294967296
 P[@FVA2@]=accn
 if rotOk then P[@FEP@]=(P[@FEP@]+1)%3 end
 local gs=@MX@((P[@FKE@]+st.nc*@KMC@)%2147483647,35)
 local od={}
 for pc=1,#lens do od[pc]=pc end
 for pc=#lens,2,-1 do gs=@LM@(gs) local gj=1+gs%pc od[pc],od[gj]=od[gj],od[pc] end
 local nps={} local ac2=1
 for k5=1,#lens do local pj=od[k5] nps[pj]=ac2 ac2=ac2+lens[pj] end
 local tb={}
 for pc=1,#lens do
  local o=off[pc] local q3=nps[pc] local ln=lens[pc]
  for z2=0,ln-1 do tb[q3+z2]=rw[o+z2] end
 end
 for y3=1,ac2-1 do rw[y3]=tb[y3] end
 for y3=ac2,ac2+7 do rw[y3]=0 end
 for pc=1,#lens do off[pc]=nps[pc] end
 local pv0=P[@FVC@]
 local nv0=(pv0+1)%@KPR@
 local jt9=P[@FJT@]
 if jt9 then
  local d30=(@MX@(P[@FKE@],nv0*@GK1@+@FJTS@)-@MX@(P[@FKE@],pv0*@GK1@+@FJTS@))%16777216
  for jz3,jz4 in pairs(jt9) do jt9[jz3]=(jz4+d30)%16777216 end
 end
 P[@FVC@]=nv0
end
function @CMF@(P,ve)
 local acc=0
 local lnT=P[@FLN@] local ofT=P[@FOF@] local rwT=P[@FRW@]
 local blksC=P[@FBK@][1]
 local keyC=P[@FKE@]
 local msc=P[@FMS@]
 if msc and msc.ve==ve and msc.t then
  local mt=msc.t
  for pc2=1,#lnT do
   local o=ofT[pc2] local ln2=lnT[pc2]
   for j2=1,ln2 do
    acc=(acc*@CMM@+@BX@(rwT[o+j2-1],mt[o+j2-1]))%4294967296
   end
  end
  return acc
 end
 local mtb={}
 local ckcC=0 local ckbC=0
 for pc2=1,#lnT do
  local o=ofT[pc2]
  local wa=0 local wb=0 local wc=0 local wd=0 local we3=0 local wf3=0 local wg3=0 local wh3=0 local wi3=0 local wj3=0
  if ve~=0 then
   local s1=(ve+P[@FKSD@]*@KMC@)%2147483647 if s1<1 then s1=s1+2147483646 end
   s1=(s1+pc2*@KMA@)%4294967296
   s1=s1-(s1%256)+@BX@(s1%256,@FLR@(s1/16777216))
   s1=@KX@(s1,@FLR@(s1/8192))
   s1=(s1+@KMB@)%2147483647@MIXT1@ if s1<1 then s1=s1+2147483646 end
   @LMSTEP9@
   @LMSTEP10@
   @LMSTEP11@
   @LMSTEP12@
   we3=@LM@(wd)
   wf3=@LM@(we3)
   wg3=@LM@(wf3)
   wh3=@LM@(wg3)
   wi3=@LM@(wh3)
   wj3=@LM@(wi3)
  end
  local nbsC=blksC[pc2]
  if nbsC~=ckbC then ckbC=nbsC
   ckcC=@MX@(keyC,nbsC*@BC1@+@BC2@) ckcC=@LM@(ckcC)
  end
  local ln2=lnT[pc2]
  for j2=1,ln2 do
   local mj
   if j2<5 then mj=@FLR@(wa/256^(j2-1))%256 elseif j2<9 then mj=@FLR@(wb/256^(j2-5))%256 elseif j2<13 then mj=@FLR@(wc/256^(j2-9))%256 elseif j2<17 then mj=@FLR@(wd/256^(j2-13))%256 elseif j2<21 then mj=@FLR@(we3/256^(j2-17))%256 elseif j2<25 then mj=@FLR@(wf3/256^(j2-21))%256 elseif j2<29 then mj=@FLR@(wg3/256^(j2-25))%256 elseif j2<33 then mj=@FLR@(wh3/256^(j2-29))%256 elseif j2<37 then mj=@FLR@(wi3/256^(j2-33))%256 else mj=@FLR@(wj3/256^(j2-37))%256 end
   mtb[o+j2-1]=mj
   acc=(acc*@CMM@+@BX@(rwT[o+j2-1],mj))%4294967296
  end
 end
 P[@FMS@]={ve=ve,t=mtb}
 return acc
end
local function @CM@(P,cd,st)
 if @TW@ then @TW@() end
 local f0=P[@FCC@]
 if f0-P[@FLS@]<@VG2@ then return end
 local tg=st.nc-P[@FLC@]
 if tg<@VR2@ then return end
 if (st.nc+P[@FPH@])%@VR2@~=0 and tg<@VR3@ then return end
 local vs0=P[@FVE@][1]
 local acc=@CMF@(P,vs0)
 if (@KX@(acc,@FLR@(acc/2048))*@CMM2@+@IVM2@)%4294967296~=P[@FCK@] then @WP@() end
 @STT@[12]=(st.nc+P[@FKE@])%2147483647
 @STT2@[12]=@STT@[12]
 @KVMR@(@KPS@)
 @KVMR2@(@KPS@)
 local tv=@STT@[11]
 if not tv or tv~=@STT2@[11] then @WP@() end
 @STT@[12]=nil @STT2@[12]=nil @STT@[11]=nil @STT2@[11]=nil
 local nv=(P[@FKE@]+P[@FVC@]*@KMA@+tv)%2147483647
 if nv<1 then nv=nv+2147483646 end
 @MV@(P,nv,st)
 P[@FLS@]=f0
 P[@FLC@]=st.nc
 P[@FCK@]=P[@FVA2@]
 if P[@FCC@]<@HOTTH@ or P[@FCC@]%@HOTM@==0 then
  for kk4,kv4 in pairs(P[@FK@]) do if type(kv4)==@TST@ then P[@FK@][kk4]=nil end end
  local om9=P[@FKM@]
  local nm9=@MX@((P[@FKE@]+P[@FVC@]*@KMA@+P[@FCC@]*@KMB@)%2147483647,@FKMI@)
  if nm9<1 then nm9=nm9+2147483646 end
  if nm9~=om9 then
   for kk5,kv5 in pairs(P[@FK2@]) do P[@FK2@][kk5]=kv5-om9+nm9 end
   P[@FKM@]=nm9
  end
 end
 local zq7=P[@FCLR@] if zq7 then zq7() end
end
function @BLDR@(ni,r1)
 local blks={} local blke2={}
 if ni>0 then
  local nb9=@FLR@((ni+7)/8)
  local bb9={}
  for i9=1,nb9 do bb9[i9]=r1() end
  local bs9=1
  for pc9=1,ni do
   blks[pc9]=bs9
   local byt9=bb9[@FLR@((pc9-1)/8)+1]
   if @FLR@(byt9/2^((pc9-1)%8))%2==1 or pc9==ni then blke2[bs9]=pc9 bs9=pc9+1 end
  end
  if not blke2[bs9] and bs9<=ni then blke2[bs9]=ni end
 end
 return blks,blke2
end
function @CKVF@(rw,off,lens,ni,key,v9,ksd,blks)
 local acc=0
 local ckc=0 local ckb=0
 for pc=1,ni do
  local o=off[pc] local ln=lens[pc]
  local s1=(v9+ksd*@KMC@)%2147483647 if s1<1 then s1=s1+2147483646 end
  s1=(s1+pc*@KMA@)%4294967296
  s1=s1-(s1%256)+@BX@(s1%256,@FLR@(s1/16777216))
  s1=@KX@(s1,@FLR@(s1/8192))
  s1=(s1+@KMB@)%2147483647@MIXT1@ if s1<1 then s1=s1+2147483646 end
  @LMSTEP13@
  @LMSTEP14@
  @LMSTEP15@
  @LMSTEP16@
  local we2=@LM@(wd)
  local wf2=@LM@(we2)
  local wg2=@LM@(wf2)
  local wh2=@LM@(wg2)
  local wi2=@LM@(wh2)
  local wj2=@LM@(wi2)
  local nbs=blks[pc]
  if nbs~=ckb then ckb=nbs
   ckc=@MX@(key,nbs*@BC1@+@BC2@) ckc=@LM@(ckc)
  end
  for j5=1,ln do
   local mj
   if j5<5 then mj=@FLR@(wa/256^(j5-1))%256 elseif j5<9 then mj=@FLR@(wb/256^(j5-5))%256 elseif j5<13 then mj=@FLR@(wc/256^(j5-9))%256 elseif j5<17 then mj=@FLR@(wd/256^(j5-13))%256 elseif j5<21 then mj=@FLR@(we2/256^(j5-17))%256 elseif j5<25 then mj=@FLR@(wf2/256^(j5-21))%256 elseif j5<29 then mj=@FLR@(wg2/256^(j5-25))%256 elseif j5<33 then mj=@FLR@(wh2/256^(j5-29))%256 elseif j5<37 then mj=@FLR@(wi2/256^(j5-33))%256 else mj=@FLR@(wj2/256^(j5-37))%256 end
   acc=(acc*@CMM@+@BX@(rw[o+j5-1],mj))%4294967296
  end
 end
 return acc
end
local @FBQ@=function(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) if fr==false then fr={P=P,st=st,uv=uv,r=r,m=m,va=va,vo=vo,jc=jc,halt=halt} end fr.va=va fr.vo=vo fr.jc=jc fr.halt=halt   pc=ins[8](fr,r,m,ins,pc) return pc,fr.va,fr.vo,fr.jc,fr.halt,fr end
@JK2@
@HANDLERS@
function @PL@(id,st)
 local P=st.pr[id]
 if P then return P end
 local ord=@VD2@[id] or 0
 if ord<2 then @WP@() end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("PL id="..id.." ord="..ord) end
 local sc=@SS@[ord]
 if not sc then @WP@() end
 if @CK@(sc[3],(@K@[1]+ord*@KMC@)%4294967296)~=@CKU@[ord] then @WP@() end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("SECOK ord="..ord) end
 local key=(@K@[3]+(id-1)*@KMA@)%2147483647
 if key<1 then key=key+2147483646 end
 local pv=@AN@
 if ord>2 then local pq=@SS@[ord-1] if pq then pv=@CKU@[ord-1] end end
 key=(key+(@VD@[id] or 0)+pv)%2147483647
 if @CCON@==1 then
  local kq6={}
  for j6=1,8 do kq6[j6]=@MX@(@KX@(@K@[3],@CCB1@+(j6-1)*@CCS@),@CCM@+(j6-1)*@CCMS@) end
  local cb6=@CCB@(kq6,(@K@[3]+(id-1)*@CCNS@)%4294967296,0,0,0)
  key=(key+cb6[1]%2147483647+@EF@*@CCE@)%2147483647
 end
 if key<1 then key=key+2147483646 end

 local wq={} for v=1,@NOP@ do wq[v]=v end
 local ws=key
 for v=@NOP@,2,-1 do ws=@LM@(ws) local wj=1+ws%v wq[v],wq[wj]=wq[wj],wq[v] end
 local lw={}
 local ls=key%2147483647 if ls<1 then ls=ls+2147483646 end
 for v=1,@NOP@ do
  ls=@LM@(ls)
  local g=@FM@[v] local q=g  if g==0 or g==5 then if ls%2~=0 then q=5 else q=0 end
  elseif g==1 or g==6 then if ls%2~=0 then q=6 else q=1 end
  elseif g==3 or g==7 then if ls%2~=0 then q=7 else q=3 end end
  lw[v]=q
 end
 local wv={} local wf={}
 for v=1,@NOP@ do wv[wq[v]]=v wf[wq[v]]=lw[v] end
 local tp={}
 local ts=@MX@((key+st.nc*@KMA@)%2147483647,34)
 for v=1,@NOP@ do tp[v]=v end
 for v=@NOP@,2,-1 do ts=@LM@(ts) local tj=1+ts%v tp[v],tp[tj]=tp[tj],tp[v] end
 local dm={}
 local s2v={} local s2vbox={s2v}
 for v=1,@NOP@ do s2v[tp[wq[v]]]=v end
 if @KMAP@==0 then
  for v=1,@NOP@ do local vv=@VAR@[v] if vv then dm[tp[wq[v]]]=vv[1+@LM@(key+v*@KMC@+st.nc*@KMB@)%#vv] else dm[tp[wq[v]]]=@D@[v] end end
 end
 local function dmr(k)
  local h=dm[k]
  if not h then
   local v=s2vbox[1][k]
   if not v then @WP@() end
   local vv=@VAR@[v]
   if vv then h=vv[1+@LM@(key+v*@KMC@+st.nc*@KMB@)%#vv] else h=@D@[v] end
   dm[k]=h
  end
  return h
 end

 local pd9=sc[3]
 local snv2=@MX@(key,@PX2@)
 local kw9={} for j9=1,8 do kw9[j9]=@MX@(@KX@(key,snv2),@KCB@+j9*@KCBS@) end
 local s99=@KSBB@(kw9,snv2,0,#pd9)
 local tn9=#pd9
 local t99={} for t19=1,tn9 do t99[t19]=@CHR@(@BX@(@BX@(@BYT@(pd9,t19),s99[tn9+1-t19]),s99[t19])) end
 pd9=@CAT@(t99)
 local d=@IZ@(@HFC@(@DM@(pd9,key)))
 if not d then @WP@() end
 local cur=1
@RDRS@
 local hq={1,2,3,4,5,6,7,8,9}
 local hs0=(key*@KSD@+@KSC@)%2147483647
 if hs0<1 then hs0=hs0+2147483646 end
 for hv=9,2,-1 do hs0=@LM@(hs0) local hj0=1+hs0%hv hq[hv],hq[hj0]=hq[hj0],hq[hv] end
 local np,va,rb,nu,nr,nk,nc,ni,nf=0,0,0,0,0,0,0,0,0
 for hv=1,9 do
  local hz=hq[hv]
  if hz==1 then np=r2() elseif hz==2 then va=r1() elseif hz==3 then rb=r1()
  elseif hz==4 then nu=r2() elseif hz==5 then nr=r2() elseif hz==6 then nk=r2()
  elseif hz==7 then nc=r2() elseif hz==8 then ni=r2() else nf=r2() end
 end
 local hqs="" for hv2=1,9 do hqs=hqs..tostring(hq[hv2]).."," end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("HQ hq="..hqs.." precur="..cur) end
 local uvs={}
 for i=1,nu do local kd=r1() local ix=@KX2@(r2(),@FLR@(@MX@(key,400+i)/65536)) uvs[i]={kd,ix} end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("UVS cur="..cur) end
 local kct={}
 local pid=st.nc
 local kse={}
 local @CHN@=key
 local ldx=@MTH@[@LDXIDX@]
 @LDXG@
 if @RDBG@==1 then @ENV@[@PNMPRT@]("KCT cur="..cur) end
 local tw0={[0]=0,1,2,3,4,5,6}
 local ts2=(key+@KSB@)%2147483647
 if ts2<1 then ts2=ts2+2147483646 end
 for tz=6,1,-1 do ts2=@LM@(ts2) local tj2=ts2%(tz+1) tw0[tz],tw0[tj2]=tw0[tj2],tw0[tz] end
 local ttg={} for tz=0,6 do ttg[tw0[tz]]=tz end
 for i=1,nk do
  local ty=ttg[r1()]
  if ty==nil then @WP@() end
  if ty==3 then
   local ln=r1()
   if cur+ln-1>#d then @WP@() end
   local s3v=@SUB@(d,cur,cur+ln-1)
   cur=cur+ln
   local pl3={3}
   for q9=1,ln do pl3[q9+1]=@BYT@(s3v,q9) end
   kct[i]=@KCT@(key,st.nc,i,pl3)
   @CHN@=@LM@(@CHN@)
  elseif ty==6 then
   local ci=@MX@(@CHN@,i)
   local c2=@LM@(ci)
   local b1=@KX@(r1(),@FLR@(ci/16777216)%256)
   local b2=@KX@(r1(),@FLR@(ci/65536)%256)
   local b3=@KX@(r1(),@FLR@(ci/256)%256)
   local b4=@KX@(r1(),ci%256)
   local b5=@KX@(r1(),@FLR@(c2/16777216)%256)
   local b6=@KX@(r1(),@FLR@(c2/65536)%256)
   local b7=@KX@(r1(),@FLR@(c2/256)%256)
   local b8=@KX@(r1(),c2%256)
   kct[i]=@KCT@(key,st.nc,i,{6,b1,b2,b3,b4,b5,b6,b7,b8})
   @CHN@=@LM@(@CHN@)
  elseif ty==4 then
   local sg=r1() local mv=0 local sh=1 local vc9=0
   local vb={} local vbk=0
   while true do local bb=r1() vbk=vbk+1 vb[vbk]=bb mv=mv+(bb%128)*sh if bb<128 then break end sh=sh*128 vc9=vc9+1 if vc9>7 then @WP@() end end
   local pl4={4,sg}
   for q9=1,vbk do pl4[q9+2]=vb[q9] end
   local z4=2+vbk
   if sg==1 then
    @CHN@=(@CHN@+(mv%2147483647)*@KMB@)%2147483647
    pl4[z4+1]=0 pl4[z4+2]=0 pl4[z4+3]=0 pl4[z4+4]=0
   else
    local ci=@MX@(@CHN@,i)
    local vu=@KX@(mv,ci)
    @CHN@=(@CHN@+(vu%2147483647)*@KMB@)%2147483647
    if vu>=2147483648 then vu=vu-4294967296 end
    pl4[z4+1]=ci%256 pl4[z4+2]=@FLR@(ci/256)%256 pl4[z4+3]=@FLR@(ci/65536)%256 pl4[z4+4]=@FLR@(ci/16777216)%256
   end
   if @CHN@<1 then @CHN@=@CHN@+2147483646 end
   kct[i]=@KCT@(key,st.nc,i,pl4)
  elseif ty==5 then
   kse[i]=@KX@(r2(),@MX@(@CHN@,i+7777)%65536)
   @CHN@=@LM@(@CHN@)
  elseif ty==1 then
   kct[i]=@KCT@(key,st.nc,i,{1})
   @CHN@=@LM@(@CHN@)
  elseif ty==2 then
   kct[i]=@KCT@(key,st.nc,i,{2})
   @CHN@=@LM@(@CHN@)
  else
   @CHN@=@LM@(@CHN@)
  end
 end
 local ksd=@CHN@
 local kids={}
 for i=1,nc do kids[i]=r2() end
 local m0={}
 local mr0=nr+32
 for v=1,mr0 do m0[v]=v end
 local ws0=key
 for v=mr0,2,-1 do ws0=@LM@(ws0) local wj=1+ws0%v m0[v],m0[wj]=m0[wj],m0[v] end
 local mpool={}
 local ws1=(key*3+st.nc*11+7)%2147483646+1
 if ws1<1 then ws1=ws1+2147483646 end
 for pv0=1,3 do
  ws1=@LM@(ws1) if ws1<1 then ws1=ws1+2147483646 end
  mpool[pv0]=1+ws1%12
 end
 local km=@MX@(key,1008)%65536
 local asq=(key+@KSC@)%2147483647
 local afa=@LM@(asq)%247+3
 local afb=@LM@(asq+@KSD@)%251
 local afi=1 local abq=afa%251 local aeq=249
 while aeq>0 do if aeq%2==1 then afi=afi*abq%251 end abq=abq*abq%251 aeq=@FLR@(aeq/2) end
 local afi_inv=1 local abq2=afi local aeq2=249
 while aeq2>0 do if aeq2%2==1 then afi_inv=afi_inv*abq2%251 end abq2=abq2*abq2%251 aeq2=@FLR@(aeq2/2) end
 local key2=0
 local wv2
 if @BL@==1 then
  key2=(key+@K@[1]*@KSB@+@KSC@)%2147483647
  if key2<1 then key2=key2+2147483646 end
  local wq2={} for v=1,@NOP@ do wq2[v]=v end
  local ws2=key2
  for v=@NOP@,2,-1 do ws2=@LM@(ws2) local wj=1+ws2%v wq2[v],wq2[wj]=wq2[wj],wq2[v] end
  wv2={}
  for v=1,@NOP@ do wv2[wq2[v]]=v end
 end
 local wv2i
 if wv2 then wv2i={} for qa2,qb2 in pairs(wv2) do wv2i[qb2]=qa2 end end
 local wv3
 if @BL@==1 then
  local key3=(key+@KSB@*@KMA@+@KSC@+@KSD@)%2147483647
  if key3<1 then key3=key3+2147483646 end
  local wq3={} for v=1,@NOP@ do wq3[v]=v end
  local ws3=key3
  for v=@NOP@,2,-1 do ws3=@LM@(ws3) local wj3=1+ws3%v wq3[v],wq3[wj3]=wq3[wj3],wq3[v] end
  wv3={}
  for v=1,@NOP@ do wv3[wq3[v]]=v end
 end
 local wv3i
 if wv3 then wv3i={} for qa3,qb3 in pairs(wv3) do wv3i[qb3]=qa3 end end
 local key4=@MX@(key,@IK4@)
 local wq4={} for v=1,@NOP@ do wq4[v]=v end
 local ws4=key4
 for v=@NOP@,2,-1 do ws4=@LM@(ws4) local wj4=1+ws4%v wq4[v],wq4[wj4]=wq4[wj4],wq4[v] end
 local wv4={} for v=1,@NOP@ do wv4[wq4[v]]=v end
 local key5=@MX@(key,@IK5@)
 local wq5={} for v=1,@NOP@ do wq5[v]=v end
 local ws5=key5
 for v=@NOP@,2,-1 do ws5=@LM@(ws5) local wj5=1+ws5%v wq5[v],wq5[wj5]=wq5[wj5],wq5[v] end
 local wv5={} for v=1,@NOP@ do wv5[wq5[v]]=v end
 local key6=@MX@(key,@IK6@)
 local wq6={} for v=1,@NOP@ do wq6[v]=v end
 local ws6=key6
 for v=@NOP@,2,-1 do ws6=@LM@(ws6) local wj6=1+ws6%v wq6[v],wq6[wj6]=wq6[wj6],wq6[v] end
 local wv6={} for v=1,@NOP@ do wv6[wq6[v]]=v end
 local o5=@MX@(key,@IKO@)%6
 local isaB=0
 if @ISAB@==1 then isaB=@MX@(key,@IKB@)%2 end
 local code={}
 local lens={}
 local tot=0
 local lc=0
 local lnb=0
 local function rdn()
  lc=lc+1
  local m2=(lc-1)%2
  if m2==0 then lnb=r1() return lnb%16 end
  return @FLR@(lnb/16)%16
 end
 for i=1,ni do
  local lv=rdn()
  if lv==10 then
   local n1=rdn()
   local n2=rdn()
   lv=n1*16+n2
  elseif lv==9 then lv=20 elseif lv==11 then lv=21 elseif lv==12 then lv=22
  elseif lv==14 then lv=23 elseif lv==15 then lv=24
  elseif lv==1 then lv=16 elseif lv==0 then lv=19 end
  lens[i]=lv tot=tot+lv
 end
 if @RDBG@==1 then local s5="" for q=1,ni do s5=s5.." "..lens[q] end @ENV@[@PNMPRT@]("LENS ni="..ni.." tot="..tot.." lcur="..cur.." l="..s5) end
 local odr={}
 local ost=@MX@(key,@IKS@)
 for k=1,ni do odr[k]=k end
 for k=ni,2,-1 do ost=@LM@(ost) local j=1+ost%k odr[k],odr[j]=odr[j],odr[k] end
 local off={}
 local ac=1
 for i=1,ni do local pj=odr[i] off[pj]=ac ac=ac+lens[pj] end
 if cur+tot-1>#d then @WP@() end
 local rws=@SUB@(d,cur)
 cur=cur+tot
 local rw={}
 local rwi=0
 for rwc=1,tot,4096 do
  local rwe2=rwc+4095 if rwe2>tot then rwe2=tot end
  local rwp={@BYT@(rws,rwc,rwe2)}
  for rwx=1,rwe2-rwc+1 do rwi=rwi+1 rw[rwi]=rwp[rwx] end
 end
 if @RDBG@==1 then local s6="" for i=1,tot do s6=s6.." "..rw[i] end @ENV@[@PNMPRT@]("RWZ key="..key.." tot="..tot.." rw="..s6) end
 local v9=(key*@KMB@+@VEK@+@EF@)%2147483647
 if v9<1 then v9=v9+2147483646 end
 local @K9@=@KEP@[id] or 0
 for @A9@=1,@K9@ do
  local @LA9@=3+@LM@(@MX@(key,@IKV1@+@A9@))%246
  local @LB9@=2+@LM@(@MX@(key,@IKV2@+@A9@))%2147483644
  v9=(v9*@LA9@+@LB9@)%2147483647
  if v9<1 then v9=v9+2147483646 end
 end
 local ckv=0
 local @VE@={v9}
 if @RDBG@==1 then @ENV@[@PNMPRT@]("RWJ cur="..cur) end
 local jt={}
 local nj=r2()
 for z=1,nj do
  local ji=r2()
  local jv=r1()*65536+r1()*256+r1()
  local t0=@MX@(key,ji*4+3)
  local c1=@LM@(t0) local c2=@LM@(c1) local c3=@LM@(c2)
  local h1=@FLR@(jv/65536) local h2=@FLR@(jv/256)%256 local h3=jv%256
  h1=@BX@(h1,c3%256) h2=@BX@(h2,@FLR@(c3/256)%256) h3=@BX@(h3,@FLR@(c3/65536)%256)
  jv=h1*65536+h2*256+h3
  jt[ji]=jv
 end
 local jv9=@MX@(key,@FJTS@)%16777216
 for jz1,jz2 in pairs(jt) do jt[jz1]=(jz2+jv9)%16777216 end
 local fl={}
 for i=1,nf do local stt=r4() local pp=r4() fl[stt]=pp end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("FL cur="..cur) end
 local blks,blke2=@BLDR@(ni,r1)
 ckv=@CKVF@(rw,off,lens,ni,key,v9,ksd,blks)
 ckv=@KX@(ckv,@FLR@(ckv/2048))
 ckv=(ckv*@CMM2@+@IVM2@)%4294967296
 if @RDBG@==1 then @ENV@[@PNMPRT@]("CKV id="..id.." got="..ckv.." want="..@CK3@[id]) end
 if ckv~=@CK3@[id] then @WP@() end
 if @RDBG@==1 then @ENV@[@PNMPRT@]("CUR id="..id.." cur="..cur.." dlen="..#d) end
 if cur~=#d+1 then @WP@() end
 local pft={} local stt={}
 local nkm0=@MX@((key+@KSC@)%2147483647,@FKMI@)
 if nkm0<1 then nkm0=nkm0+2147483646 end
 local ld=function(pc)
  local bs=blks[pc]
  if not bs then @WP@() end
  local be=blke2[bs] or pc
  local chc=@MX@(key,bs*@BC1@+@BC2@) chc=@LM@(chc)
  for p2=bs,be do
   local q2=p2-bs+1
   local ca9=@LM@(@MX@(chc,q2*@BC4@+@BC5@)) local cb9=@LM@(ca9) local cc9=@LM@(cb9) local cd9=@LM@(cc9) local ce9=@LM@(cd9) local cf9=@LM@(ce9) local cg9=@LM@(cf9) local ch9=@LM@(cg9) local ci9=@LM@(ch9) local cj9=@LM@(ci9)
   local lb={}
   local o=off[p2]
   if not o then @WP@() end
   local ln=lens[p2]
   local pw=pft[p2]
   local st=stt[p2]
   if not pw then
    local s0=@MX@(key,p2)
    local sa=@LM@(s0) local sb=@LM@(sa)
    local zc3=@LM@(sb)
    local w1=sa%256 local w2=@FLR@(sa/256)%256 local w3=@FLR@(sa/65536)%256 local w4=@FLR@(sa/16777216)%256
    local w5=sb%256 local w6=@FLR@(sb/256)%256 local w7=@FLR@(sb/65536)%256 local w8=@FLR@(sb/16777216)%256
    local sb3=@LM@(sb) local w9=sb3%256 local w10=@FLR@(sb3/256)%256
    local w11=@FLR@(sb3/65536)%256 local w12=@FLR@(sb3/16777216)%256 local sb4=@LM@(sb3) local w13=sb4%256
    local sb5=@LM@(sb4) local w17=sb5%256 local sb6=@LM@(sb5)
    local sb7=@LM@(sb6)
    local sb8=@LM@(sb7)
    local sb9=@LM@(sb8)
    if @BL@==1 then
     local t0=@MX@(key2,p2)
     local c1=@LM@(t0) local c2=@LM@(c1)
     w2=@BX@(w2,c1%256) w3=@BX@(w3,@FLR@(c1/256)%256) w4=@BX@(w4,@FLR@(c1/65536)%256) w5=@BX@(w5,@FLR@(c1/16777216)%256)
     w6=@BX@(w6,c2%256) w7=@BX@(w7,@FLR@(c2/256)%256) w8=@BX@(w8,@FLR@(c2/65536)%256)
     local c3=@LM@(c2) local c4=@LM@(c3)
     w9=@BX@(w9,@FLR@(c2/16777216)%256) w10=@BX@(w10,c3%256)
     w11=@BX@(w11,@FLR@(c3/256)%256) w12=@BX@(w12,@FLR@(c3/65536)%256) w13=@BX@(w13,@FLR@(c3/16777216)%256)
    end
    pw={1,2,3,4,5,6,7,8,9,10,11,12}
    if ln>13 then for pwx=13,ln-1 do pw[pwx]=pwx end end
    local pn0=ln-1
    if isaB==1 then
     local ol6={}
     for m7=0,ln-1 do ol6[m7]=m7 end
     local ps5=@LM@(@LM@(zc3))
     for m7=ln-1,1,-1 do ps5=@LM@(ps5) local qp5=ps5%(m7+1) ol6[m7],ol6[qp5]=ol6[qp5],ol6[m7] end
     pw[0]=ol6[0]
     for m7=1,ln-1 do pw[m7]=ol6[m7] end
    elseif pn0>1 then
     local ps4=@LM@(zc3)
     for m=pn0,2,-1 do ps4=@LM@(ps4) local qp=1+ps4%m pw[m],pw[qp]=pw[qp],pw[m] end
    end
    st={[0]=w1,zo=zc3%251,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,@FLR@(sb4/256)%256,@FLR@(sb4/65536)%256,@FLR@(sb4/16777216)%256,w17,@FLR@(sb5/256)%256,@FLR@(sb5/65536)%256,@FLR@(sb5/16777216)%256,sb6%256,@FLR@(sb6/256)%256,@FLR@(sb6/65536)%256,@FLR@(sb6/16777216)%256,sb7%256,@FLR@(sb7/256)%256,@FLR@(sb7/65536)%256,@FLR@(sb7/16777216)%256,sb8%256,@FLR@(sb8/256)%256,@FLR@(sb8/65536)%256,@FLR@(sb8/16777216)%256,sb9%256,@FLR@(sb9/256)%256,@FLR@(sb9/65536)%256,@FLR@(sb9/16777216)%256}
    pft[p2]=pw
    stt[p2]=st
   end
   local wa9,wb9,wc9,wd9,we9,wf9,wg9,wh9,wi9,wj9=0,0,0,0,0,0,0,0,0,0
   local vs=@VE@[1]
   if vs~=0 then
    local w0=(vs+ksd*@KMC@)%2147483647 if w0<1 then w0=w0+2147483646 end
    w0=(w0+p2*@KMA@)%4294967296
    w0=w0-(w0%256)+@BX@(w0%256,@FLR@(w0/16777216))
    w0=@KX@(w0,@FLR@(w0/8192))
    w0=(w0+@KMB@)%2147483647@MIXT5@ if w0<1 then w0=w0+2147483646 end
    @LMSTEP17@
    @LMSTEP18@
    @LMSTEP19@
    @LMSTEP20@
    we9=@LM@(wd9)
    wf9=@LM@(we9)
    wg9=@LM@(wf9)
    wh9=@LM@(wg9)
    wi9=@LM@(wh9)
    wj9=@LM@(wi9)
   end
   local pn=ln-1
   for m=1,pn do
    local s2=pw[m]
    local eb9
    if s2<4 then eb9=@FLR@(ca9/256^s2)%256 elseif s2<8 then eb9=@FLR@(cb9/256^(s2-4))%256 elseif s2<12 then eb9=@FLR@(cc9/256^(s2-8))%256 elseif s2<16 then eb9=@FLR@(cd9/256^(s2-12))%256 elseif s2<20 then eb9=@FLR@(ce9/256^(s2-16))%256 elseif s2<24 then eb9=@FLR@(cf9/256^(s2-20))%256 elseif s2<28 then eb9=@FLR@(cg9/256^(s2-24))%256 elseif s2<32 then eb9=@FLR@(ch9/256^(s2-28))%256 elseif s2<36 then eb9=@FLR@(ci9/256^(s2-32))%256 else eb9=@FLR@(cj9/256^(s2-36))%256 end
    local vb9
    if s2<4 then vb9=@FLR@(wa9/256^s2)%256 elseif s2<8 then vb9=@FLR@(wb9/256^(s2-4))%256 elseif s2<12 then vb9=@FLR@(wc9/256^(s2-8))%256 elseif s2<16 then vb9=@FLR@(wd9/256^(s2-12))%256 elseif s2<20 then vb9=@FLR@(we9/256^(s2-16))%256 elseif s2<24 then vb9=@FLR@(wf9/256^(s2-20))%256 elseif s2<28 then vb9=@FLR@(wg9/256^(s2-24))%256 elseif s2<32 then vb9=@FLR@(wh9/256^(s2-28))%256 elseif s2<36 then vb9=@FLR@(wi9/256^(s2-32))%256 else vb9=@FLR@(wj9/256^(s2-36))%256 end
    lb[m+1]=@BX@(@BX@(@BX@(rw[o+s2],vb9),st[s2]),eb9)
   end
   if @RDBG@==1 then local s3="" for q=2,ln do s3=s3.." "..(lb[q] or -999) end @ENV@[@PNMPRT@]("LBZ key="..key.." pc="..p2.." ln="..ln.." "..s3) end
   local tp2=P[@FTP@]
   local b1
   local b19
   if isaB==1 then
    local s91=pw[0]
    if s91<4 then b19=@FLR@(wa9/256^s91)%256 elseif s91<8 then b19=@FLR@(wb9/256^(s91-4))%256 elseif s91<12 then b19=@FLR@(wc9/256^(s91-8))%256 elseif s91<16 then b19=@FLR@(wd9/256^(s91-12))%256 elseif s91<20 then b19=@FLR@(we9/256^(s91-16))%256 elseif s91<24 then b19=@FLR@(wf9/256^(s91-20))%256 elseif s91<28 then b19=@FLR@(wg9/256^(s91-24))%256 elseif s91<32 then b19=@FLR@(wh9/256^(s91-28))%256 elseif s91<36 then b19=@FLR@(wi9/256^(s91-32))%256 else b19=@FLR@(wj9/256^(s91-36))%256 end
    b1=@BX@(@BX@(rw[o+s91],b19),st[0])
   else
    b1=@BX@(@BX@(rw[o],wa9%256),st[0])
   end
   local x5=(b1-st.zo)%251
   local y5=((x5-afb+502)*afi)%251
   local u5
   if o5==0 then u5=wv4[wv5[wv6[y5]]]
   elseif o5==1 then u5=wv4[wv6[wv5[y5]]]
   elseif o5==2 then u5=wv5[wv4[wv6[y5]]]
   elseif o5==3 then u5=wv5[wv6[wv4[y5]]]
   elseif o5==4 then u5=wv6[wv4[wv5[y5]]]
   else u5=wv6[wv5[wv4[y5]]] end
   local t
   if @BL@==1 then
    if P[@FEP@]==1 then t=wv2[u5] elseif P[@FEP@]==2 then t=wv3[u5] else t=u5 end
   else t=u5 end
   local op=wv[t]
   if not op then @WP@() end
   local kmv=@MX@(key,p2*@GK2@+op)%65536
   local L=wf[t]
   if ln<@MWLN@[L] then @WP@() end
   local b2=lb[2] local b3=lb[3] local b4=lb[4] local b5=lb[5] local b6=lb[6] local b7=lb[7] local b8=lb[8]
   local b9=lb[9] local b10=lb[10]
   local b11=lb[11] local b12=lb[12] local b13=lb[13] local b14=lb[14] local b15=lb[15] local b16=lb[16]
   local b17=lb[17] local b18=lb[18] local b19d=lb[19]
   local b20,b21,b22,b23,b24
   if ln>19 then b20=lb[20] b21=lb[21] b22=lb[22] b23=lb[23] b24=lb[24] end
   local b25,b26,b27,b28,b29,b30,b31,b32
   if ln>24 then b25=lb[25] b26=lb[26] b27=lb[27] b28=lb[28] b29=lb[29] b30=lb[30] b31=lb[31] b32=lb[32] end
   local b33,b34,b35,b36
   if ln>32 then b33=lb[33] b34=lb[34] b35=lb[35] b36=lb[36] end
   local a,b2v,c2v,sv,kv=0,0,0,0,0
   local a2v,b2v2,c2v2=0,0,0
   local a3v,b3v2,c3v2,kv3=0,0,0,0
   local a4v,b4v2,c4v2,kvB,kv4=0,0,0,0,0
   local a5v,b5v2,c5v2,kv5=0,0,0,0
   local a6v,b6v2,c6v2,kv6=0,0,0,0
   local a7v,b7v2,c7v2,kv7=0,0,0,0
   local a8v,b8v2,c8v2,kv8=0,0,0,0
   local a9v,b9v2,c9v2,kv9=0,0,0,0
   if L==0 then a=b2 b2v=b3 c2v=b4
   elseif L==1 then a=b2 b2v=b3
   elseif L==2 then a=b2
   elseif L==3 then a=b2 kv=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km)
   elseif L==4 then
    a=b2 sv=(isaB==1 and (b3+b4*256+b5*65536) or (b3*65536+b4*256+b5))
    if @JS@[op] then sv=0
    else
     local m=@MX@(key,p2*4+1)%16777216
     sv=(sv-m)%16777216
     if sv>=8388608 then sv=sv-16777216 end
    end
   elseif L==5 then b2v=b2 a=b3 c2v=b4
   elseif L==6 then b2v=b2 a=b3
   elseif L==7 then kv=ku((isaB==1 and (b2+b3*256) or (b2*256+b3)),km) a=b4
   elseif L==8 then a=b2 b2v=b3 kv=ku((isaB==1 and (b4+b5*256) or (b4*256+b5)),km)
   elseif L==9 then a=b2 kv=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km) b2v=ku((isaB==1 and (b5+b6*256) or (b5*256+b6)),km)
   elseif L==10 then a=b2 c2v=b3
   elseif L==11 then a=b2 b2v=b3
   elseif L==12 then a=b2 b2v=b3 c2v=b4 sv=b5 kv=ku((isaB==1 and (b6+b7*256) or (b6*256+b7)),km)
   elseif L==13 then
    a=b2 b2v=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km) c2v=b5 sv=b6 kv=ku((isaB==1 and (b7+b8*256) or (b7*256+b8)),km)
   elseif L==14 then a=b2 kv=ku((isaB==1 and (b6+b7*256) or (b6*256+b7)),km)
   elseif L==15 then
    a=b2 b2v=b3
    sv=(isaB==1 and (b4+b5*256+b6*65536) or (b4*65536+b5*256+b6))
    if not @JS@[op] then
     local m=@MX@(key,p2*4+1)%16777216
     sv=(sv-m)%16777216
     if sv>=8388608 then sv=sv-16777216 end
    end
   elseif L==16 then a=b2 kv=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km) b2v=ku((isaB==1 and (b5+b6*256) or (b5*256+b6)),km)
   elseif L==17 then a=b2 b2v=b3 c2v=b4 a2v=b5 b2v2=b6 c2v2=b7
   elseif L==18 then
    a=b2 b2v=b3 c2v=b4 a2v=b5 b2v2=b6 kv=ku((isaB==1 and (b7+b8*256) or (b7*256+b8)),km)
   elseif L==19 then
    a=b2 b2v=b3 c2v=b4 a2v=b5 b2v2=b6 c2v2=b7 a3v=b8 b3v2=b9 c3v2=b10
   elseif L==20 then
    a=b2 b2v=b3 c2v=b4 a2v=b5 b2v2=b6 c2v2=b7 a3v=b8 kv3=ku((isaB==1 and (b9+b10*256) or (b9*256+b10)),km)
   elseif L==21 then
    a=b2 kv=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km) a2v=b5 b2v2=b6 c2v2=b7 a3v=b8 b3v2=b9 c3v2=b10
   elseif L==22 then
    a=b2 kv=ku((isaB==1 and (b3+b4*256) or (b3*256+b4)),km) a2v=b5 b2v2=b6 c2v2=b7 a3v=b8 kv3=ku((isaB==1 and (b9+b10*256) or (b9*256+b10)),km)
@QPDEC@
@HEXDEC@
   end
   if op~=@CLSID@ and (L==3 or L==7 or L==8 or L==9 or L==12 or L==13 or L==14 or L==16 or L==18 or L==21 or L==22) then kv=@KX2@(kv,kmv) end
   if L==20 or L==22 then kv3=@KX2@(kv3,kmv) end
@QPXOR@
@HEXXOR@
   local mp=@SMP@[op]
   if not mp then @WP@() end
   local t8
   if L==17 or L==18 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kv}
   elseif L>=19 and L<=22 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3}
   elseif L>=151 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4,[22]=a5v,[23]=b5v2,[24]=c5v2,[25]=kv5,[26]=a6v,[27]=b6v2,[28]=c6v2,[29]=kv6,[30]=a7v,[31]=b7v2,[32]=c7v2,[33]=kv7,[34]=a8v,[35]=b8v2,[36]=c8v2,[37]=kv8,[38]=a9v,[39]=b9v2,[40]=c9v2,[41]=kv9}
   elseif L>=143 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4,[22]=a5v,[23]=b5v2,[24]=c5v2,[25]=kv5,[26]=a6v,[27]=b6v2,[28]=c6v2,[29]=kv6,[30]=a7v,[31]=b7v2,[32]=c7v2,[33]=kv7,[34]=a8v,[35]=b8v2,[36]=c8v2,[37]=kv8}
   elseif L>=135 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4,[22]=a5v,[23]=b5v2,[24]=c5v2,[25]=kv5,[26]=a6v,[27]=b6v2,[28]=c6v2,[29]=kv6,[30]=a7v,[31]=b7v2,[32]=c7v2,[33]=kv7}
   elseif L>=71 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4,[22]=a5v,[23]=b5v2,[24]=c5v2,[25]=kv5,[26]=a6v,[27]=b6v2,[28]=c6v2,[29]=kv6}
   elseif L>=39 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4,[22]=a5v,[23]=b5v2,[24]=c5v2,[25]=kv5}
   elseif L>=23 then
    t8={[1]=tp2[t],[2]=a,[3]=b2v,[4]=c2v,[6]=kv,[7]=op,[8]=dmr(tp2[t]),[9]=a2v,[10]=b2v2,[11]=c2v2,[12]=kvB,[14]=a3v,[15]=b3v2,[16]=c3v2,[17]=kv3,[18]=a4v,[19]=b4v2,[20]=c4v2,[21]=kv4}
   else
    t8={[1]=tp2[t],[mp[1]]=a,[mp[2]]=b2v,[mp[3]]=c2v,[mp[4]]=sv,[mp[5]]=kv,[7]=op,[8]=dmr(tp2[t])}
   end
   local cl9=@CSARRV@[op]
   if cl9 then
    for ci=1,#cl9 do
     local s9=cl9[ci]
     t8[s9]=@KS@(P,t8[s9])
    end
   end
   t8[13]=be
   code[p2]=t8
   chc=(chc+op*@GK1@+q2*@BC3@)%2147483647
   if chc<1 then chc=chc+2147483646 end
   chc=@MX@(chc,q2*@BC6@+@BC7@)
  end
  return code[pc]
 end
 P={[@FNP@]=np,[@FVA@]=va,[@FUV@]=uvs,[@FK@]={},[@FK2@]={},[@FKM@]=nkm0,[@FKCT@]=kct,[@FKS@]=kse,[@FPR@]=pid,[@FCO@]=code,[@FFL@]=fl,[@FKD@]=kids,[@FKE@]=key,[@FNR@]=nr,[@FRB@]=rb,[@FPOL@]={},[@FPSP@]=rb+nr+28,[@FDM@]=dm,[@FTP@]=tp,[@FTN@]=st.nc,[@FLD@]=ld,[@FJT@]=jt,[@FM0@]=m0,[@FMP@]=mpool,[@FVE@]=@VE@,[@FVC@]=0,[@FRW@]=rw,[@FLN@]=lens,[@FOF@]=off,[@FCC@]=0,[@FBK@]={blks,blke2},[@FLS@]=0,[@FLC@]=0,[@FCK@]=ckv,[@FVA2@]=0,[@FMS@]={ve=0,t=false},[@FKSD@]=ksd,[@FDQ@]=wq,[@FDMK@]=s2vbox,[@FPH@]=key%@VR2@,[@FEP@]=(1+(@KEP@[id] or 0))%3,[@FAFI@]=afi,[@FAFB@]=afb,[@FAII@]=afi_inv,[@FW2@]=wv2,[@FW2I@]=wv2i,[@FW3@]=wv3,[@FW3I@]=wv3i,[@FIB@]=isaB,[@FCLR@]=function() for zq1,zq2 in pairs(code) do code[zq1]=nil end for zq3,zq4 in pairs(pft) do pft[zq3]=nil end for zq5,zq6 in pairs(stt) do stt[zq5]=nil end for zq9,zq10 in pairs(dm) do dm[zq9]=nil end end}
 st.pr[id]=P
 P.st=st
 return P
end
@RN@=function(P,uv,st,...)
 local n4=(st.nc+P[@FPH@])%4
 if P[@FTN@]~=n4 then @TRP@(P,st) end
 local vo=false
 local jc=false
 local va=false
 local halt=false
 local fr=false
 local r
@FRPOOL_POP@
 local MR=P[@FNR@]+12
 local mp=P[@FMP@]
 local m=mp[1+(P[@FCC@]+P[@FPH@])%3]
 local rb=P[@FRB@]
 local np=P[@FNP@]
 if P[@FVA@]==1 then
  local args=@PK@(...)
  for i=1,np do r[rb+i+m]=args[i] end
  local nv=args.n-np
  if nv<0 then nv=0 end
  va={n=nv}
  for i=1,nv do va[i]=args[np+i] end
 else
 local a1,a2,a3,a4,a5,a6,a7,a8=...
 if np<1 then
 elseif np==1 then r[rb+1+m]=a1
 elseif np==2 then r[rb+1+m]=a1 r[rb+2+m]=a2
 elseif np==3 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3
 elseif np==4 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3 r[rb+4+m]=a4
 elseif np==5 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3 r[rb+4+m]=a4 r[rb+5+m]=a5
 elseif np==6 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3 r[rb+4+m]=a4 r[rb+5+m]=a5 r[rb+6+m]=a6
 elseif np==7 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3 r[rb+4+m]=a4 r[rb+5+m]=a5 r[rb+6+m]=a6 r[rb+7+m]=a7
 elseif np==8 then r[rb+1+m]=a1 r[rb+2+m]=a2 r[rb+3+m]=a3 r[rb+4+m]=a4 r[rb+5+m]=a5 r[rb+6+m]=a6 r[rb+7+m]=a7 r[rb+8+m]=a8
 else
  local na=select('#',...)
  for i=9,np do if i<=na then r[rb+i+m]=select(i,...) end end
 end
  end
 local code=P[@FCO@]
 local dm=P[@FDM@]
 local pc=1
 local tk=0
 local rc=0
 local rk=0
 while true do
   local ins=code[pc]
   if not ins then ins=P[@FLD@](pc) if not ins then @WP@() end code[pc]=ins end
   local bs9=pc
   local be9=ins[13]
   repeat
    pc=pc+1
    local t=ins[7]
    @HOTDISP@
    if pc<bs9 or pc>be9 then break end
    ins=code[pc]
    if not ins then ins=P[@FLD@](pc) if not ins then @WP@() end code[pc]=ins end
   until false
   tk=tk+(pc-bs9)
   if pc<1 then break end
   if tk>@ROT@ then
    tk=0
    @RT@(st)
    if @PSF@>0 and st.nc>@PSD@ then
     if st.nc>@PSD2@ then @WP@() end
     m=1+(((P[@FKE@]*(3+st.nc%7)+st.nc*11+7)%2147483646+1)%12)
     if vo then for rg9,c9 in pairs(vo) do if c9.r then c9.m=m end end end
     @PSD@=st.nc+((@MX@(@K@[3]+st.nc,921)%31)+3)*@ROT@
    end
    rk=rk+1
    if rk>=@RROT@ then
     rk=0
     jc=false
     local ws2=(P[@FKE@]*(3+rc*2)+st.nc*11+tk+7)%2147483646+1
     local m2=1+ws2%12
     local rz={}
     for i=1,MR do rz[i]=r[i+m] end
     for i=1,MR do r[i+m2]=rz[i] end
     m=m2
     if vo then for rg9,c9 in pairs(vo) do if c9.r then c9.m=m2 end end end
     rc=rc+1
     if rc>=@CMK@ then rc=0 @CM@(P,code,st) end
    end
   end
  end
 local f09=P[@FCC@]
 if @TW@ or f09-P[@FLS@]>=@VG2@ then @CM@(P,code,st) end
 P[@FCC@]=f09+1
 if vo then @CL@(vo,r,m,0) end
@FRPOOL_PUSH@
 local out=halt
 if not out then @WP@() end
 if out.t then return out.f(@UPK@(out.a,1,out.n)) end
 local on=out.n
 if on==1 then return out[1] end
 if on==2 then return out[1],out[2] end
 if on==0 then return end
 return @UPK@(out,1,out.n)
end
@JK3@
local @IST@={nc=0,sc={},pr={}}
@TW@=function()
@TW@=nil
@FAKEBOOT@
@SIGCHK@
@B@=nil
end
if @RDBG@==1 then @ENV@[@PNMPRT@]("DBG d5-prepl") end
local e0=@PL@(1,@IST@)
return @MC@(e0,{})(...)
)TMPL";

    {
        auto rep = [&tmplT](const std::string& a, const std::string& b) {
            size_t p = 0;
            while ((p = tmplT.find(a, p)) != std::string::npos) {
                tmplT.replace(p, a.size(), b);
                p += b.size();
            }
        };
                if (rng.chance(0.6)) rep("16777216", "(256*256*256)");
                if (rng.chance(0.6)) rep("65536", "(256*256)");
                if (rng.chance(0.6) && g_bc.ma > 4096) {
                    std::uint32_t hiP = g_bc.ma & 0xFFFF0000u;
                    std::uint32_t loP = g_bc.ma - hiP;
                    rep("*@KMA@", "*(" + std::to_string(hiP) + "+" + std::to_string(loP) + ")");
                }
                if (rng.chance(0.5)) rep("local b1=@BX@(@BX@(rw[o],v1),st[0])", "local b1=@BX@(st[0],@BX@(rw[o],v1))");
                if (rng.chance(0.5)) rep("(b1-st.zo)%251", "(b1+251-st.zo)%251");
                if (rng.chance(0.5)) rep("((x5-afb+502)*afi)%251", "((x5+502-afb)*afi)%251");
                if (rng.chance(0.5)) rep("t[o]=@CHR@(@BYT@(s,i))", "t[o]=@SUB@(s,i,i)");
    }

    {
        std::unordered_set<std::string> extraReserve = {
            "lay", "st", "ins", "pc", "mr", "kt", "pk", "ws", "zz", "R",
            "np", "ni", "nc", "nr", "off", "cur", "z2", "P2", "op", "d",
            "o", "pg", "q0", "b3", "s3", "n5", "wj", "\113", "t", "i", "P",
            "r", "m", "f", "c", "x", "rt", "ar", "\119", "cp", "cells", "ds",
            "c0", "qx", "qy", "qz", "rs", "t1", "t2", "t3", "t4", "j9",
            "q9", "t9", "g8", "w8", "g9"
        };
        for (const auto& e2 : extraReserve) tmplNames.insert(e2);
        size_t si = 0;
        while (si < tmplT.size()) {
            char ch = tmplT[(size_t)si];
            if (ch == '@') {
                size_t se = tmplT.find('@', si + 1);
                if (se == std::string::npos) break;
                si = se + 1;
                continue;
            }
            if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_') {
                size_t sj = si;
                while (sj < tmplT.size() &&
                       ((tmplT[(size_t)sj] >= 'a' && tmplT[(size_t)sj] <= 'z') ||
                        (tmplT[(size_t)sj] >= 'A' && tmplT[(size_t)sj] <= 'Z') ||
                        (tmplT[(size_t)sj] >= '0' && tmplT[(size_t)sj] <= '9') ||
                        tmplT[(size_t)sj] == '_')) ++sj;
                tmplNames.insert(tmplT.substr(si, sj - si));
                si = sj;
            } else {
                ++si;
            }
        }
    }
    {
        static const char* genReserve[] = {
            "a", "a8", "ag2", "b", "b16", "b3", "base", "c", "c0", "c1", "c2",
            "c3", "c4", "c5", "c6", "c7", "c8", "cells", "cp", "cur", "d", "dgz",
            "ds", "e", "f", "fl", "fr", "g", "h", "halt", "i", "idx", "ins", "is",
            "j", "j9", "jc", "jm", "k", "kids", "kse", "kt", "ku", "l", "lay",
            "m", "m0", "m6", "mb", "mc", "mg", "mr", "n", "n5", "nc", "ni", "np",
            "nr", "nu2", "nv", "o", "off", "op", "p", "pc", "pg", "pi", "pk",
            "pp", "px", "q", "q0", "q6", "q7", "q8", "qe", "qr", "qr2", "qw",
            "qx", "qy", "qy2", "qz", "qz2", "r", "r1", "r2", "r4", "rg", "rs",
            "rt", "s", "s0", "s1", "s2", "s3", "s5", "sa", "sb", "sidx", "st",
            "step", "t", "t9", "tG9", "ta7", "tb7", "tmp", "u", "uv", "v", "va",
            "vb", "vk", "vkc", "vo", "w", "w7", "w9", "wd", "wj", "ws", "x",
            "y", "z", "z1", "z2", "za", "zf", "P2", "R"
        };
        for (const char* gr : genReserve) tmplNames.insert(gr);
    }


    std::string confPool;
    if (std::getenv("EXF_CONFNAMES") != nullptr &&
        std::getenv("EXF_NOCONFNAMES") == nullptr) {
        std::string bp = "lI1O0o";
        for (size_t x = bp.size() - 1; x > 0; --x) {
            size_t j = (size_t)rng.range(x + 1);
            std::swap(bp[x], bp[j]);
        }
        confPool = bp;
    }
    NameGen ng(tmplNames, confPool);
    auto N = [&]() { return ng.next(); };

    const std::string vB = N();

    const std::string vSgv = N();
    const std::string vE5kf = N();
    const std::string vE5vv = N();
    const std::string vKf = N();
    const std::string vKff = N();
    const std::string vWpe = N();
    const std::string vSka = N();
    const std::string vSkb = N();
    const std::string vSkc = N();
    const std::string vSkd = N();
    const std::string vSke = N();
    const std::string vSkf = N();
    const std::string vSkg = N();
    const std::string vSkh = N();
    const std::string vPaf = N();
    const std::string vS512 = N();
    const std::string vX8 = N();
    const std::string vXrf = N();
    const std::string vK = N();
    const std::string vFlr = N();
    const std::string vNxt = N();
    const std::string vGmt = N();
    const std::string vChr = N();
    const std::string vByt = N();
    const std::string vCat = N();
    const std::string vUpk = N();
    const std::string vEnv = N();
    const std::string vMhv = N();
    const std::string vSlv = N();
    const std::string vUkv = N();
    const std::string vXt = N();
    const std::string vEf = N();
    const std::string vGt = N();
    const std::string vAt = N();
    const std::string vOt = N();
    const std::string vA8 = N();
    const std::string vO8 = N();
    const std::string vAnd = N();
    const std::string vOrr = N();
    const std::string vCku = N();
    const std::string vNsc = N();
    const std::string vQ4 = N();
    const std::string vBx = N();
    const std::string vLm = N();
    const std::string vKx = N();
    const std::string vKx2 = N();
    const std::string vChn = N();
    const std::string vCk = N();
    const std::string vPk = N();
    const std::string vMk = N();
    const std::string vEm = N();
    const std::string vFm = N();
    const std::string vRdv = N();
    const std::string vOp = N();
    const std::string vDc = N();
    const std::string vDsp = N();
    const std::string vIv = N();
    const std::string vJs = N();
    const std::string vA1 = N();
    const std::string vA2 = N();
    const std::string vA3 = N();
    const std::string vPr = N();
    const std::string vSs = N();
    const std::string vCl = N();
    const std::string vKs = N();
    const std::string vCcb = N();
    const std::string vKsb = N();
    const std::string vKsb1 = N();
    const std::string vKct = N();
    const std::string vKcd = N();
    const std::string vGs = N();
    const std::string vSc = N();
    const std::string vPl = N();
    const std::string vMc = N();
    const std::string vRt = N();
    const std::string vRn = N();
    const std::string vRnA = N();
    const std::string vRnB = N();
    const std::string vRnC = N();
    const std::string vBt = N();
    const std::string vRb = N();
    const std::string vAl = N();
    const std::string vD8 = N();
    const std::string vIz = N();
    const std::string vDm = N();
    const std::string vVd = N();
    const std::string vPd = N();
    const std::string vPe = N();
    const std::string vDs = N();
    const std::string vEv = N();
    const std::string vSv = N();
    const std::string vWp = N();
    const std::string vWpd = N();
    const std::string vCkvf = N();
    const std::string vBldr = N();
    const std::string vCmf = N();
    const std::string vPsf = N();
    const std::string vPsd = N();
    const std::string vPsd2 = N();
    const std::string vNc = N();
    const std::string vSn = N();
    const std::string vSb = N();
    const std::string vTt = N();
    const std::string vTc = N();
    const std::string vV2 = N();
    const std::string vPv = N();
    const std::string vCk3 = N();
    const std::string vKep = N();
    const std::string vK9 = N();
    const std::string vA9 = N();
    const std::string vLa9 = N();
    const std::string vLb9 = N();
    const std::string vAn = N();
    const std::string vAn3 = N();
    const std::string vIst = N();
    const std::string vAn2 = N();
    const std::string vTw = N();
    const std::string vMk2 = N();
    const std::string vSbx = N();
    const std::string vSix = N();
    const std::string vAlb = N();
    const std::string vSub = N();
    const std::string vSm = N();
    const std::string vCra = N();
    const std::string vUv0 = N();
    const std::string vCsArr = N();
    const std::string vJr = N();
    const std::string vGnv = N();
    const std::string vSnv = N();
    const std::string vPin = N();
    const std::string vErr = N();
    const std::string vXp = N();
    const std::string vMv = N();
    const std::string vCm = N();
    const std::string vXe = N();
    const std::string vVar = N();


    const std::string vSpm = N();
    const std::string vC31 = N();
    const std::string vC31B = N();
    const std::string vC31H = N();
    const std::string vC32 = N();
    const std::string vC24 = N();
    const std::string vC23 = N();
    const std::string vC16 = N();
    const std::string genHoleFn = N();
    std::vector<GenHole> genHoles;
    std::uint32_t gK4v = 0, gK5v = 0;
    std::uint32_t gWmSeal = 0, gWmCmm = 0, gWmP7 = 0, gWmLG = 0, gWmLC = 0;
    const std::string vTrp = N();
    const std::string vLt = N();
    const std::string vLtf = N();
    const std::string vD1n = N();
    const std::string vTfn = N();
    const std::string vTtb = N();
    const std::string vTst = N();
    const std::string vGtb = N();
    const std::string vGtf = N();
    const std::string vPa = N();
    const std::string vPb = N();
    const std::string vApc = N();
    const std::string vFbq = N();

    auto packBytes = [](const std::string& s) -> std::uint64_t {
        std::uint64_t v = 0;
        for (unsigned char c : s) v = (v << 8) | (std::uint64_t)c;
        return v;
    };
    auto d1chain = [&](const std::string& s) -> std::string {
        std::string o;
        for (size_t i = 0; i < s.size(); i += 6) {
            std::string ch = s.substr(i, 6);
            if (i) o += "..";
            o += vD1n + "(" + std::to_string(packBytes(ch)) + "," +
                 std::to_string(ch.size()) + ")";
        }
        return o;
    };

    static const char* kwList[] = {
        "and", "break", "do", "else", "elseif", "end", "false", "for",
        "function", "if", "in", "local", "nil", "not", "or", "repeat",
        "return", "then", "true", "until", "while",
        "getfenv", "_G", "rawequal", "error", "tonumber", "select",
        "pairs", "type", "ipairs", "setmetatable", "unpack", "next",
        "tostring", "pcall", "xpcall", "getmetatable"
    };
    std::unordered_set<std::string> kwSet(kwList, kwList + sizeof(kwList) / sizeof(kwList[0]));
    std::unordered_map<std::string, std::string> idMap;
    for (const std::string& nm : tmplNames) idMap[nm] = N();
    auto idch2 = [](char x) {
        return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
               (x >= '0' && x <= '9') || x == '_';
    };
    bool noRen = std::getenv("EXF_NORENAME") != nullptr;
    auto renameIdents = [&](const std::string& s) {
        if (noRen) return s;
        std::string o;
        o.reserve(s.size() + 64);
        size_t i = 0;
        int brace = 0;
        bool renDbg = std::getenv("EXF_RENDBG") != nullptr;
        bool lastRen = false;
        while (i < s.size()) {
            char ch = s[i];
            if (ch == '@') {
                size_t se = s.find('@', i + 1);
                if (se == std::string::npos) {
                    o.push_back(ch);
                    ++i;
                    continue;
                }
                o.append(s, i, se - i + 1);
                i = se + 1;
                continue;
            }
            if (ch == '"' || ch == '\'') {
                char q = ch;
                o.push_back(ch);
                ++i;
                while (i < s.size()) {
                    if (s[i] == '\\') {
                        o.push_back(s[i]);
                        if (i + 1 < s.size()) o.push_back(s[i + 1]);
                        i += 2;
                        continue;
                    }
                    o.push_back(s[i]);
                    if (s[i] == q) {
                        ++i;
                        break;
                    }
                    ++i;
                }
                continue;
            }
            if (idch2(ch)) {
                size_t j = i;
                while (j < s.size() && idch2(s[j])) ++j;
                std::string tok = s.substr(i, j - i);
                bool skip = kwSet.count(tok) > 0;
                char pv = 0;
                for (int back = (int)o.size() - 1; back >= 0; --back) {
                    char oc = o[(size_t)back];
                    if (oc != ' ' && oc != '\t' && oc != '\n' && oc != '\r') {
                        pv = oc;
                        break;
                    }
                }
                if (!skip && pv == ':') skip = true;
                if (!skip && pv == '.' && (o.size() < 2 || o[o.size() - 2] != '.')) skip = true;
                if (!skip && brace > 0) {
                    size_t k2 = j;
                    while (k2 < s.size() && (s[k2] == ' ' || s[k2] == '\t' ||
                                             s[k2] == '\n' || s[k2] == '\r')) ++k2;
                    if ((pv == '{' || pv == ',') && k2 < s.size() &&
                        s[k2] == '=' && (k2 + 1 >= s.size() || s[k2 + 1] != '=')) {
                        skip = true;
                    }
                }
                bool wasRen = false;
                if (!skip && idMap.find(tok) != idMap.end()) {
                    o += idMap[tok];
                    wasRen = true;
                } else {
                    o += tok;
                }
                lastRen = wasRen;
                i = j;
                continue;
            }
            if (renDbg && ch == '[' && lastRen) {
                std::fprintf(stderr, "RENDBG bracket-after-rename at %zu: ok\n", i);
            }
            lastRen = false;
            if (ch == '{') ++brace;
            if (ch == '}') --brace;
            o.push_back(ch);
            ++i;
        }
        return o;
    };
    auto junkStmts = [&](int cnt) {
        std::string o;
        for (int qq = 0; qq < cnt; ++qq) {
            std::string j1 = N(), j2 = N();
            std::uint64_t c1 = 1000 + rng.range(999999);
            std::uint64_t c2 = 3 + rng.range(94);
            std::uint64_t c3 = 1000 + rng.range(999999);
            int jf = (int)rng.range(6);
            if (jf == 0)
                o += "do local " + j1 + "=" + std::to_string(c1) + " local " + j2 +
                     "=(" + j1 + "*" + std::to_string(c2) + "+" + std::to_string(c3) +
                     ")%@KPR@ " + j1 + "=" + j2 + "-" + j1 + " end ";
            else if (jf == 1)
                o += "do local " + j1 + "=" + std::to_string(c1) + " local " + j2 +
                     "=(" + j1 + "+" + std::to_string(c2) + ")*" + std::to_string(c3) +
                     "%@KPR@ " + j1 + "=" + j2 + "%" + std::to_string(c2) + " end ";
            else if (jf == 2)
                o += "do local " + j1 + "=" + std::to_string(c1) + " local " + j2 + "=" + j1 +
                     "*" + std::to_string(c2) + "%@KPR@ " + j1 + "=" + j2 + "+" +
                     std::to_string(c3) + " end ";
            else if (jf == 3)
                o += "do local " + j1 + "=" + std::to_string(c1) + " local " + j2 +
                     "=(" + j1 + "-" + std::to_string(c3) + ")%@KPR@ " + j2 + "=" + j2 +
                     "*" + std::to_string(c2) + "+" + j1 + " " + j1 + "=" + j2 + "%" +
                     std::to_string(c2) + " end ";
            else if (jf == 4)
                o += "do local " + j1 + "," + j2 + "=" + std::to_string(c1) + "," +
                     std::to_string(c3) + " " + j1 + "=((" + j1 + "*" + std::to_string(c2) +
                     ")%@KPR@+" + j2 + ")%@KPR@ " + j2 + "=" + j1 + "-" +
                     std::to_string(c2) + " end ";
            else
                o += "do local " + j1 + "=" + std::to_string(c1) + " for " + j2 + "=1,2 do " + j1 +
                     "=(" + j1 + "*" + std::to_string(c2) + "+" + std::to_string(c3) +
                     ")%@KPR@ end end ";
        }
        return o;
    };


    auto abTraps = [&]() {
        if (std::getenv("EXF_NOABTRAP")) return std::string();
        std::string o;
        int n = 2 + (int)rng.range(4);
        for (int qq = 0; qq < n; ++qq) {
            std::string j1 = N();
            int tf = (int)rng.range(6);
            if (tf == 0) {

                static const char* traps[] = {
                    "--[[ ", "--]]", "-- ]=]", "--[==[", " ]==] ", "--[[--",
                    "]]--[[", "--[[]]--"
                };
                int a = (int)rng.range(8), b2 = (int)rng.range(8);
                o += "do local " + j1 + "=\"" + traps[a] + traps[b2] + "\" end ";
            } else if (tf == 1) {
                o += "do local " + j1 + "=\"\\v\\a\\b\\f\\r\\t\\9\\11\\12\" end ";
            } else if (tf == 2) {
                int d = 18 + (int)rng.range(45);
                std::string p1, p2;
                for (int z = 0; z < d; ++z) { p1 += "("; p2 += ")"; }
                o += "do local " + j1 + "=" + p1 + std::to_string(1000 + rng.range(999999)) +
                     p2 + "+" + std::to_string(rng.range(89)) + " end ";
            } else if (tf == 3) {
                int d = 6 + (int)rng.range(16);
                std::string j2 = N();
                o += "do local " + j1 + "=" + std::to_string(3 + rng.range(97)) + " ";
                for (int z = 0; z < d; ++z) o += "do ";
                o += j2 + "=" + j1 + "+" + j1 + " ";
                for (int z = 0; z < d; ++z) o += "end ";
                o += "end ";
            } else if (tf == 4) {


                int c9 = 4 + (int)rng.range(8);
                for (int z = 0; z < c9; ++z)
                    o += "do local " + N() + "=" + std::to_string(rng.range(9999)) + "; end ";
            } else {


                o += "do local " + j1 + "=" + std::to_string(rng.range(997)) +
                     " local " + N() + "=\"\\\"--[[\\\" .. \\\"--]]\\\"\" end ";
            }
        }

        static const char* labels[] = {
            "integrity seed region", "seal bootstrap table", "checksum lane",
            "recovery map (do not strip)", "padding validator"
        };
        int nc = 1 + (int)rng.range(3);
        for (int qq = 0; qq < nc; ++qq) {
            std::uint32_t hx = (std::uint32_t)rng.range(0xFFFFFFu);
            char buf[80];
            std::snprintf(buf, sizeof(buf), "\n-- %s: %06X\n",
                          labels[(size_t)rng.range(5)], (unsigned)hx);
            o += buf;
        }
        return o;
    };

    const std::string fNp = std::to_string(packBytes(N()));
    const std::string fVa = std::to_string(packBytes(N()));
    const std::string fUv = std::to_string(packBytes(N()));
    const std::string fK = std::to_string(packBytes(N()));
    const std::string fK2 = std::to_string(packBytes(N()));
    const std::string fKm9 = std::to_string(packBytes(N()));
    const std::string fKs = std::to_string(packBytes(N()));
    const std::string fKct = std::to_string(packBytes(N()));
    const std::string fPr = std::to_string(packBytes(N()));
    const std::string fCo = std::to_string(packBytes(N()));
    const std::string fFl = std::to_string(packBytes(N()));
    const std::string fKid = std::to_string(packBytes(N()));
    const std::string fKe = std::to_string(packBytes(N()));
    const std::string fNr = std::to_string(packBytes(N()));
    const std::string fRb = std::to_string(packBytes(N()));
    const std::string fPol = std::to_string(packBytes(N()));
    const std::string fPsp = std::to_string(packBytes(N()));
    const std::string fDm = std::to_string(packBytes(N()));
    const std::string fLd = std::to_string(packBytes(N()));
    const std::string fJt = std::to_string(packBytes(N()));
    const std::string fM0 = std::to_string(packBytes(N()));
    const std::string fMp = std::to_string(packBytes(N()));
    const std::string fVe = std::to_string(packBytes(N()));
    const std::string fVc = std::to_string(packBytes(N()));
    const std::string fRw = std::to_string(packBytes(N()));
    const std::string fLn = std::to_string(packBytes(N()));
    const std::string fOf = std::to_string(packBytes(N()));
    const std::string fCc = std::to_string(packBytes(N()));
    const std::string fBk = std::to_string(packBytes(N()));
    const std::string fLs = std::to_string(packBytes(N()));
    const std::string fLcx = std::to_string(packBytes(N()));
    const std::string fCk3 = std::to_string(packBytes(N()));
    const std::string fDq = std::to_string(packBytes(N()));
    const std::string fTp = std::to_string(packBytes(N()));
    const std::string fTn = std::to_string(packBytes(N()));
    const std::string fPh = std::to_string(packBytes(N()));
    const std::string fEp = std::to_string(packBytes(N()));
    const std::string fafi = std::to_string(packBytes(N()));
    const std::string fafb = std::to_string(packBytes(N()));
    const std::string faii = std::to_string(packBytes(N()));
    const std::string fW2 = std::to_string(packBytes(N()));
    const std::string fW2I = std::to_string(packBytes(N()));
    const std::string fW3 = std::to_string(packBytes(N()));
    const std::string fW3I = std::to_string(packBytes(N()));
    const std::string fW4 = std::to_string(packBytes(N()));
    const std::string fW4F = std::to_string(packBytes(N()));
    const std::string vNma = N(), vApl = N(), vAst = N(), vFd2 = N(), vNmd = N(),
        vNms = N(), vTb = N(), vTbs = N(), vAggv = N(),
        vFrv = N(), vSuv = N(), vMx = N(), vStr = N(), vMth = N(), vTbl = N();


    const std::string vRc4 = N();
    const std::string vKw1 = N(), vKq1 = N(), vKw2 = N(), vKq2 = N(),
        vKw3 = N(), vKq3 = N();

    std::vector<std::string> poolNames = {"select", "unpack", "print", "unpack"};
    std::unordered_map<std::string, int> poolIdx;
    for (size_t pni = 0; pni < poolNames.size(); ++pni)
        poolIdx[poolNames[pni]] = (int)(pni + 1);
    auto nmRef = [&](const std::string& nm) -> std::string {
        auto it = poolIdx.find(nm);
        if (it == poolIdx.end()) {
            poolNames.push_back(nm);
            it = poolIdx.emplace(nm, (int)poolNames.size()).first;
        }
        return vNma + "[" + std::to_string(it->second) + "]";
    };
    static const char* poolFixed[] = {
        "function", "table", "string", "ldexp", "concat", "floor", "error",
        "next", "getmetatable", "xpcall", "math", "for step is zero", "__iter",
        "pairs", "ipairs", "type", "tostring", "tonumber", "rawget", "rawset",
        "rawequal", "setmetatable", "pcall", "assert", "char", "byte",
        "abs", "max", "0x10"};
    for (const char* pf2 : poolFixed) nmRef(pf2);
    const std::string vTnnm = nmRef("number");
    const std::string vTbtb = nmRef("table");
    const std::string vDbgn = nmRef("debug");
    const std::string vOsn = nmRef("os");
    const std::string vClkn = nmRef("clock");
    const std::string vGhkn = nmRef("gethook");
    const std::string vGcin = nmRef("gcinfo");
    for (const std::string& nm2 : b.pinNames) nmRef(nm2);
    int sinkIdx[10];
    for (int si9 = 0; si9 < 10; ++si9) {
        std::string txt;
        int tl9 = 8 + (int)rng.range(9);
        for (int c9 = 0; c9 < tl9; ++c9) {
            char ch9 = (char)(33 + (int)rng.range(90));
            if (ch9 == '"' || ch9 == '\\') ch9 = '~';
            txt.push_back(ch9);
        }
        poolNames.push_back(txt);
        sinkIdx[si9] = (int)poolNames.size();
    }
    const std::uint32_t wpev = 100000u + (std::uint32_t)rng.range(900000u);
    const std::string vSt0 = N();
    const std::string fIb = std::to_string(packBytes(N()));
    const std::string vMw = N();
    const std::string vWmfn = N();
    const std::string vMwln9 = N();
    const std::string fKsd = std::to_string(packBytes(N()));
    const std::string vSln = N();
    const std::string vSrp = N();
    const std::string vSel = N();
    const std::string fCm = std::to_string(packBytes(N()));
    const std::string fCe = std::to_string(packBytes(N()));
    const std::string fMs = std::to_string(packBytes(N()));
    const std::string fVa2 = std::to_string(packBytes(N()));


    const std::string fClr = std::to_string(packBytes(N()));


    const std::string fDmk = std::to_string(packBytes(N()));

    std::vector<std::array<int, 5>> opSlots((size_t)VOP_COUNT);
    {
        std::vector<int> sp = {2, 3, 4, 5, 6};
        for (int x = 4; x > 0; --x) {
            int j = (int)rng.range((std::uint64_t)(x + 1));
            std::swap(sp[(size_t)x], sp[(size_t)j]);
        }
        for (int canon = 0; canon < VOP_COUNT; ++canon)
            for (int q = 0; q < 5; ++q)
                opSlots[(size_t)canon][(size_t)q] = sp[(size_t)q];
    }

    const bool timing2 = std::getenv("EXF_TIME") != nullptr;
    const bool rdbgOn = std::getenv("EXF_RUNDBG") != nullptr;
    auto tick2 = [&timing2]() -> double {
        if (!timing2) return 0;
        return std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now().time_since_epoch()).count();
    };
    double e0 = tick2();
    std::string alpha = b85Alphabet((std::uint32_t)b.buildSeed);


    const bool rc4on = std::getenv("EXF_NORC4") == nullptr;
    std::uint32_t fd2a = 0;
    if (rc4on) {
        {
            std::uint32_t rkA = (std::uint32_t)(((std::uint64_t)envFoldSig() +
                (std::uint64_t)g_wmFold * g_bc.r4m1 +
                (std::uint64_t)(b.blobSalt % 2097151u) * g_bc.r4m3 +
                (std::uint64_t)b.buildSeed) % 4294967296ull);
            std::uint32_t kwA[8];
            rc4KeyWords(rkA, g_bc.r4c1, g_bc.r4cS, g_bc.r4cb, g_bc.r4cbS, kwA);
            rc4ArmorInPlace(b.blob, kwA, g_bc.r4drop);
        }
        fd2a = strideFold(b.blob);
        {
            std::uint32_t rkK = (std::uint32_t)(((std::uint64_t)envFoldSig() +
                (std::uint64_t)g_wmFold * g_bc.r4m1 +
                (std::uint64_t)fd2a +
                ((std::uint64_t)b.blobSalt + (std::uint64_t)b.buildSeed) % 2147483647u) % 4294967296ull);
            std::uint32_t kwK[8];
            rc4KeyWords(rkK, g_bc.r4g1, g_bc.r4gS, g_bc.r4gb, g_bc.r4gbS, kwK);
            if (rdbgOn)
                std::fprintf(stderr, "DBG R4C rkK=%u fd2a=%u ef=%u drop=%u bs=%u bseed=%u kwK=%u,%u,%u\n",
                             rkK, fd2a, envFoldSig(), g_bc.r4drop, b.blobSalt, b.buildSeed,
                             kwK[0], kwK[1], kwK[7]);
            rc4ArmorInPlace(b.kblob, kwK, g_bc.r4drop);
            std::uint32_t kwG[8];
            rc4KeyWords(xor32(rkK, g_bc.r4gc), g_bc.r4g1, g_bc.r4gS, g_bc.r4gb, g_bc.r4gbS, kwG);
            rc4ArmorInPlace(b.ghostBlob, kwG, g_bc.r4drop);
        }
    }
    std::string b85text = b85Encode(b.blob, alpha);
    double e1 = tick2();

    auto sectionFold = [](const std::string& blobx, std::uint32_t saltBase) {
        std::uint32_t dg = 0;
        size_t pos = 0;
        int ridx = 0;
        const size_t nn = blobx.size();
        while (pos + 8 <= nn) {
            std::uint32_t l = ((std::uint32_t)(std::uint8_t)blobx[pos] << 24) |
                              ((std::uint32_t)(std::uint8_t)blobx[pos + 1] << 16) |
                              ((std::uint32_t)(std::uint8_t)blobx[pos + 2] << 8) |
                              (std::uint32_t)(std::uint8_t)blobx[pos + 3];
            if (l == 0 || pos + 8 + l > nn + 1) break;
            ++ridx;
            std::uint32_t ck = checksum32(blobx.substr(pos + 8, l),
                                         saltBase + (std::uint32_t)ridx * g_bc.mc);
            dg = (std::uint32_t)(((std::uint64_t)dg * g_bc.cmM + ck + (std::uint64_t)ridx) &
                                 0xFFFFFFFFull);
            pos += 8 + l;
        }
        return dg;
    };
    const std::string& foldSrc = b.foldView.empty() ? b.blob : b.foldView;
    const std::string& kFoldSrc = b.kFoldView.empty() ? b.kblob : b.kFoldView;
    const std::string& kFoldSrcG = b.kFoldViewG.empty() ? b.ghostBlob : b.kFoldViewG;
    const std::uint32_t aggVal = sectionFold(foldSrc, b.blobSalt);
    const std::uint32_t kAggReal = sectionFold(kFoldSrc, b.blobSalt);
    const std::uint32_t kAggGhost = sectionFold(kFoldSrcG, b.blobSalt);

    std::uint32_t probeSalt = 1 + (std::uint32_t)rng.range(2147483645u);
    std::uint32_t probeVal = 0;

    std::vector<int> spotPool;
    for (int i = 0; i < VOP_DECOY0; ++i) {
        if (i >= VOP_SEPTAN && i <= VOP_SEPTA7) continue;
        spotPool.push_back(b.opId[i]);
    }
    for (size_t x = spotPool.size() - 1; x > 0; --x) {
        size_t j = (size_t)rng.range(x + 1);
        std::swap(spotPool[x], spotPool[j]);
    }
    std::string spotLit = "{";
    for (int i = 0; i < 8; ++i) {
        if (i) spotLit += ",";
        spotLit += std::to_string(spotPool[(size_t)i]);
    }
    spotLit += "}";

    std::vector<int> canonicalOf(VOP_COUNT + 1, 0);
    for (int i = 0; i < VOP_COUNT; ++i) canonicalOf[b.opId[i]] = i;
    std::vector<int> opsOrder;
    opsOrder.reserve(b.usedOps.size());
    for (int uo : b.usedOps) opsOrder.push_back(b.opId[(size_t)uo]);
    for (size_t i = opsOrder.size() - 1; i > 0; --i) {
        size_t j = (size_t)rng.range(i + 1);
        std::swap(opsOrder[i], opsOrder[j]);
    }
    std::string opsLit = "{";
    std::uint64_t iv = 0;
    const int ivv = (int)rng.range(3);
    static const std::string lv1 = "t1";
    const std::string lvName = [&]() {
        auto it = idMap.find(lv1);
        return it != idMap.end() ? it->second : lv1;
    }();
    std::string ivUp;
    const std::string slotFold = "+" + vSm + "[" + vOp + "[" + lvName + "]][1]*" + lvName +
        "*3+" + vSm + "[" + vOp + "[" + lvName + "]][2]*" + lvName +
        "*5+" + vSm + "[" + vOp + "[" + lvName + "]][3]*" + lvName +
        "*7+" + vSm + "[" + vOp + "[" + lvName + "]][4]*" + lvName +
        "*11+" + vSm + "[" + vOp + "[" + lvName + "]][5]*" + lvName + "*13";
    if (ivv == 0) {
        ivUp = vIv + "=(" + vIv + "+" + vOp + "[" + lvName + "]*" + lvName + "+" +
               vFm + "[" + vOp + "[" + lvName + "]]*" + lvName + "*" + lvName +
               slotFold + ")%4294967296";
    } else if (ivv == 1) {
        ivUp = vIv + "=(" + vIv + "+" + vFm + "[" + vOp + "[" + lvName + "]]*" +
               lvName + "+" + vOp + "[" + lvName + "]*" + lvName + "*" + lvName +
               slotFold + ")%4294967296";
    } else {
        ivUp = vIv + "=(" + vIv + "+" + std::to_string(g_bc.ivM) + "*" + vOp +
               "[" + lvName + "]*" + lvName + "+" + vFm + "[" + vOp + "[" +
               lvName + "]]*" + lvName + "*" + lvName + slotFold + ")%4294967296";
    }
    static const int slotW[5] = {3, 5, 7, 11, 13};
    for (size_t i = 0; i < opsOrder.size(); ++i) {
        if (i) opsLit += ",";
        opsLit += std::to_string(opsOrder[i]);
        int lay = b.opLayout[canonicalOf[opsOrder[i]]];
        for (int q = 0; q < 5; ++q)
            iv = (iv + (std::uint64_t)opSlots[(size_t)canonicalOf[opsOrder[i]]][(size_t)q] *
                         (std::uint64_t)(i + 1) * (std::uint64_t)slotW[q]) % 4294967296ull;
        if (ivv == 0) {
            iv = (iv + (std::uint64_t)opsOrder[i] * (i + 1) +
                  (std::uint64_t)lay * (i + 1) * (i + 1)) %
                 4294967296ull;
        } else if (ivv == 1) {
            iv = (iv + (std::uint64_t)lay * (i + 1) +
                  (std::uint64_t)opsOrder[i] * (i + 1) * (i + 1)) %
                 4294967296ull;
        } else {
            iv = (iv + (std::uint64_t)g_bc.ivM * (std::uint64_t)opsOrder[i] * (i + 1) +
                  (std::uint64_t)lay * (i + 1) * (i + 1)) %
                 4294967296ull;
        }
    }
    opsLit += "}";

    static const char* E31F[] = {"2147483520+127", "2147483392+255", "2147483264+383"};
    static const char* E31BF[] = {"2147483584+62", "2147483520+126", "2147483392+254", "2147483645+1"};
    static const char* E31HF[] = {"1073741824*2", "2^31"};
    static const char* E32F[] = {"2^32", "4294967295+1"};
    static const char* E24F[] = {"4096*4096", "8192*2048", "2^24"};
    static const char* E23F[] = {"2^23", "4194304*2", "8388607+1"};
    static const char* E16F[] = {"2^16", "256*256", "65535+1"};
    const std::string e31 = E31F[(size_t)rng.range(3)];
    const std::string e31b = E31BF[(size_t)rng.range(4)];
    const std::string e31h = E31HF[(size_t)rng.range(2)];
    const std::string e32 = E32F[(size_t)rng.range(2)];
    const std::string e24 = E24F[(size_t)rng.range(3)];
    const std::string e23 = E23F[(size_t)rng.range(3)];
    const std::string e16 = E16F[(size_t)rng.range(3)];

    std::string decLit = "{";
    for (size_t i = 0; i < b.decoyIds.size(); ++i) {
        if (i) decLit += ",";
        decLit += std::to_string(b.decoyIds[i]);
    }
    decLit += "}";

    std::uint32_t junk = 100000000 + (std::uint32_t)rng.range(800000000u);

    auto trapResidues = [&](int shape, std::uint32_t A1, std::uint32_t A2,
                            std::uint32_t A3) {
        std::vector<std::uint32_t> rs;
        rs.reserve(65536);
        std::uint32_t A2p = A2 % g_bc.pr;
        std::uint32_t A3p = A3 % g_bc.pr;
        std::uint32_t N2 = A3 % 97u + 3u;
        std::uint32_t A1p1 = A1 + 1u;
        std::uint32_t A3m = A3 % 1000003u;

        for (std::uint32_t v = 0; v < 256; ++v) {
            std::uint32_t r2v;
            if (shape == 0) r2v = (v * A1 + A2) % g_bc.pr;
            else if (shape == 1) r2v = ((v * A1 + g_bc.pr - A2p) % g_bc.pr);
            else if (shape == 2) r2v = ((v + A1) % g_bc.pr) * A2p % g_bc.pr;
            else if (shape == 3) r2v = (((v * A1 + A2) % g_bc.pr) + A3p) % g_bc.pr;
            else if (shape == 4) r2v = ((v * A1 + (v % N2) * A2 + A3p) % g_bc.pr);
            else if (shape == 5) {
                std::uint32_t t5 = (v * A1 + A2) % g_bc.pr % 65536u;
                r2v = (t5 * t5 + A2p) % g_bc.pr;
            } else if (shape == 6) r2v = ((v + A1) % g_bc.pr + (v * A2p) % g_bc.pr + A3p) % g_bc.pr;
            else if (shape == 7) r2v = (v * A1p1 + A2) % g_bc.pr;
            else if (shape == 8) {
                std::uint32_t t8 = (v * A1 + A2) % g_bc.pr;
                r2v = (t8 % 1000003u * A3m + v) % g_bc.pr;
            } else if (shape == 9) r2v = ((v * v + v * A1 + A2) % g_bc.pr);
            else if (shape == 10) {
                std::uint32_t t10 = (v + A1) % g_bc.pr;
                r2v = (t10 % 65536u * (A2 % 4099u) + A3p) % g_bc.pr;
            } else {
                std::uint32_t A2m2 = A2 % 4999u;
                std::uint32_t A1m1 = A1 % 6553u + 1u;
                r2v = (v * A2m2 + (v % N2) * A1m1 + A3p) % g_bc.pr;
            }
            rs.push_back(r2v % g_bc.pr);
        }
        return rs;
    };
    auto trapGuard = [&](const std::string& varExpr) {
        for (int tries = 0; tries < 64; ++tries) {
            int shape = (int)rng.range(12);
            std::uint32_t A1 = 1 + (std::uint32_t)rng.range(999999);
            std::uint32_t A2 = (std::uint32_t)rng.range(g_bc.pr);
            std::uint32_t A3 = (std::uint32_t)rng.range(g_bc.pr);
            std::vector<std::uint32_t> rs = trapResidues(shape, A1, A2, A3);
            std::uint32_t cand = (std::uint32_t)rng.range(g_bc.pr);
            bool hit = false;
            for (std::uint32_t r : rs) if (r == cand) { hit = true; break; }
            if (hit) continue;
            std::string g;
            if (shape == 0)
                g = "if (" + varExpr + "*" + std::to_string(A1) + "+" + std::to_string(A2) +
                    ")%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else if (shape == 1)
                g = "if (" + varExpr + "*" + std::to_string(A1) + "-" + std::to_string(A2 % g_bc.pr) +
                    "+4*@KPR@)%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else if (shape == 2)
                g = "if ((" + varExpr + "+" + std::to_string(A1) + ")%@KPR@*" + std::to_string(A2 % g_bc.pr) +
                    ")%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else if (shape == 3)
                g = "if ((" + varExpr + "*" + std::to_string(A1) + "+" + std::to_string(A2) +
                    ")%@KPR@+" + std::to_string(A3 % g_bc.pr) + ")%@KPR@==" + std::to_string(cand) +
                    " then return -1 end ";
            else if (shape == 4)
                g = "if (" + varExpr + "*" + std::to_string(A1) + "+(" + varExpr + "%" +
                    std::to_string(A3 % 97u + 3u) + ")*" + std::to_string(A2) + "+" +
                    std::to_string(A3 % g_bc.pr) + ")%@KPR@==" + std::to_string(cand) +
                    " then return -1 end ";
            else if (shape == 5)
                g = "if ((" + varExpr + "*" + std::to_string(A1) + "+" + std::to_string(A2) +
                    ")%@KPR@%65536*((" + varExpr + "*" + std::to_string(A1) + "+" + std::to_string(A2) +
                    ")%@KPR@%65536)+" + std::to_string(A2 % g_bc.pr) + ")%@KPR@==" +
                    std::to_string(cand) + " then return -1 end ";
            else if (shape == 6)
                g = "if ((" + varExpr + "+" + std::to_string(A1) + ")%@KPR@+(" + varExpr + "*" +
                    std::to_string(A2 % g_bc.pr) + ")%@KPR@+" + std::to_string(A3 % g_bc.pr) +
                    ")%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else if (shape == 7)
                g = "if (" + varExpr + "*" + std::to_string(A1 + 1) + "+" + std::to_string(A2) +
                    ")%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else if (shape == 8)
                g = "local tG9=(" + varExpr + "*" + std::to_string(A1) + "+" + std::to_string(A2) +
                    ")%@KPR@ if (tG9%1000003*" + std::to_string(A3 % 1000003u) + "+" + varExpr +
                    ")%@KPR@==" + std::to_string(cand) + " then " + vWp + "() end ";
            else
                g = "if (" + varExpr + "*" + varExpr + "+" + varExpr + "*" + std::to_string(A1) +
                    "+" + std::to_string(A2) + ")%@KPR@==" + std::to_string(cand) +
                    " then return -1 end ";
            if (shape == 10)
                g = "if ((((" + varExpr + "+" + std::to_string(A1) + ")%@KPR@)%65536*" +
                    std::to_string(A2 % 4099u) + "+" + std::to_string(A3 % g_bc.pr) + ")%@KPR@==" +
                    std::to_string(cand) + ") then return -1 end ";
            else if (shape == 11)
                g = "if ((" + varExpr + "*" + std::to_string(A2 % 4999u) + "+(" + varExpr + "%" +
                    std::to_string(A3 % 97u + 3u) + ")*" + std::to_string(A1 % 6553u + 1u) + "+" +
                    std::to_string(A3 % g_bc.pr) + ")%@KPR@==" + std::to_string(cand) +
                    ") then return -1 end ";
            return g;
        }
        return std::string("");
    };

    std::string tblB85, nmB85, kdefLit, efcLit, efdLit;
    std::string jsLit = "{[" + std::to_string(b.opId[VOP_JMP]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_JIFF]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_JIFT]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_FORPREP]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_FORLOOP]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_FORPREP1]) + "]=1," +
                        "[" + std::to_string(b.opId[VOP_FORLOOP1]) + "]=1}";

    {
        std::string tr;
        auto pu2 = [&tr](std::uint32_t v) {
            tr.push_back((char)((v >> 8) & 0xFFu));
            tr.push_back((char)(v & 0xFFu));
        };
        pu2((std::uint32_t)b.usedOps.size());
        for (int canon : b.usedOps) {
            pu2((std::uint32_t)b.opId[canon]);
            tr.push_back((char)(std::uint8_t)b.opLayout[canon]);
            for (int q = 0; q < 5; ++q)
                tr.push_back((char)(std::uint8_t)opSlots[(size_t)canon][(size_t)q]);
            if (b.opLayout[(size_t)canon] >= (int)VL_NONAN) {
                const int ni3 = canon - VOP_NONAN;
                const int d9 =
                    ni3 >= 0 && ni3 < (int)b.nonaK.size() ? b.nonaK[(size_t)ni3] : 0;
                pu2((std::uint32_t)d9);
            } else if (b.opLayout[(size_t)canon] >= (int)VL_OCTAN) {
                const int oi2 = canon - VOP_OCTAN;
                const int d8 =
                    oi2 >= 0 && oi2 < (int)b.octaK.size() ? b.octaK[(size_t)oi2] : 0;
                pu2((std::uint32_t)d8);
            } else if (b.opLayout[(size_t)canon] >= (int)VL_SEPTAN) {
                const int si2 = canon - VOP_SEPTAN;
                const int d7 =
                    si2 >= 0 && si2 < (int)b.septaK.size() ? b.septaK[(size_t)si2] : 0;
                pu2((std::uint32_t)d7);
            } else if (b.opLayout[(size_t)canon] >= (int)VL_HEXAN) {
                const int hi2 = canon - VOP_HEXAN;
                const int d6 =
                    hi2 >= 0 && hi2 < (int)b.hexaK.size() ? b.hexaK[(size_t)hi2] : 0;
                pu2((std::uint32_t)d6);
            }
        }
        static const int jsOps[] = {VOP_JMP, VOP_JIFF, VOP_JIFT, VOP_FORPREP,
                                    VOP_FORLOOP, VOP_FORPREP1, VOP_FORLOOP1};
        pu2(7);
        for (int jo : jsOps) pu2((std::uint32_t)b.opId[jo]);
        pu2((std::uint32_t)b.decoyIds.size());
        for (int dd : b.decoyIds) pu2((std::uint32_t)dd);
        pu2((std::uint32_t)spotPool.size());
        for (int sp2 : spotPool) pu2((std::uint32_t)sp2);
        pu2((std::uint32_t)opsOrder.size());
        for (int oo : opsOrder) pu2((std::uint32_t)oo);
        std::uint32_t tblKey = mixIdx(((std::uint64_t)b.blobSalt + (std::uint64_t)b.buildSeed) % kMod31,
                                      60ull);
        tr = encryptStr(tr, tblKey);
        if (rc4on) {
            std::uint32_t rkT = (std::uint32_t)(((std::uint64_t)fd2a +
                (std::uint64_t)b.blobSalt +
                (std::uint64_t)(b.buildSeed % 1048575u) * g_bc.r4m3) % 4294967296ull);
            std::uint32_t kwT[8];
            rc4KeyWords(rkT, g_bc.r4t1, g_bc.r4tS, g_bc.r4tb, g_bc.r4tbS, kwT);
            rc4ArmorInPlace(tr, kwT, g_bc.r4drop);
        }
        tblB85 = b85Encode(tr, alpha);
    }
    {
        std::string nr2;
        for (const std::string& nm2 : poolNames) {
            nr2.push_back((char)(std::uint8_t)nm2.size());
            nr2 += nm2;
        }
        std::uint32_t nmKey = mixIdx(((std::uint64_t)b.blobSalt + (std::uint64_t)b.buildSeed) % kMod31,
                                     62ull);
        nr2 = encryptStr(nr2, nmKey);
        if (rc4on) {
            std::uint32_t rkB = (std::uint32_t)(((std::uint64_t)fd2a +
                (std::uint64_t)g_wmFold * g_bc.r4m1 +
                (std::uint64_t)(b.blobSalt % 2097151u) * g_bc.r4m2 +
                (std::uint64_t)b.buildSeed) % 4294967296ull);
            std::uint32_t kwB2[8];
            rc4KeyWords(rkB, g_bc.r4n1, g_bc.r4nS, g_bc.r4nb, g_bc.r4nbS, kwB2);
            rc4ArmorInPlace(nr2, kwB2, g_bc.r4drop);
        }
        nmB85 = b85Encode(nr2, alpha);
    }
    double m3 = tick2();
    {
        std::uint32_t foldVal = strideFold(b.blob);
        std::uint32_t k2r = mixIdx(junk, foldVal);
        std::uint32_t probeSaltEff =
            (std::uint32_t)(((std::uint64_t)k2r + probeSalt) % 2147483646ull + 1ull);
        probeVal = checksum32(alpha, probeSaltEff);
    }
    {
        int kshape = (int)rng.range(3);
        auto saltStr = [&](std::uint32_t target) {
            if (kshape == 0) {
                std::uint32_t a1 = 2 + (std::uint32_t)rng.range(46340);
                std::uint64_t prod = (std::uint64_t)a1 * a1;
                std::int64_t c2 = (std::int64_t)target - (std::int64_t)prod;
                return std::to_string(a1) + "*" + std::to_string(a1) +
                       (c2 < 0 ? "-" : "+") +
                       std::to_string(c2 < 0 ? -c2 : c2);
            } else if (kshape == 1) {
                std::uint32_t b1 = 1 + (std::uint32_t)rng.range(2147483645u);
                std::uint32_t a1 = xor32(target, b1);
                return vKx + "(" + std::to_string(a1) + "," + std::to_string(b1) + ")";
            }
            std::uint32_t b1 = 3 + (std::uint32_t)rng.range(99991);
            std::int64_t c1 = 1 + (std::int64_t)rng.range(99991);
            std::int64_t a1 = (std::int64_t)target - (std::int64_t)b1 * (std::int64_t)c1;
            return "(" + std::to_string(a1) + "+" + std::to_string(b1) + "*" +
                   std::to_string(c1) + ")";
        };

        std::uint32_t& k4v = gK4v;
        std::uint32_t& k5v = gK5v;
        k4v = 2u + 2u * (std::uint32_t)rng.range((1u << 28));
        k5v = 1u + (std::uint32_t)rng.range((1u << 28));
        std::uint32_t efc = 1u + (std::uint32_t)rng.range((1u << 20) - 1u);
        const std::uint32_t M31 = 2147483647u;
        std::uint64_t tot = (((std::uint64_t)k4v % M31) * ((std::uint64_t)efc % M31) +
                             (std::uint64_t)(k5v % M31)) % M31;
        std::uint32_t efd = (std::uint32_t)(((std::uint64_t)envFoldOf() + M31 - tot) % M31);
        {
            const bool legacyMode = std::getenv("EXF_NOGENESIS") != nullptr;
            auto genHoleRef = [&](std::uint32_t v) -> std::string {
                std::string dec = std::to_string(v);
                if (legacyMode || dec.size() < 4 || v >= 2147483647u) return saltStr(v);
                genHoles.push_back({v, dec, (int)genHoles.size() + 1});
                return genHoleFn + "(" + std::to_string(genHoles.size()) + ")";
            };
            kdefLit = "{" + genHoleRef(b.blobSalt) + "," + std::to_string(junk) + "," +
                      genHoleRef(b.buildSeed) + "," + genHoleRef(k4v) + "," +
                      genHoleRef(k5v) + "}";
        }
        efcLit = std::to_string(efc);
        efdLit = std::to_string(efd);
    }

    const std::string kSt = N(), kKvmr = N(), kKx = N(), kKsec = N(),
        kKsk = N(), kKin = N(), kPc = N(), kHh = N(), kJt = N(),
        kPr = N(), kZ = N(), kS2 = N(), kR2 = N(), kD1 = N(), kD2 = N();


    const std::string kKw1 = N(), kKw2 = N();
    std::string kB85text = b85Encode(b.kblob, alpha);
    std::string kB85ghost = b85Encode(b.ghostBlob, alpha);

    std::string kjLit = "{[" + std::to_string(b.kOpIds[10]) + "]=1,[" +
                        std::to_string(b.kOpIds[11]) + "]=1,[" +
                        std::to_string(b.kOpIds[12]) + "]=1,[" +
                        std::to_string(b.kOpIds[13]) + "]=1,[" +
                        std::to_string(b.kOpIds[25]) + "]=1}";

    const bool kswap = (b.kSlot == 1);
    const std::string Xa = kswap ? "ins[4]" : "ins[2]";
    const std::string Xc = kswap ? "ins[2]" : "ins[4]";
    const std::string kRAr = "st.r[st.mr[" + Xa + "]]";
    const std::string kRAz = "(" + kRAr + "-st.z1[st.mr[" + Xa + "]]-st.z2[st.mr[" + Xa + "]])";
    const std::string kRAw = kRAr + "=(";
    const std::string kRAw2 = ")+st.z1[st.mr[" + Xa + "]]+st.z2[st.mr[" + Xa + "]]";
    const std::string kRBz = "(st.r[st.mr[ins[3]]]-st.z1[st.mr[ins[3]]]-st.z2[st.mr[ins[3]]])";
    const std::string kRCz = "(st.r[st.mr[" + Xc + "]]-st.z1[st.mr[" + Xc + "]]-st.z2[st.mr[" + Xc + "]])";

    struct KHDef { int opid; std::string code; };
    std::vector<KHDef> kdefs;

    auto kh = [&](int canon, const std::string& body, bool halt) {
        std::string c = "function(st,ins,pc) ";
        c += body;
        c += halt ? " return -1 end" : " return pc end";
        kdefs.push_back({b.kOpIds[(size_t)canon], c});
    };
    kh(0, kRAw + "ins[3]" + kRAw2, false);
    kh(1, kRAw + "st.kt[ins[3]]" + kRAw2, false);
    kh(2, kRAw + vK + "[ins[3]]" + kRAw2, false);
    kh(3, kRAw + kRBz + kRAw2, false);
    kh(4, kRAw + kRAz + "+" + kRBz + kRAw2, false);
    kh(5, kRAw + kRAz + "-" + kRBz + kRAw2, false);
    kh(6, kRAw + kRAz + "*" + kRBz + kRAw2, false);
    kh(7, kRAw + kRAz + "%st.kt[ins[3]]" + kRAw2, false);
    kh(8, kRAw + kRAz + "+st.kt[ins[3]]" + kRAw2, false);
    kh(9, kRAw + kRAz + "*st.kt[ins[3]]" + kRAw2, false);
    kh(10, "pc=pc+ins[3]", false);
    kh(11, "if " + kRAz + "<" + kRCz + " then pc=pc+ins[3] end", false);
    kh(12, "if " + kRAz + ">=" + kRCz + " then pc=pc+ins[3] end", false);
    kh(13, "if " + kRAz + "==" + kRCz + " then pc=pc+ins[3] end", false);
    kh(14, "st.st[ins[3]]=" + kRAz, false);
    kh(15, "local pg=st.mr[" + Xa + "] st.r[pg]=st.st[ins[3]]+st.z1[pg]+st.z2[pg]", false);
    kh(16, "local b3=ins[3] local s3=b3%256 local n5=(b3-s3)/256 local q0=0 while q0<n5 do local pg=st.mr[" + Xa + "+q0] st.st[s3+q0]=st.r[pg]-st.z1[pg]-st.z2[pg] q0=q0+1 end", true);
    kh(17, "", true);
    kh(18, kRAw + kRBz + kRAw2, false);
    kh(19, "if " + kRAr + "==nil then " + kRAw + "st.kt[ins[3]]" + kRAw2 + " end", false);
    kh(20, kRAw + vKx + "(" + kRAz + "," + kRBz + ")" + kRAw2, false);
    kh(21, kRAw + vOrr + "(" + kRAz + "," + kRBz + ")" + kRAw2, false);
    kh(22, kRAw + vAnd + "(" + kRAz + "," + kRBz + ")" + kRAw2, false);
    kh(23, kRAw + "(" + kRAz + "*2^(" + kRBz + "%12))%2147483647" + kRAw2, false);
    kh(24, kRAw + vFlr + "((" + kRAz + ")/2^(" + kRBz + "%12))" + kRAw2, false);
    kh(25, "if " + kRAz + "~=" + kRCz + " then pc=pc+ins[3] end", false);
    kh(26, kRAw + "(2147483646-(" + kRAz + "))" + kRAw2, false);
    kh(27, "local ta7=" + kRBz + " local tb7=" + kRAz + " " + kRAw + "ta7" + kRAw2 +
           " st.r[st.mr[ins[3]]]=tb7+st.z1[st.mr[ins[3]]]+st.z2[st.mr[ins[3]]]", false);
    kh(28, kRAw + "((" + kRAz + ")+st.kt[ins[3]]+st.kt[" + Xc + "])%2147483647" + kRAw2, false);
    kh(29, "st.st[ins[3]]=" + kRAz + " st.st[" + Xc + "]=" + kRAz, false);

    for (size_t x = kdefs.size() - 1; x > 0; --x) {
        size_t j = (size_t)rng.range(x + 1);
        std::swap(kdefs[x], kdefs[j]);
    }
    int kgc = 2 + (int)rng.range(2);
    std::vector<std::vector<KHDef>> kgroups((size_t)kgc);
    for (const KHDef& h : kdefs) kgroups[(size_t)rng.range(kgc)].push_back(h);
    std::vector<int> kgOrd((size_t)kgc);
    for (int g = 0; g < kgc; ++g) kgOrd[(size_t)g] = g;
    for (int g = kgc - 1; g > 0; --g) {
        int j = (int)rng.range((std::uint64_t)(g + 1));
        std::swap(kgOrd[(size_t)g], kgOrd[(size_t)j]);
    }
    std::vector<std::string> kgNames;
    for (int g = 0; g < kgc; ++g) kgNames.push_back(N());
    const std::string kq1 = N(), kq2 = N();

    std::string rdrs;
    {
        std::string rc = idMap["cur"];
        std::string dn = idMap["d"];
        std::string r1n = N(), r2n = N(), r4n = N(), kun = N();
        std::string w1 = N(), w2 = N(), w3 = N(), w4 = N();
        std::string mn = N(), kxn = N();
        std::vector<std::string> rd = {
            "local function " + r1n + "() if " + rc + ">#" + dn + " then " + vWp + "() end local " + w1 + "=" + vByt + "(" + dn + "," + rc + ") " + rc + "=" + rc + "+1 return " + w1 + " end",
            "local function " + r2n + "() if " + rc + "+1>#" + dn + " then " + vWp + "() end local " + w2 + "=" + vByt + "(" + dn + "," + rc + ")*256+" + vByt + "(" + dn + "," + rc + "+1) " + rc + "=" + rc + "+2 return " + w2 + " end",
            "local function " + r4n + "() if " + rc + "+3>#" + dn + " then " + vWp + "() end local " + w3 + "=" + vByt + "(" + dn + "," + rc + ")*16777216+" + vByt + "(" + dn + "," + rc + "+1)*65536+" + vByt + "(" + dn + "," + rc + "+2)*256+" + vByt + "(" + dn + "," + rc + "+3) " + rc + "=" + rc + "+4 return " + w3 + " end",
            "local function " + kun + "(" + mn + "," + kxn + ") return " + vBx + "(" + mn + "%256," + kxn + "%256)+256*" + vBx + "(" + vFlr + "(" + mn + "/256)," + vFlr + "(" + kxn + "/256)) end",
        };
        for (size_t x = rd.size() - 1; x > 0; --x) {
            size_t j = (size_t)rng.range(x + 1);
            std::swap(rd[x], rd[j]);
        }
        for (const std::string& rline : rd) rdrs += rline + "\n";
        idMap["r1"] = r1n;
        idMap["r2"] = r2n;
        idMap["r4"] = r4n;
        idMap["ku"] = kun;
    }

    std::string kvm = "local function " + kKx + "(s,k) local sa=k local sb=" + vMx + "(k," + std::to_string(g_bc.smx) + ") local t={} for i=1,#s do local st if i%2==1 then sa=" +
           vLm + "(sa) st=sa else sb=" + vLm + "(sb) st=sb end t[i]=" + vChr +
           "(" + vBx + "(" + vByt + "(s,i),st%256)) end return " + vCat + "(t) end\n";
    kvm += "local " + kHh + "={}\n";
    for (int g : kgOrd) {
        std::string blk = "local " + kgNames[(size_t)g] + "={";
        bool first = true;
        for (const KHDef& h : kgroups[(size_t)g]) {
            if (!first) blk += ",";
            first = false;
            blk += "[" + std::to_string(h.opid) + "]=" + h.code;
        }
        blk += "}\n";
        kvm += blk;
    }
    for (int g : kgOrd)
        kvm += "for " + kq1 + "," + kq2 + " in pairs(" + kgNames[(size_t)g] +
               ") do " + kHh + "[" + kq1 + "]=" + kq2 + " end " + kgNames[(size_t)g] + "=nil \n";
    kvm += "local " + kJt + "=" + kjLit + "\n";
    kvm += "local function " + kZ + "(z,sidx,lay,wd,ag2)\n";
    kvm += " local " + kSt + "={}\n";
    kvm += " if not z then return nil end\n";
    kvm += " local " + kKsec + "=" + vBt + "(z,2)\n";
    kvm += " if not " + kKsec + " or not " + kKsec + "[sidx] then return nil end\n";
    kvm += " local dgz=0\n";
    kvm += " for " + kq1 + "=1,#" + kKsec + " do dgz=(dgz*" + std::to_string(g_bc.cmM) + "+" + vCk + "(" + kKsec + "[" +
           kq1 + "][3],(" + vK + "[1]+" + kq1 + "*" + std::to_string(g_bc.mc) + ")%4294967296)+" + kq1 + ")%4294967296 end\n";
    kvm += " if dgz~=ag2 then return nil end\n";
    kvm += " local " + kKsk + "=" + vMx + "(((" + vK + "[1]+" + vK + "[3])%2147483647+" + vEf + ")%2147483647,sidx*2+9)\n";
    kvm += " local " + kKin + "=" + kKx + "(" + kKsec + "[sidx][3]," + kKsk + ")\n";
    kvm += " if not " + kKin + " then return nil end\n";
    kvm += " local " + kPc + "={}\n";
    kvm += " local function " + kPr + "(pi)\n";
    kvm += "  local P=" + kPc + "[pi] if P then return P end\n";
    kvm += "  local d=" + kKin + "\n";
    kvm += "  local cur=1\n";
    kvm += "  if #d<4 then return nil end\n";
    kvm += "  local np=" + vByt + "(d,1)*256+" + vByt + "(d,2)\n";
    kvm += "  if pi<1 or pi>np then return nil end\n";
    kvm += "  local wd=" + vByt + "(d,3)\n";
    kvm += "  if wd<1 then return nil end\n";
    kvm += "  local off=4\n";
    kvm += "  local P2\n";
    kvm += "  for z2=1,np do\n";
    kvm += "   if off+9>#d then return nil end\n";
    kvm += "   local ni=" + vByt + "(d,off)*256+" + vByt + "(d,off+1) off=off+2\n";
    kvm += "   local nc=" + vByt + "(d,off)*256+" + vByt + "(d,off+1) off=off+2\n";
    kvm += "   local nr=" + vByt + "(d,off) off=off+1\n";
    kvm += "   local pk=" + vByt + "(d,off)*16777216+" + vByt + "(d,off+1)*65536+" +
           vByt + "(d,off+2)*256+" + vByt + "(d,off+3) off=off+4\n";
    kvm += "   local kt={}\n";
    kvm += "   for q=1,nc do if off+3>#d then return nil end kt[q]=" + vByt + "(d,off)*16777216+" + vByt +
           "(d,off+1)*65536+" + vByt + "(d,off+2)*256+" + vByt +
           "(d,off+3) off=off+4 end\n";
    kvm += "   if z2==pi then\n";
    kvm += "    local mr={} for q=1,nr do mr[q]=q end\n";
    kvm += "    local ws=pk\n";
    kvm += "    for q=nr,2,-1 do ws=" + vLm + "(ws) local wj=1+ws%q mr[q],mr[wj]=mr[wj],mr[q] end\n";
    kvm += "    local z1={} local z2={}\n";
    kvm += "    for q=1,nr do local zf=(pk+q*@KME@)%2147483646 local za=" + vMx + "(pk,q*17+3)%2147483646 z1[q]=za z2[q]=(zf-za+2147483646)%2147483646 end\n";
    kvm += "    P2={ni=ni,kt=kt,pk=pk,base=off,mr=mr,z1=z1,z2=z2,wd=wd}\n";
    kvm += "   end\n";
    kvm += "   off=off+ni*wd\n";
    kvm += "  end\n";
    kvm += "  " + kPc + "[pi]=P2\n";
    kvm += "  return P2\n";
    kvm += " end\n";
    kvm += " local function " + kKvmr + "(pi)\n";
    kvm += "  local P=" + kPr + "(pi) if not P then " + vWp + "() end\n";
    kvm += "  local d=" + kKin + "\n";
    kvm += "  local R={} local mr=P.mr local kt=P.kt local pk=P.pk\n";
    kvm += "  local ni=P.ni local base=P.base\n";
    kvm += "  local st={r=R,mr=mr,kt=kt,st=" + kSt + ",z1=P.z1,z2=P.z2}\n";
    kvm += "  local wd=P.wd\n";
    kvm += "  local pc=1\n";
    kvm += "  while pc and pc>=1 do\n";
    kvm += "   if pc>ni then " + vWp + "() end\n";
    kvm += "   local o=base+(pc-1)*wd\n";
    kvm += "   if o+wd-1>#d then " + vWp + "() end\n";
    kvm += "   local s0=" + vMx + "(pk,pc)\n";
    kvm += "   if s0<1 then s0=s0+2147483646 end\n";
    kvm += "   local s1=" + vLm + "(s0) local s2=" + vLm + "(s1)\n";
    kvm += "   local c1=" + vBx + "(" + vByt + "(d,o),s1%256)\n";
    kvm += "   local c2=" + vBx + "(" + vByt + "(d,o+1)," + vFlr + "(s1/256)%256)\n";
    kvm += "   local c3=" + vBx + "(" + vByt + "(d,o+2)," + vFlr + "(s1/65536)%256)\n";
    kvm += "   local c4=" + vBx + "(" + vByt + "(d,o+3)," + vFlr + "(s1/16777216)%256)\n";
    kvm += "   local c5=" + vBx + "(" + vByt + "(d,o+4),s2%256)\n";
    kvm += "   local c6,c7\n";
    kvm += "   if wd>5 then c6=" + vBx + "(" + vByt + "(d,o+5)," + vFlr + "(s2/256)%256) end\n";
    kvm += "   if wd>6 then c7=" + vBx + "(" + vByt + "(d,o+6)," + vLm + "(s2)%256) end\n";
    kvm += "   local op,a8,b16,c8\n";
    kvm += "   if lay==0 then op=c1 a8=c2 b16=c3*256+c4 c8=c5";
    kvm += " elseif lay==1 then";
    kvm += "    if wd==5 then op=c4 a8=c2 b16=c3*256+c5 c8=c1";
    kvm += "    else op=c5 a8=c3 b16=c4*256+c6 c8=c1 end";
    kvm += " else";
    kvm += "    if wd==5 then op=c3 a8=c5 b16=c1*256+c4 c8=c2";
    kvm += "    elseif wd==6 then op=c4 a8=c6 b16=c1*256+c5 c8=c2";
    kvm += "    else op=c5 a8=c7 b16=c2*256+c6 c8=c3 end";
    kvm += "   end\n";
    kvm += "   if not " + kHh + "[op] then " + vWp + "() end\n";
    kvm += "   if " + kJt + "[op]==1 then\n";
    kvm += "    local jm=" + vMx + "(pk,pc*4+4)%65536\n";
    kvm += "    b16=(b16-jm)%65536\n";
    kvm += "    if b16>=32768 then b16=b16-65536 end\n";
    kvm += "   end\n";
    kvm += "   pc=pc+1\n";
    kvm += "   pc=" + kHh + "[op](st,{[2]=a8,[3]=b16,[4]=c8},pc)\n";
    kvm += "  end\n";

    kvm += "  if pc~=-1 then " + vWp + "() end\n";
    kvm += " end\n";
    kvm += " return " + kSt + "," + kKvmr + "\n";
    kvm += "end\n";
    kvm += "local " + kD1 + "=" + vD8 + "(\"" + kB85text + "\") if not " + kD1 + " then " + vWp + "() end\n";
    kvm += "local " + kD2 + "=" + vD8 + "(\"" + kB85ghost + "\") if not " + kD2 + " then " + vWp + "() end\n";
    if (rc4on) {
        const std::string rkKexpr =
            "((" + vEf + "+" + vWmfn + "*" + std::to_string(g_bc.r4m1) + "+" + vFd2 +
            "+(" + vK + "[1]+" + vK + "[3])%2147483647)%4294967296)";
        kvm += "do local " + kKw1 + "={} for r4kq=1,8 do " + kKw1 + "[r4kq]=" +
               vMx + "(" + vKx + "(" + rkKexpr + "," + std::to_string(g_bc.r4g1) +
               "+r4kq*" + std::to_string(g_bc.r4gS) + ")," + std::to_string(g_bc.r4gb) +
               "+r4kq*" + std::to_string(g_bc.r4gbS) + ") end " +
               (rdbgOn ? std::string("local r4dbgk=(") + rkKexpr + ") " + vEnv +
                "[" + nmRef("print") + "](\"R4K rkK=\"..r4dbgk..\" k1=\".." + vK + "[1]..\" k3=\".." +
                vK + "[3]..\" fd2=\".." + vFd2 + "..\" ef=\".." + vEf +
                "..\" kw1=\".." + kKw1 + "[1]..\",\".." + kKw1 + "[2]..\",\".." + kKw1 + "[8]) "
                       : std::string()) +
               kD1 + "=" + vRc4 + "(" +
               kD1 + "," + kKw1 + "," + std::to_string(g_bc.r4drop) + ") end\n";
        kvm += "do local " + kKw2 + "={} for r4kq2=1,8 do " + kKw2 + "[r4kq2]=" +
               vMx + "(" + vKx + "(" + vKx + "(" + rkKexpr + "," +
               std::to_string(g_bc.r4gc) + ")," + std::to_string(g_bc.r4g1) +
               "+r4kq2*" + std::to_string(g_bc.r4gS) + ")," + std::to_string(g_bc.r4gb) +
               "+r4kq2*" + std::to_string(g_bc.r4gbS) + ") end " + kD2 + "=" + vRc4 + "(" +
               kD2 + "," + kKw2 + "," + std::to_string(g_bc.r4drop) + ") end\n";
    }
    kvm += "local " + kSt + "," + kKvmr + "=" + kZ + "(" + kD1 + "," +
           std::to_string(b.kSIdx) + "," + std::to_string(b.kLay) + "," + std::to_string(b.kW) + "," + std::to_string(kAggReal) + ")\n";
    kvm += "local " + kS2 + "," + kR2 + "=" + kZ + "(" + kD2 + "," +
           std::to_string(b.kSIdxG) + "," + std::to_string(b.kLayG) + "," + std::to_string(b.kWG) + "," + std::to_string(kAggGhost) + ")\n";
    kvm += "if not " + kSt + " or not " + kS2 + " then " + vWp + "() end\n";
    kvm += kKvmr + "(" + std::to_string(b.kPA) + ") " + kR2 + "(" + std::to_string(b.kPA) + ")\n";
    kvm += "if " + kSt + "[3]~=" + std::to_string(b.kG1) + " or not " + kSt +
           "[1] or " + kS2 + "[3]~=" + std::to_string(b.kG1) + " or " + kS2 +
           "[1]~=" + kSt + "[1] then " + vWp + "() end\n";
    kvm += "local vk=" + kSt + "[1]\n";
    kvm += vSbx + "," + vSix + "=" + vMk2 + "(vk)\n";
    kvm += "local mb=" + vDm + "(m0[3],vk)\n";
    kvm += "if not mb or #mb<20 then " + vWp + "() end\n";
    kvm += "local mc=" + vByt + "(mb,1)*16777216+" + vByt + "(mb,2)*65536+" +
           vByt + "(mb,3)*256+" + vByt + "(mb,4)\n";
    kvm += "if mc~=#" + vSs + " then " + vWp + "() end\n";
    kvm += "local mg=" + vByt + "(mb,17)*16777216+" + vByt + "(mb,18)*65536+" +
           vByt + "(mb,19)*256+" + vByt + "(mb,20)\n";
    kvm += "if " + vCk + "(" + vSub + "(" + vB + ",m0[1]+9)," + vK + "[1])~=mg then " + vWp + "() end\n";
    kvm += kSt + "[3]=nil " + kS2 + "[3]=nil\n";
    kvm += "local " + vAn + "=" + kSt + "[2]\n";
    kvm += kSt + "[4]=" + vCku + "[mc-1] or 0\n";
    kvm += kS2 + "[4]=" + kSt + "[4]\n";
    kvm += kKvmr + "(" + std::to_string(b.kPB) + ") " + kR2 + "(" + std::to_string(b.kPB) + ")\n";
    kvm += "if not " + kSt + "[5] or " + kS2 + "[5]~=" + kSt + "[5] then " + vWp + "() end\n";
    kvm += "local vkc=" + kSt + "[5]\n";
    kvm += kSt + "[1]=nil " + kS2 + "[1]=nil " + kSt + "[2]=nil " + kS2 + "[2]=nil " + kSt + "[4]=nil " + kS2 + "[4]=nil " + kSt + "[5]=nil " + kS2 + "[5]=nil\n";
    kvm += "local vb=" + vDm + "(" + vSs + "[mc][3],vkc)\n";
    kvm += "if not vb then " + vWp + "() end\n";
    kvm += "local nv=" + vByt + "(vb,1)*256+" + vByt + "(vb,2)\n";
    kvm += "if nv<1 or #vb<nv*11+8 then " + vWp + "() end\n";
    kvm += "local " + vVd + "={} local " + vV2 + "={} local " + vPd + " local " +
           vPv + " local " + vPe + " local " + vCk3 + "={} local " + vKep + "={}\n";
    kvm += "for i=1,nv do local p=(i-1)*4 " + vVd + "[i]=" + vByt + "(vb,p+3)*16777216+" +
           vByt + "(vb,p+4)*65536+" + vByt + "(vb,p+5)*256+" + vByt + "(vb,p+6) end\n";
    kvm += "local pp=2+nv*4\n";
    kvm += vPd + "=" + vByt + "(vb,pp+1)*16777216+" + vByt + "(vb,pp+2)*65536+" +
           vByt + "(vb,pp+3)*256+" + vByt + "(vb,pp+4)\n";
    kvm += vPv + "=" + vByt + "(vb,pp+5)*256+" + vByt + "(vb,pp+6)\n";
    kvm += "local px=pp+6\n";
    kvm += "for i=1,nv do " + vV2 + "[i]=" + vByt + "(vb,px+1)*256+" + vByt +
           "(vb,px+2) px=px+2 end\n";
    kvm += "for i=1,nv do " + vCk3 + "[i]=" + vByt + "(vb,px+1)*16777216+" + vByt +
           "(vb,px+2)*65536+" + vByt + "(vb,px+3)*256+" + vByt + "(vb,px+4) px=px+4 end\n";
    kvm += "for i=1,nv do " + vKep + "[i]=" + vByt + "(vb,px+1) px=px+1 end\n";
    kvm += kSt + "[7]=" + vPd + " " + kS2 + "[7]=" + vPd + "\n";
    kvm += kSt + "[8]=" + vAn + " " + kS2 + "[8]=" + vAn + "\n";
    kvm += "if " + vPv + ">2 then " + kSt + "[8]=" + vCku + "[" + vPv +
           "-1] " + kS2 + "[8]=" + kSt + "[8] end\n";
    kvm += kKvmr + "(" + std::to_string(b.kPC) + ") " + kR2 + "(" + std::to_string(b.kPC) + ")\n";
    kvm += "if not " + kSt + "[9] or " + kS2 + "[9]~=" + kSt + "[9] then " + vWp + "() end\n";
    kvm += vPe + "=" + kSt + "[9]\n";
    kvm += "local " + vAn2 + "=" + vMx + "(" + vBx + "(" + vPe + "," + vAn + ")+" +
           std::to_string(1000000u + ((std::uint64_t)b.buildSeed * 2654435761u +
           (std::uint64_t)b.blobSalt + (std::uint64_t)b.poolKey +
           (std::uint64_t)b.digest) % 900000000u) + ",9431)%2147483647\n";
    kvm += "if " + vAn2 + "<1 then " + vAn2 + "=" + vAn2 + "+2147483646 end\n";
    kvm += "local " + vAn3 + "=" + vMx + "(" + vBx + "(" + vPe + "," + vAn2 + ")+" +
           std::to_string(77000000u + ((std::uint64_t)b.buildSeed * 40503u +
           (std::uint64_t)b.blobSalt * 97u + (std::uint64_t)b.poolKey * 31u +
           (std::uint64_t)b.digest * 13u) % 900000000u) + ",9539)%2147483647\n";
    kvm += "if " + vAn3 + "<1 then " + vAn3 + "=" + vAn3 + "+2147483646 end\n";

    kvm += kSt + "[7]=nil " + kS2 + "[7]=nil " + kSt + "[8]=nil " + kS2 + "[8]=nil\n";
    kvm = renameIdents(kvm);

    {
        const std::string rnHead = "@RN@=function(P,uv,st,...)";
        size_t p0 = tmplT.find(rnHead);
        size_t pEnd = tmplT.find("@JK3@", p0);
        if (p0 != std::string::npos && pEnd != std::string::npos) {
            std::string body = tmplT.substr(p0, pEnd - p0);
            std::string bodyA = body;
            std::string bodyB = body;
            {
                const std::string rep = "@HOTDISP@";
                size_t hp = bodyB.find(rep);
                if (hp != std::string::npos)
                    bodyB.replace(hp, rep.size(), "@HOTDISP2@");
                bodyB.replace(0, rnHead.size(), "@RNB@=function(P,uv,st,...)");
            }
            bodyA.replace(0, rnHead.size(), "@RNA@=function(P,uv,st,...)");
            std::string sel = "@RN@=function(P,uv,st,...) local r3=(st.nc+@RNS@)%2 if r3==0 then return @RNA@(P,uv,st,...) end return @RNB@(P,uv,st,...) end\n";
            tmplT.replace(p0, pEnd - p0, bodyA + bodyB + sel);
        }
    }

    if (std::getenv("EXF_TMPLDBG")) {
        std::ofstream tf("/tmp/tmpl_in.txt"); tf << tmplT;
        std::ofstream tf2("/tmp/tmpl_ren.txt"); tf2 << renameIdents(tmplT);
    }
    {

        if (b.usesCo) {
            const std::string head = " local ok2,er2\n local function dspLoop()\n  while true do";
            const std::string tail = " end\n ok2,er2=@XP@(function() return dspLoop() end,function(e)\n  for kk in pairs(code) do code[kk]=nil end\n  fr.jc=false\n  fr.vo=false\n  fr.halt=nil\n  return e\n end)\n if not ok2 then @ERR@(er2,0) end";

            int nrm = 0;
            for (;;) {
                size_t hp2 = tmplT.find(head);
                if (hp2 == std::string::npos) break;
                tmplT.replace(hp2, head.size(), " while true do");
                ++nrm;
            }
            for (;;) {
                size_t tp2 = tmplT.find(tail);
                if (tp2 == std::string::npos) break;
                tmplT.replace(tp2, tail.size(), "");
                ++nrm;
            }
            if (std::getenv("EXF_TMPLDBG") && nrm == 0)
                std::fprintf(stderr, "EXF-18 guard MISS: no wrapper found\n");
        }
    }
    if (!rdbgOn) {
        std::string filtered;
        filtered.reserve(tmplT.size());
        size_t fp = 0;
        while (fp < tmplT.size()) {
            size_t le = tmplT.find('\n', fp);
            if (le == std::string::npos) le = tmplT.size();
            if (tmplT.substr(fp, le - fp).find("@RDBG@==1") != std::string::npos)
                { fp = le + 1; continue; }
            filtered.append(tmplT, fp, le - fp + 1);
            fp = le + 1;
        }
        tmplT = std::move(filtered);
    }
    std::string tmpl = renameIdents(tmplT);
    double e2 = tick2();

    struct HDef { int opid; std::string code; };
    std::vector<HDef> defs;
    auto isHot = [](int canon) {
        switch (canon) {
            case VOP_MOVE: case VOP_LOADK: case VOP_LOADINT: case VOP_GETGLOBAL:
            case VOP_GETT: case VOP_GETT_K: case VOP_SETT: case VOP_SETT_K:
            case VOP_ADD: case VOP_SUB: case VOP_MUL: case VOP_DIV:
            case VOP_CALL: case VOP_CALLM: case VOP_SCALL: case VOP_GETGF:
            case VOP_JMP: case VOP_IFEQ: case VOP_IFNE: case VOP_IFLT:
            case VOP_IFLE: case VOP_IFGT: case VOP_IFGE: case VOP_JIFF:
            case VOP_JIFT: case VOP_DISPATCH: case VOP_SELF: case VOP_FORPREP:
            case VOP_FORLOOP: case VOP_RET: case VOP_RETM: case VOP_TAILCALL:
            case VOP_MCALL: case VOP_GCALL: case VOP_MTAIL: case VOP_GTAIL:
            case VOP_KRET: case VOP_CRET: case VOP_SCT: case VOP_CRTM:
            case VOP_IFEK: case VOP_IFNK: case VOP_FLEQ: case VOP_FLNE:
            case VOP_FLLT: case VOP_FLLE: case VOP_FLGT: case VOP_FLGE:
            case VOP_TSETK: case VOP_TGET2: case VOP_KARITH: case VOP_MVSETK:
            case VOP_STATEJMP:
            case VOP_RSUBK: case VOP_RDIVK: case VOP_RPOWK:
            case VOP_ADDI: case VOP_SUBI: case VOP_MULI: case VOP_DIVI:
            case VOP_IFLTK: case VOP_IFLEK: case VOP_IFGTK: case VOP_IFGEK:
            case VOP_IFKLT: case VOP_IFKLE: case VOP_IFKGT: case VOP_IFKGE:
            case VOP_CALL1: case VOP_CALL2: case VOP_CALL3: case VOP_CALL4:
            case VOP_RET0: case VOP_RET1:
            case VOP_GETTK: case VOP_GETTRK: case VOP_SETTRK:
            case VOP_NEWTAB_LIST:
            case VOP_LOAD2K: case VOP_MOVE2:
            case VOP_CONCAT2: case VOP_CONCAT3: case VOP_CONCATK:
            case VOP_GETT_I: case VOP_SETT_I:
            case VOP_FORPREP1: case VOP_FORLOOP1:
            case VOP_GKFT: case VOP_NGKF:
                return true;
            default:
                return false;
        }
    };
    auto rep1 = [](std::string s, const std::string& f, const std::string& r) {
        size_t p = 0;
        while ((p = s.find(f, p)) != std::string::npos) {
            s.replace(p, f.size(), r);
            p += r.size();
        }
        return s;
    };
    auto repNames = [&](std::string s) {
        s = rep1(s, "P.kids[", "P[" + fKid + "][");
        s = rep1(s, "P.kct[", "P[" + fKct + "][");
        s = rep1(s, "P.kse[", "P[" + fKs + "][");
        s = rep1(s, "P.k[", "P[" + fK + "][");
        s = rep1(s, "fr.P.fl[", "fr.P[" + fFl + "][");
        s = rep1(s, "cp.uv[", "cp[" + fUv + "][");
        s = rep1(s, "#cp.uv", "#cp[" + fUv + "]");
        return s;
    };
    auto repSlots = [&](std::string s, const std::array<int, 5>& sl) {
        s = rep1(s, "ins[2]", "\x01""A\x01");
        s = rep1(s, "ins[3]", "\x01""B\x01");
        s = rep1(s, "ins[4]", "\x01""C\x01");
        s = rep1(s, "ins[5]", "\x01""S\x01");
        s = rep1(s, "ins[6]", "\x01""K\x01");
        s = rep1(s, "\x01""A\x01", "ins[" + std::to_string(sl[0]) + "]");
        s = rep1(s, "\x01""B\x01", "ins[" + std::to_string(sl[1]) + "]");
        s = rep1(s, "\x01""C\x01", "ins[" + std::to_string(sl[2]) + "]");
        s = rep1(s, "\x01""S\x01", "ins[" + std::to_string(sl[3]) + "]");
        s = rep1(s, "\x01""K\x01", "ins[" + std::to_string(sl[4]) + "]");
        return s;
    };
    std::unordered_map<int, std::vector<int>> csSlots;
    auto constStrip = [&](std::string s, int canon) {
        if (isDecoyCanon(canon)) return s;
        static const char* phs[5] = {"\x01""A\x01", "\x01""B\x01", "\x01""C\x01", "\x01""S\x01", "\x01""K\x01"};
        std::string out;
        out.reserve(s.size() + 16);
        const std::string ksCall = vKs + "(P,ins[";
        const std::string pkCall = "P.k[ins[";
        size_t i = 0;
        while (i < s.size()) {
            bool matched = false;
            for (int pass = 0; pass < 2 && !matched; ++pass) {
                const std::string& pat = pass == 0 ? ksCall : pkCall;
                if (pat.size() > 0 && i + pat.size() <= s.size() && s.compare(i, pat.size(), pat) == 0) {
                    size_t j = i + pat.size();
                    std::string num;
                    while (j < s.size() && s[j] >= '0' && s[j] <= '9') { num += s[j]; ++j; }
                    if (pass == 0 && !num.empty() && j < s.size() && s[j] == ')') {
                        int nn = std::atoi(num.c_str());
                        if (nn >= 2 && nn <= 6) {
                            out += phs[nn - 2];
                            csSlots[canon].push_back(opSlots[(size_t)canon][(size_t)(nn - 2)]);
                            i = j + 1;
                            matched = true;
                        }
                    } else if (pass == 1 && !num.empty() && j + 1 < s.size() && s[j] == ']' && s[j + 1] == ']') {
                        int nn = std::atoi(num.c_str());
                        if (nn >= 2 && nn <= 6) {
                            out += phs[nn - 2];
                            csSlots[canon].push_back(opSlots[(size_t)canon][(size_t)(nn - 2)]);
                            i = j + 2;
                            matched = true;
                        }
                    }
                }
            }
            if (!matched) { out += s[i]; ++i; }
        }
        return out;
    };
    auto hotFr = [&](std::string s) {
        s = rep1(s, "fr.P.fl[", "P[" + fFl + "][");
        s = rep1(s, "fr.halt", "halt");
        s = rep1(s, "fr.jc", "jc");
        s = rep1(s, "fr.vo", "vo");
        s = rep1(s, "fr.va", "va");
        s = rep1(s, "fr.uv", "uv");
        s = rep1(s, "fr.st", "st");
        s = rep1(s, "fr.P", "P");
        s = rep1(s, "fr.r", "r");
        s = rep1(s, "fr.m", "m");
        return s;
    };
    auto mkInto = [&](std::vector<HDef>& sink, int canon, bool withP, bool isHalt,
                      const std::string& body) {
        int opid = b.opId[canon];
        std::string c = "function(fr,r,m,ins,pc)";
        if (withP) c += " local P=fr.P";
        c += " ";

        bool hot = isHot(canon);
        bool decoyOp = isDecoyCanon(canon);
        double p1 = (!hot && decoyOp) ? 1.0 : 0.0;
        if (rng.chance(p1)) {
            c += trapGuard("ins[2]");
        }
        if (!hot && decoyOp && rng.chance(0.45)) {
            c += trapGuard("ins[5]");
        }

        c += body;
        c += isHalt ? " return -1 end" : " return pc end";
        c = repNames(repSlots(constStrip(c, canon), opSlots[(size_t)canon]));
        sink.push_back({opid, c});
    };
    auto mk = [&](int canon, bool withP, bool isHalt, const std::string& body) {
        mkInto(defs, canon, withP, isHalt, body);
    };
    const std::string PA = "\x01""A\x01";
    const std::string PBb = "\x01""B\x01";
    const std::string PCc = "\x01""C\x01";
    const std::string RA = "r[" + PA + "+m]";
    const std::string RB = "r[" + PBb + "+m]";
    const std::string RC = "r[" + PCc + "+m]";
    const std::string KI = vKs + "(P,ins[6])";
    const std::string JRinline = "local j9 if fr.jc then j9=fr.jc[pc-1] end if j9==nil then local j10,jc9=" + vJr + "(fr.P,fr.jc,pc,ins[7]) fr.jc=jc9 j9=j10 end pc=pc+j9";
    const std::string JRinlineHot = "local j9 if jc then j9=jc[pc-1] end if j9==nil then j9,jc=" + vJr + "(P,jc,pc,ins[7]) end pc=pc+j9";

    const std::string tmpN = N();
    const std::string tmpN2 = N();
    const std::string tmpN3 = N();
    auto pickForm = [&](const std::vector<std::string>& forms) {
        return forms[(size_t)rng.range(forms.size())];
    };
    mk(VOP_MOVE, false, false, pickForm({RA + "=" + RB, "do " + RA + "=" + RB + " end",
        "local " + tmpN + "=" + RB + " " + RA + "=" + tmpN}));
    mk(VOP_LOADNIL, false, false, pickForm({RA + "=nil", "do " + RA + "=nil end"}));
    mk(VOP_LOADTRUE, false, false, pickForm({RA + "=true", "do " + RA + "=true end"}));
    mk(VOP_LOADFALSE, false, false, pickForm({RA + "=false", "do " + RA + "=false end"}));
    mk(VOP_LOADINT, false, false, RA + "=ins[5]");
    mk(VOP_LOADK, true, false, RA + "=" + KI);

    mk(VOP_GETGLOBAL, true, false,
       "do local g8=fr.st.gm if g8 then local w8=g8[" + KI + "] if w8~=nil then " + RA +
           "=w8[1] else " + RA + "=" + vGnv + "(" + KI + ",fr.st) end else " + RA +
           "=" + vGnv + "(" + KI + ",fr.st) end end");
    mk(VOP_SETGLOBAL, true, false,

       b.sandboxGlobals
           ? "do local g9=fr.st if not g9.gm then g9.gm={} end g9.gm[" + KI + "]={" + RA + "} end"
           : "do local g9=fr.st if not g9.gm then g9.gm={} end g9.gm[" + KI + "]={" + RA +
                 "} " + vEnv + "[" + KI + "]=" + RA + " end");
    mk(VOP_GETUPVAL, false, false,
       "local c=fr.uv[ins[3]] local f=c.r if f then " + RA +
           "=f[c.m+c.idx] else " + RA + "=c.v end");
    mk(VOP_SETUPVAL, false, false,
       "local c=fr.uv[ins[3]] if c.r then c.r[c.m+c.idx]=" + RA +
           " else c.v=" + RA + " end");
    mk(VOP_GETT, false, false, pickForm({RA + "=" + RB + "[" + RC + "]",
        "local " + tmpN + "=" + RB + " " + RA + "=" + tmpN + "[" + RC + "]"}));
    mk(VOP_GETT_K, true, false, RA + "=" + RB + "[" + KI + "]");
    mk(VOP_SETT, false, false, pickForm({RB + "[" + RC + "]=" + RA,
        "do " + RB + "[" + RC + "]=" + RA + " end"}));
    mk(VOP_SETT_K, true, false, RB + "[" + KI + "]=" + RA);
    mk(VOP_NEWTABLE, false, false, RA + "={}");
    mk(VOP_SETLIST, false, false,
       "local t=" + RA + " local off=(ins[4]-1)*24 "
       "if ins[3]==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] local p9=ins[4] if p9>0 then p9=p9-1 else p9=#t end for i=1,m0.n do t[p9+i]=m0[i] end "
           "else for i=1,ins[3]-1 do t[off+i]=r[ins[2]+i+m] end end");
    mk(VOP_SELF, true, false,
       "r[ins[2]+1+m]=" + RB + " " + RA + "=" + RB + "[" + KI + "]");
    mk(VOP_CONCAT, false, false,
       "local x=" + RB + " for i=ins[3]+1,ins[4] do x=x..r[i+m] end " + RA +
           "=x");
    mk(VOP_ADD, false, false, pickForm({RA + "=" + RB + "+" + RC, "do " + RA + "=" + RB + "+" + RC + " end"}));
    mk(VOP_SUB, false, false, pickForm({RA + "=" + RB + "-" + RC, "do " + RA + "=" + RB + "-" + RC + " end"}));
    mk(VOP_MUL, false, false, pickForm({RA + "=" + RB + "*" + RC, "do " + RA + "=" + RB + "*" + RC + " end"}));
    mk(VOP_DIV, false, false, pickForm({RA + "=" + RB + "/" + RC, RA + "=" + RB + "/(" + RC + ")"}));
    mk(VOP_MOD, false, false, pickForm({RA + "=" + RB + "%" + RC, RA + "=" + RB + "%(" + RC + ")"}));
    mk(VOP_POW, false, false, pickForm({RA + "=" + RB + "^" + RC, RA + "=" + RB + "^(" + RC + ")"}));
    mk(VOP_ADDK, true, false, pickForm({RA + "=" + RB + "+P.k[ins[6]]", "do " + RA + "=" + RB + "+P.k[ins[6]] end"}));
    mk(VOP_SUBK, true, false, pickForm({RA + "=" + RB + "-P.k[ins[6]]", RA + "=" + RB + "-(P.k[ins[6]])"}));
    mk(VOP_MULK, true, false, pickForm({RA + "=" + RB + "*P.k[ins[6]]", "do " + RA + "=" + RB + "*P.k[ins[6]] end"}));
    mk(VOP_DIVK, true, false, pickForm({RA + "=" + RB + "/P.k[ins[6]]", RA + "=" + RB + "/(P.k[ins[6]])"}));
    mk(VOP_MODK, true, false, pickForm({RA + "=" + RB + "%P.k[ins[6]]", RA + "=" + RB + "%(P.k[ins[6]])"}));
    mk(VOP_POWK, true, false, pickForm({RA + "=" + RB + "^P.k[ins[6]]", RA + "=" + RB + "^(P.k[ins[6]])"}));
    mk(VOP_UNM, false, false, pickForm({RA + "=-" + RB, "do " + RA + "=-" + RB + " end"}));
    mk(VOP_NOT, false, false, pickForm({RA + "=not " + RB, "do " + RA + "=not " + RB + " end"}));
    mk(VOP_LEN, false, false, pickForm({RA + "=#" + RB,
        "local " + tmpN + "=" + RB + " " + RA + "=#" + tmpN}));
    mk(VOP_JMP, false, false, JRinline);
    mk(VOP_IFEQ, false, false, pickForm({"if " + RA + "==" + RB + " then " + JRinline + " end",
        "if (" + RA + "==" + RB + ") then " + JRinline + " end"}));
    mk(VOP_IFNE, false, false, pickForm({"if " + RA + "~=" + RB + " then " + JRinline + " end",
        "if (" + RA + "~=" + RB + ") then " + JRinline + " end"}));
    mk(VOP_IFLT, false, false, pickForm({"if " + RA + "<" + RB + " then " + JRinline + " end", "if " + RB + ">" + RA + " then " + JRinline + " end"}));
    mk(VOP_IFLE, false, false, pickForm({"if " + RA + "<=" + RB + " then " + JRinline + " end", "if " + RB + ">=" + RA + " then " + JRinline + " end"}));
    mk(VOP_IFGT, false, false, pickForm({"if " + RA + ">" + RB + " then " + JRinline + " end", "if " + RB + "<" + RA + " then " + JRinline + " end"}));
    mk(VOP_IFGE, false, false, pickForm({"if " + RA + ">=" + RB + " then " + JRinline + " end", "if " + RB + "<=" + RA + " then " + JRinline + " end"}));
    mk(VOP_IFEK, true, false, pickForm({"if " + RA + "==" + KI + " then " + JRinline + " end", "if (" + RA + "==" + KI + ") then " + JRinline + " end"}));
    mk(VOP_IFNK, true, false, pickForm({"if " + RA + "~=" + KI + " then " + JRinline + " end", "if " + KI + "~=" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLEQ, false, false, pickForm({"if #" + RA + "==" + RB + " then " + JRinline + " end", "if " + RB + "==#" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLNE, false, false, pickForm({"if #" + RA + "~=" + RB + " then " + JRinline + " end", "if " + RB + "~=#" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLLT, false, false, pickForm({"if #" + RA + "<" + RB + " then " + JRinline + " end", "if " + RB + ">#" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLLE, false, false, pickForm({"if #" + RA + "<=" + RB + " then " + JRinline + " end", "if " + RB + ">=#" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLGT, false, false, pickForm({"if #" + RA + ">" + RB + " then " + JRinline + " end", "if " + RB + "<#" + RA + " then " + JRinline + " end"}));
    mk(VOP_FLGE, false, false, pickForm({"if #" + RA + ">=" + RB + " then " + JRinline + " end", "if " + RB + "<=#" + RA + " then " + JRinline + " end"}));
    mk(VOP_JIFF, false, false, "if not " + RA + " then " + JRinline + " end");
    mk(VOP_JIFT, false, false, "if " + RA + " then " + JRinline + " end");
    mk(VOP_CALL, false, false,
       "local f=" + RA + " local rt local ag=ins[3] "
       "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "elseif ag==5 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m],r[ins[2]+4+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
           "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_CALLM, false, false,
       "local f=" + RA + " local m0=r[ins[2]+ins[3]+1+m][" + vMk +
           "] local rt "
           "if ins[3]==0 then rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ins[3]==1 then rt=" + vPk + "(f(r[ins[2]+1+m]," + vUpk + "(m0,1,m0.n))) "
           "elseif ins[3]==2 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m]," + vUpk + "(m0,1,m0.n))) "
           "else local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]) local w=ins[3] "
           "for i=1,m0.n do w=w+1 ar[w]=m0[i] end "
           "rt=" + vPk + "(f(" + vUpk + "(ar,1,w))) end " +
           "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_TAILCALL, false, true,
       "local f=" + RA + " fr.halt={t=1,f=f,a=" + vCra +
           "(r,m,ins[2]+1,ins[2]+ins[3]-1),n=ins[3]-1}");
    mk(VOP_RET, false, true,
       "if ins[3]==0 then fr.halt=" + RA + "[" + vMk + "] "
       "elseif ins[3]==1 then fr.halt={n=0} "
       "elseif ins[3]==2 then fr.halt={n=1,r[ins[2]+m]} "
       "elseif ins[3]==3 then fr.halt={n=2,r[ins[2]+m],r[ins[2]+1+m]} "
       "else local t=" + vCra + "(r,m,ins[2],ins[2]+ins[3]-2) t.n=ins[3]-1 fr.halt=t end");
    mk(VOP_RETM, false, true,
       "local t={} local w=0 for i=1,ins[3] do w=w+1 t[w]=r[ins[2]+i-1+m] end "
       "local m0=r[ins[2]+ins[3]+m][" + vMk + "] "
       "for i=1,m0.n do w=w+1 t[w]=m0[i] end t.n=w fr.halt=t");
    mk(VOP_VARARG, false, false,
       "if ins[3]==0 then " + RA + "={[" + vMk + "]=fr.va} else for i=1,ins[3]-1 do r[ins[2]+i-1+m]=fr.va[i] end end");
    mk(VOP_VARARG1, false, false, pickForm({RA + "=fr.va[1]",
        "local " + tmpN + "=fr.va " + RA + "=" + tmpN + "[1]"}));
    mk(VOP_SPILL, false, false,
       "local m0=" + RA + "[" + vMk +
           "] for i=1,ins[3] do r[ins[2]+i-1+m]=m0[i] end");
    mk(VOP_CLOSURE, true, false,
       "local cp=" + vPl + "(P.kids[ins[6]],P.st) local nu9=#cp.uv "
       "if nu9==0 then " + RA + "=" + vMc + "(cp," + vUv0 + ") else "
       "local vo=fr.vo if not vo then vo={} fr.vo=vo end "
       "local cells={} "
       "for i=1,nu9 do local ds=cp.uv[i] "
       "if ds[1]==0 then local rg=ds[2] local c0=vo[rg] "
       "if not c0 then c0={v=r[rg+m],r=r,m=m,idx=rg} vo[rg]=c0 end "
       "cells[i]=c0 else cells[i]=fr.uv[ds[2]] end end " + RA +
           "=" + vMc + "(cp,cells) end");
    mk(VOP_CLOSE, false, false, vCl + "(fr.vo,fr.r,fr.m,ins[2])");
    mk(VOP_FORPREP, false, false,
       std::string("if r[ins[2]+2+m]==0 then " + vErr + "(" + nmRef("for step is zero") +
                   ") end ") +
           RA + "=" + RA + "-r[ins[2]+2+m] " + JRinline);
    mk(VOP_FORLOOP, false, false,
       "local st=r[ins[2]+2+m] " + RA + "=" + RA + "+st "
       "if st>0 then if " + RA + "<=r[ins[2]+1+m] then r[ins[2]+3+m]=" + RA +
       " " + JRinline + " end "
       "elseif st<0 then if " + RA + ">=r[ins[2]+1+m] then r[ins[2]+3+m]=" +
       RA + " " + JRinline + " end end");
    mk(VOP_TFOR, false, false,
       std::string("local f=" + RA +
           " if type(f)~=" + vTfn + " then "
           "if type(f)==" + vTtb + " then local mt=" + vGmt +
           "(f) local it=mt and rawget(mt," + nmRef("__iter") + ") "
           "if type(it)==" + vTfn + " then local t0=" + vPk +
           "(it(f)) r[ins[2]+m]=t0[1] r[ins[2]+1+m]=t0[2] r[ins[2]+2+m]=t0[3] "
           "else r[ins[2]+m]=" + vNxt + " r[ins[2]+1+m]=f end end end "
           "f=r[ins[2]+m] local rs=" + vPk +
           "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "for i=1,ins[4] do r[ins[2]+2+i+m]=rs[i] end "
           "if r[ins[2]+3+m]~=nil then r[ins[2]+2+m]=r[ins[2]+3+m] else " + JRinline + " end"));
    mk(VOP_DISPATCH, false, false, "pc=fr.P.fl[" + RA + "]");
    mk(VOP_GETGF, true, false,

       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])]");
    mk(VOP_SCALL, true, false,
       "r[ins[2]+1+m]=" + RB + " " + RA + "=" + RB + "[" + KI +
       "] local f=" + RA + " local rt "
       "if ins[5]==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
       "elseif ins[5]==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
       "elseif ins[5]==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
       "else rt=" + vPk + "(f(r[ins[2]+1+m]," + vUpk + "(" + vCra + "(r,m,ins[2]+2,ins[2]+ins[5]-1),1,ins[5]-2))) end " +
       "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_RETK, true, true, "fr.halt={n=1," + KI + "}");
    mk(VOP_MCALL, true, false,
       "r[ins[2]+m]=r[ins[3]+m][" + KI + "] local f=" + RA + " local rt local ag=ins[5] "
       "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
           "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_GCALL, true, false,
       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])] local f=" + RA +
           " local rt local ag=ins[5] "
           "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
           "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_MTAIL, true, true,
       "r[ins[2]+m]=r[ins[3]+m][" + KI + "] local ar=" + vCra +
       "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
       "fr.halt={t=1,f=r[ins[2]+m],a=ar,n=ins[5]-1}");
    mk(VOP_GTAIL, true, true,
       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])] local ar=" + vCra +
       "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
       "fr.halt={t=1,f=" + RA + ",a=ar,n=ins[5]-1}");
    mk(VOP_KRET, true, true,
       "fr.halt={n=1," + RB + "[" + KI + "]}");
    mk(VOP_CRET, false, true,
       "local f=" + RA + " local rt "
       "if ins[3]==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]-1),1,ins[3]-1))) end "
           "fr.halt=rt");
    mk(VOP_SCT, true, true,
       "r[ins[2]+1+m]=r[ins[3]+m] " + RA + "=r[ins[3]+m][" + KI +
           "] local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
           "fr.halt={t=1,f=" + RA + ",a=ar,n=ins[5]-1}");
    mk(VOP_CRTM, false, true,
       "local f=" + RA + " local m0=r[ins[2]+ins[3]+1+m][" + vMk +
           "] local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]) local w=ins[3] "
           "for i=1,m0.n do w=w+1 ar[w]=m0[i] end "
           "fr.halt=" + vPk + "(f(" + vUpk + "(ar,1,w)))");
    mk(VOP_TSETK, true, false,
       "r[" + PA + "+m][" + KI + "]=" + vKs + "(P,ins[3])");
    mk(VOP_TGET2, true, false,
       "r[" + PA + "+m]=r[" + PCc + "+m][" + vKs + "(P,ins[3])] r[" + PA + "+m+1]=r[" + PCc + "+m][" + KI + "]");
    mk(VOP_TGETC, true, false,
       "r[" + PA + "+m]=r[" + PCc + "+m][" + vKs + "(P,ins[3])][" + KI + "]");
    mk(VOP_TADDK, true, false,
       std::string("local x=r[") + PCc + "+m][" + vKs + "(P,ins[3])] local w5=" + KI +
       " local s5=ins[5] " +
       (rng.chance(0.5)
           ? "if s5==1 then x=x+w5 elseif s5==2 then x=x-w5 elseif s5==3 then x=x*w5 "
           : "if s5==1 then x=x+w5 elseif s5==2 then x=x-w5 elseif s5==3 then x=x*w5 ") +
       "elseif s5==4 then x=x/w5 elseif s5==5 then x=x%w5 elseif s5==6 then x=x^w5 "
       "elseif s5==7 then x=w5-x elseif s5==8 then x=w5/x else x=w5^x end "
       "r[" + PA + "+m]=x");
    mk(VOP_KARITH, true, false,
       "local x=r[" + PCc + "+m] local s5=ins[5]-1 local w5=" + vKs + "(P,ins[3]) local q1=s5-s5%6 "
       "if q1==0 then x=x+w5 elseif q1==6 then x=x-w5 elseif q1==12 then x=x*w5 elseif q1==18 then x=x/w5 elseif q1==24 then x=x%w5 else x=x^w5 end "
       "local m6=s5%6 "
       "if m6==0 then x=x+" + KI + " elseif m6==1 then x=x-" + KI + " elseif m6==2 then x=x*" + KI + " elseif m6==3 then x=x/" + KI + " elseif m6==4 then x=x%" + KI + " else x=x^" + KI + " end "
       "r[" + PA + "+m]=x");
    mk(VOP_MVSETK, true, false,
       "r[" + PA + "+m][" + KI + "]=r[" + PBb + "+m]");
    mk(VOP_RSUBK, true, false, RA + "=" + KI + "-" + RB);
    mk(VOP_RDIVK, true, false, RA + "=" + KI + "/" + RB);
    mk(VOP_RPOWK, true, false, RA + "=" + KI + "^" + RB);
    mk(VOP_ADDI, false, false, RA + "=" + RB + "+ins[5]");
    mk(VOP_SUBI, false, false, RA + "=" + RB + "-ins[5]");
    mk(VOP_MULI, false, false, RA + "=" + RB + "*ins[5]");
    mk(VOP_IFLTK, true, false, "if " + RA + "<" + KI + " then " + JRinline + " end");
    mk(VOP_IFLEK, true, false, "if " + RA + "<=" + KI + " then " + JRinline + " end");
    mk(VOP_IFGTK, true, false, "if " + RA + ">" + KI + " then " + JRinline + " end");
    mk(VOP_IFGEK, true, false, "if " + RA + ">=" + KI + " then " + JRinline + " end");
    mk(VOP_IFKLT, true, false, "if " + KI + "<" + RA + " then " + JRinline + " end");
    mk(VOP_IFKLE, true, false, "if " + KI + "<=" + RA + " then " + JRinline + " end");
    mk(VOP_IFKGT, true, false, "if " + KI + ">" + RA + " then " + JRinline + " end");
    mk(VOP_IFKGE, true, false, "if " + KI + ">=" + RA + " then " + JRinline + " end");
    mk(VOP_CALL1, false, false,
       "local f=" + RA + " local rt=" + vPk + "(f(r[ins[2]+1+m])) local wg=ins[3] "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_CALL2, false, false,
       "local f=" + RA + " local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) local wg=ins[3] "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_CALL3, false, false,
       "local f=" + RA + " local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) local wg=ins[3] "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_CALL4, false, false,
       "local f=" + RA + " local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m],r[ins[2]+4+m])) local wg=ins[3] "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mk(VOP_DIVI, false, false, RA + "=" + RB + "/ins[5]");
    mk(VOP_FDIV, false, false,
       pickForm({RA + "=" + vFlr + "(" + RB + "/" + RC + ")",
                 "do " + RA + "=" + vFlr + "(" + RB + "/" + RC + ") end",
                 "local " + tmpN + "=" + vFlr + "(" + RB + "/" + RC + ") " + RA + "=" + tmpN}));
    mk(VOP_RET0, false, true, "fr.halt={n=0}");
    mk(VOP_RET1, false, true, "fr.halt={n=1," + RA + "}");
    mk(VOP_GETTK, true, false, RA + "=" + RB + "[" + KI + "][" + RC + "]");
    mk(VOP_GETTRK, true, false, RA + "=" + RB + "[" + RC + "][" + KI + "]");
    mk(VOP_SETTRK, true, false, RB + "[" + RC + "]=" + KI);
    mk(VOP_NEWTAB_LIST, false, false,
       "local t={} for i=1,ins[3] do t[i]=r[ins[2]+i+m] end r[ins[2]+m]=t");
    mk(VOP_LOAD2K, true, false,
       RA + "=" + KI + " r[ins[2]+1+m]=" + vKs + "(P,ins[3])");
    mk(VOP_MOVE2, false, false,
       RA + "=" + RB + " r[ins[2]+1+m]=r[ins[3]+1+m]");
    mk(VOP_CONCAT2, false, false, RA + "=" + RB + ".." + RC);
    mk(VOP_CONCAT3, false, false,
       RA + "=" + RB + "..r[ins[3]+1+m]..r[ins[3]+2+m]");
    mk(VOP_CONCATK, true, false, RA + "=" + RB + ".." + KI);
    mk(VOP_GETT_I, false, false, RA + "=" + RB + "[ins[5]]");
    mk(VOP_SETT_I, false, false, RB + "[ins[5]]=" + RA);
    mk(VOP_FORPREP1, false, false, RA + "=" + RA + "-1 " + JRinline);
    mk(VOP_FORLOOP1, false, false,
       RA + "=" + RA + "+1 if " + RA + "<=r[ins[2]+1+m] then r[ins[2]+3+m]=" +
       RA + " " + JRinline + " end");
    mk(VOP_STATEJMP, false, false, "pc=fr.P.fl[ins[5]]");
    mk(VOP_GKFT, true, false, "if (" + RA + ")[" + KI + "] then " + JRinline + " end");
    mk(VOP_NGKF, true, false, "if not (" + RA + ")[" + KI + "] then " + JRinline + " end");
    mk(VOP_LENK, false, false,
       pickForm({RA + "=#(" + RB + ")+ins[5]",
                 "do " + RA + "=#(" + RB + ")+ins[5] end",
                 "local " + tmpN + "=#(" + RB + ") " + RA + "=" + tmpN + "+ins[5]"}));
    mk(VOP_MOVE3, false, false,
       "do " + RA + "=" + RB + " r[ins[2]+1+m]=r[ins[3]+1+m] r[ins[2]+2+m]=r[ins[3]+2+m] end");
    mk(VOP_GKFT, true, false, "if (" + RA + ")[" + KI + "] then " + JRinline + " end");
    mk(VOP_NGKF, true, false, "if not (" + RA + ")[" + KI + "] then " + JRinline + " end");
    mk(VOP_LENK, false, false,
       pickForm({RA + "=#(" + RB + ")+ins[5]",
                 "do " + RA + "=#(" + RB + ")+ins[5] end",
                 "local " + tmpN + "=#(" + RB + ") " + RA + "=" + tmpN + "+ins[5]"}));
    mk(VOP_MOVE3, false, false,
       "do " + RA + "=" + RB + " r[ins[2]+1+m]=r[ins[3]+1+m] r[ins[2]+2+m]=r[ins[3]+2+m] end");
    mk(VOP_NGKF, true, false, "if not (" + RA + ")[" + KI + "] then " + JRinline + " end");
    auto decoyGuard = [&](const std::string& varExpr) {
        std::string g = trapGuard(varExpr);
        g = rep1(g, vWp + "() ", RA + "=" + RA + " ");
        g = rep1(g, "return -1 ", RA + "=" + RA + " ");
        return g;
    };


    std::vector<std::pair<int, std::string>> decoyHotBodies;
    for (int d = VOP_DECOY0; d <= VOP_DECOY11; ++d) {
        if ((d >= VOP_OCTAN && d <= VOP_OCTA7) || (d >= VOP_NONAN && d <= VOP_NONA6))
            continue;
        std::string body;
        if (d >= VOP_DECOY0 + 48) {
            const int vsel = (int)rng.range(3);
            const std::string ve = vsel == 0 ? "ins[2]" : (vsel == 1 ? "ins[4]" : "ins[5]");
            const int msel = (int)rng.range(2);
            if (msel == 0) {
                body = decoyGuard(ve);
                if (rng.chance(0.35)) body += decoyGuard(ve == "ins[2]" ? "ins[4]" : "ins[2]");
            } else {
                body = "do " + decoyGuard(ve) + "end";
            }
            mk(d, false, false, body);
            if (std::getenv("EXF_NOHOTDECOY") == nullptr)
                decoyHotBodies.push_back({d, std::string(" ") + body});
            continue;
        }
        if (d >= VOP_DECOY0 + 16) {
            const std::string dn = N();
            int sel = (int)rng.range(20);
            if (sel == 0) body = "if " + RB + " then " + RA + "=" + RA + " end";
            else if (sel == 1) body = "if " + RB + " then else " + RA + "=" + RA + " end";
            else if (sel == 2) body = "if " + RB + "==nil then else " + RA + "=" + RA + " end";
            else if (sel == 3) body = "if " + RB + "~=nil then " + RA + "=" + RA + " end";
            else if (sel == 4) body = "if " + RB + " then local " + dn + "=" + RA + " " + RA + "=" + RA + " end";
            else if (sel == 5) body = "if " + RC + " then " + RA + "=" + RA + " else local " + dn + "=" + RB + " end";
            else if (sel == 6) body = "if " + RB + " then if " + RC + " then " + RA + "=" + RA + " end end";
            else if (sel == 7) body = "do if " + RB + " then " + RA + "=" + RA + " end end";
            else if (sel == 8) body = "if " + RB + " and " + RB + " then " + RA + "=" + RA + " end";
            else if (sel == 9) body = "if " + RB + " or " + RB + " then " + RA + "=" + RA + " end";
            else if (sel == 10) body = "if " + RB + "==" + RB + " then " + RA + "=" + RA + " end";
            else if (sel == 11) body = "while " + RB + " and false do end";
            else if (sel == 12) body = "if " + RB + " then " + RA + "=" + RA + " elseif " + RC + " then " + RA + "=" + RA + " end";
            else if (sel == 13) body = "if not not " + RB + " then " + RA + "=" + RA + " end";
            else if (sel == 14) body = "if " + RB + " then " + RA + "=" + RA + " else " + RA + "=" + RA + " end";
            else if (sel == 15) body = "if " + RC + "==nil then " + RA + "=" + RA + " end";
            else if (sel == 16) body = "do local " + dn + "=" + RC + " if " + dn + " then " + RA + "=" + RA + " end end";
            else if (sel == 17) body = "if " + RB + "==nil or " + RB + "~=nil then " + RA + "=" + RA + " end";
            else if (sel == 18) body = "if not (" + RB + " and false) then " + RA + "=" + RA + " end";
            else body = "repeat until " + RB + "==nil or " + RB + "~=nil";
            mk(d, false, false, body);
            if (std::getenv("EXF_NOHOTDECOY") == nullptr)
                decoyHotBodies.push_back({d, std::string(" ") + body});
            continue;
        }
        int sel = (int)rng.range(24);
        if (sel == 0) body = RA + "=" + RB;
        else if (sel == 1) body = RA + "=" + RC;
        else if (sel == 2) body = RA + "=nil";
        else if (sel == 3) body = RA + "=not " + RB;
        else if (sel == 4) body = "local qx=" + RB + " " + RA + "=" + RB;
        else if (sel == 5) body = "if " + RB + "==nil then " + RA + "=nil else " + RA + "=" + RB + " end";
        else if (sel == 6) body = RA + "=" + RB + " local qy=" + RC;
        else if (sel == 7) body = RA + "=" + RC + " local qz=" + RB;
        else if (sel == 8) body = RA + "=" + RB + " " + RA + "=nil";
        else if (sel == 9) body = "do " + RA + "=" + RC + " end";
        else if (sel == 10) body = RA + "=(" + RB + ")";
        else if (sel == 11) body = "local qw=" + RC + " " + RA + "=qw";
        else if (sel == 12) body = RA + "=" + RB + "==nil";
        else if (sel == 13) body = "if " + RC + " then " + RA + "=" + RB + " else " + RA + "=nil end";
        else if (sel == 14) body = RA + "=" + RB + " local qe=" + RB + " qe=nil";
        else if (sel == 15) body = "do local qr=" + RB + " " + RA + "=qr end";
        else if (sel == 16) body = "if " + RB + " then " + RA + "=" + RB + " else " + RA + "=" + RC + " end";
        else if (sel == 17) body = RA + "=" + RC + " " + RA + "=" + RA;
        else if (sel == 18) body = "local qf=" + RB + " " + RA + "=qf";
        else if (sel == 19) body = RA + "=nil if " + RB + " then " + RA + "=" + RB + " end";
        else if (sel == 20) body = RA + "=(" + RB + "==" + RC + ")";
        else if (sel == 21) body = "if " + RB + "==" + RC + " then " + RA + "=" + RB + " end";
        else if (sel == 22) body = "do " + RA + "=" + RB + " local qg=" + RC + " end";
        else body = "if " + RC + "==nil then " + RA + "=" + RC + " else " + RA + "=" + RB + " end";
        mk(d, false, false, body);
        if (std::getenv("EXF_NOHOTDECOY") == nullptr)
            decoyHotBodies.push_back({d, std::string(" ") + body});
    }

    struct HotDef { int opid; std::string body; };
    auto chainWorthy = [&](int canon) {
        if (canon < 0 || canon >= VOP_DECOY0) return false;
        return canon < (int)b.opFreq.size() && b.opFreq[(size_t)canon] > 0;
    };
    const std::string KI6s = vKs + "(P,ins[6])";
    const std::string KI3s = vKs + "(P,ins[3])";
    const std::string kvH6 = N();
    const std::string kvH3 = N();
    auto inlineKs = [&](std::string c) {
        if (c.find(KI6s) != std::string::npos) {
            c = rep1(c, KI6s, kvH6);
            c = "local " + kvH6 + "=P.k[ins[6]] if " + kvH6 + "==nil then local e8=P.kse[ins[6]] if e8 then " +
                kvH6 + "=" + vGs + "(e8,P.st) P.k[ins[6]]=" + kvH6 + " else local c8=P.kct[ins[6]] if c8 then " +
                kvH6 + "=" + vKcd + "(P[" + fKe + "],P[" + fPr + "],ins[6],c8) P.k[ins[6]]=" + kvH6 + " P.kct[ins[6]]=nil end end end " + c;
        }
        if (c.find(KI3s) != std::string::npos) {
            c = rep1(c, KI3s, kvH3);
            c = "local " + kvH3 + "=P.k[ins[3]] if " + kvH3 + "==nil then local e9=P.kse[ins[3]] if e9 then " +
                kvH3 + "=" + vGs + "(e9,P.st) P.k[ins[3]]=" + kvH3 + " else local c9=P.kct[ins[3]] if c9 then " +
                kvH3 + "=" + vKcd + "(P[" + fKe + "],P[" + fPr + "],ins[3],c9) P.k[ins[3]]=" + kvH3 + " P.kct[ins[3]]=nil end end end " + c;
        }
        return c;
    };
    std::vector<HotDef> hotDefs;
    auto hoistIns = [&](std::string c) {
        for (int sn2 = 2; sn2 <= 7; ++sn2) {
            const std::string tok = "ins[" + std::to_string(sn2) + "]";
            size_t cnt = 0;
            size_t pp = 0;
            while ((pp = c.find(tok, pp)) != std::string::npos) { ++cnt; pp += tok.size(); }
            if (cnt < 2) continue;
            const std::string hn = N();
            std::string pro = "local " + hn + "=" + tok + " ";
            size_t qq = 0;
            while ((qq = c.find(tok, qq)) != std::string::npos) {
                c.replace(qq, tok.size(), hn);
                qq += hn.size();
            }
            c = pro + c;
        }
        return c;
    };
    auto mkin = [&](int canon, const std::string& body, bool halt = false) {
        if (!chainWorthy(canon)) return;


        if (canon >= 0 && canon < (int)b.usedCanon.size() && !b.usedCanon[(size_t)canon])
            return;
        std::string c = hoistIns(repNames(hotFr(repSlots(inlineKs(constStrip(body, canon)), opSlots[(size_t)canon]))));
        if (std::getenv("EXF_MKDBG")) {
            static std::ofstream md("/tmp/mkdbg.txt", std::ios::trunc);
            md << "canon=" << canon << " opid=" << b.opId[canon] << "\nIN : " << body
               << "\nOUT: " << c << "\n\n";
        }
        if (halt) c += " pc=-1 break";
        hotDefs.push_back({b.opId[canon], c});
    };
    mkin(VOP_MOVE, RA + "=" + RB);
    mkin(VOP_STATEJMP, "pc=fr.P.fl[ins[5]]");
    mkin(VOP_CALL1,
       "local f=" + RA + " local wg=ins[3] "
       "if wg==2 then r[ins[2]+m]=f(r[ins[2]+1+m]) "
       "else local rt=" + vPk + "(f(r[ins[2]+1+m])) "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_ADD, RA + "=" + RB + "+" + RC);
    mkin(VOP_DISPATCH, "pc=fr.P.fl[" + RA + "]");
    mkin(VOP_IFLTK, "if " + RA + "<" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_RET1, "local h93=P.hs1 if not h93 then h93={} P.hs1=h93 end h93.t=nil h93.n=1 h93[1]=" + RA + " fr.halt=h93", true);
    mkin(VOP_GETT_K, RA + "=" + RB + "[" + KI + "]");
    mkin(VOP_JMP, JRinlineHot);
    mkin(VOP_LOADINT, RA + "=ins[5]");
    mkin(VOP_GETT, RA + "=" + RB + "[" + RC + "]");
    mkin(VOP_IFEK, "if " + RA + "==" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_IFNK, "if " + RA + "~=" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_GETUPVAL,
       "local c=fr.uv[ins[3]] local f=c.r if f then " + RA +
           "=f[c.m+c.idx] else " + RA + "=c.v end");
    mkin(VOP_ADDI, RA + "=" + RB + "+ins[5]");
    mkin(VOP_SUBI, RA + "=" + RB + "-ins[5]");
    mkin(VOP_ADDK, RA + "=" + RB + "+P.k[ins[6]]");
    mkin(VOP_SUBK, RA + "=" + RB + "-P.k[ins[6]]");
    mkin(VOP_MULK, RA + "=" + RB + "*P.k[ins[6]]");
    mkin(VOP_GETT_I, RA + "=" + RB + "[ins[5]]");
    mkin(VOP_JIFF, "if not " + RA + " then " + JRinlineHot + " end");
    mkin(VOP_JIFT, "if " + RA + " then " + JRinlineHot + " end");
    mkin(VOP_CALL2,
       "local f=" + RA + " local wg=ins[3] "
       "if wg==2 then r[ins[2]+m]=f(r[ins[2]+1+m],r[ins[2]+2+m]) "
       "else local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_RET0, "local h94=P.hs1 if not h94 then h94={} P.hs1=h94 end h94.t=nil h94.n=0 fr.halt=h94", true);
    mkin(VOP_NOT, RA + "=not " + RB);
    mkin(VOP_MUL, RA + "=" + RB + "*" + RC);
    mkin(VOP_SUB, RA + "=" + RB + "-" + RC);
    mkin(VOP_MOD, RA + "=" + RB + "%" + RC);
    mkin(VOP_IFLT, "if " + RA + "<" + RB + " then " + JRinlineHot + " end");
    mkin(VOP_IFLE, "if " + RA + "<=" + RB + " then " + JRinlineHot + " end");
    mkin(VOP_IFGT, "if " + RA + ">" + RB + " then " + JRinlineHot + " end");
    mkin(VOP_IFGE, "if " + RA + ">=" + RB + " then " + JRinlineHot + " end");
    mkin(VOP_IFLEK, "if " + RA + "<=" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_IFGTK, "if " + RA + ">" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_IFGEK, "if " + RA + ">=" + KI + " then " + JRinlineHot + " end");
    mkin(VOP_MCALL,
       "r[ins[2]+m]=r[ins[3]+m][" + KI + "] local f=" + RA + " local rt local ag=ins[5] "
       "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
       "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mkin(VOP_SCALL,
       "r[ins[2]+1+m]=" + RB + " " + RA + "=" + RB + "[" + KI +
       "] local f=" + RA + " local rt "
       "if ins[5]==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
       "elseif ins[5]==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
       "elseif ins[5]==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
       "else rt=" + vPk + "(f(r[ins[2]+1+m]," + vUpk + "(" + vCra + "(r,m,ins[2]+2,ins[2]+ins[5]-1),1,ins[5]-2))) end " +
       "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mkin(VOP_CALL3,
       "local f=" + RA + " local wg=ins[3] "
       "if wg==2 then r[ins[2]+m]=f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m]) "
       "else local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_CALL4,
       "local f=" + RA + " local wg=ins[3] "
       "if wg==2 then r[ins[2]+m]=f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m],r[ins[2]+4+m]) "
       "else local rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m],r[ins[2]+4+m])) "
       "if wg==0 then " + RA + "={[" + vMk + "]=rt} "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_MULI, RA + "=" + RB + "*ins[5]");
    mkin(VOP_DIVI, RA + "=" + RB + "/ins[5]");
    mkin(VOP_GKFT, "if (" + RA + ")[" + KI + "] then " + JRinlineHot + " end");
    mkin(VOP_NGKF, "if not (" + RA + ")[" + KI + "] then " + JRinlineHot + " end");
    mkin(VOP_GKFT, "if (" + RA + ")[" + KI + "] then " + JRinlineHot + " end");
    mkin(VOP_NGKF, "if not (" + RA + ")[" + KI + "] then " + JRinlineHot + " end");
    mkin(VOP_LOADNIL, pickForm({RA + "=nil", "do " + RA + "=nil end"}));
    mkin(VOP_LOADTRUE, pickForm({RA + "=true", "do " + RA + "=true end"}));
    mkin(VOP_LOADFALSE, pickForm({RA + "=false", "do " + RA + "=false end"}));
    mkin(VOP_LOADK, RA + "=" + KI);
    mkin(VOP_GETGLOBAL,
       "do local g8=fr.st.gm if g8 then local w8=g8[" + KI + "] if w8~=nil then " + RA +
           "=w8[1] else " + RA + "=" + vGnv + "(" + KI + ",fr.st) end else " + RA +
           "=" + vGnv + "(" + KI + ",fr.st) end end");
    mkin(VOP_SETGLOBAL,
       b.sandboxGlobals
           ? "do local g9=fr.st if not g9.gm then g9.gm={} end g9.gm[" + KI + "]={" + RA + "} end"
           : "do local g9=fr.st if not g9.gm then g9.gm={} end g9.gm[" + KI + "]={" + RA +
                 "} " + vEnv + "[" + KI + "]=" + RA + " end");
    mkin(VOP_SETUPVAL,
       "local c=fr.uv[ins[3]] if c.r then c.r[c.m+c.idx]=" + RA +
           " else c.v=" + RA + " end");
    mkin(VOP_SETT, pickForm({RB + "[" + RC + "]=" + RA,
        "do " + RB + "[" + RC + "]=" + RA + " end"}));
    mkin(VOP_SETT_K, RB + "[" + KI + "]=" + RA);
    mkin(VOP_NEWTABLE, RA + "={}");
    mkin(VOP_SETLIST,
       "local t=" + RA + " local off=(ins[4]-1)*24 "
       "if ins[3]==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] local p9=ins[4] if p9>0 then p9=p9-1 else p9=#t end for i=1,m0.n do t[p9+i]=m0[i] end "
           "else for i=1,ins[3]-1 do t[off+i]=r[ins[2]+i+m] end end");
    mkin(VOP_SELF, "r[ins[2]+1+m]=" + RB + " " + RA + "=" + RB + "[" + KI + "]");
    mkin(VOP_CONCAT,
       "local x=" + RB + " for i=ins[3]+1,ins[4] do x=x..r[i+m] end " + RA +
           "=x");
    mkin(VOP_DIV, pickForm({RA + "=" + RB + "/" + RC, RA + "=" + RB + "/(" + RC + ")"}));
    mkin(VOP_POW, pickForm({RA + "=" + RB + "^" + RC, RA + "=" + RB + "^(" + RC + ")"}));
    mkin(VOP_DIVK, pickForm({RA + "=" + RB + "/P.k[ins[6]]", RA + "=" + RB + "/(P.k[ins[6]])"}));
    mkin(VOP_MODK, pickForm({RA + "=" + RB + "%P.k[ins[6]]", RA + "=" + RB + "%(P.k[ins[6]])"}));
    mkin(VOP_POWK, pickForm({RA + "=" + RB + "^P.k[ins[6]]", RA + "=" + RB + "^(P.k[ins[6]])"}));
    mkin(VOP_UNM, pickForm({RA + "=-" + RB, "do " + RA + "=-" + RB + " end"}));
    mkin(VOP_LEN, pickForm({RA + "=#" + RB,
        "local " + tmpN + "=" + RB + " " + RA + "=#" + tmpN}));
    mkin(VOP_LENK,
       pickForm({RA + "=#(" + RB + ")+ins[5]",
                 "do " + RA + "=#(" + RB + ")+ins[5] end",
                 "local " + tmpN + "=#(" + RB + ") " + RA + "=" + tmpN + "+ins[5]"}));
    mkin(VOP_IFEQ, pickForm({"if " + RA + "==" + RB + " then " + JRinlineHot + " end",
        "if (" + RA + "==" + RB + ") then " + JRinlineHot + " end"}));
    mkin(VOP_IFNE, pickForm({"if " + RA + "~=" + RB + " then " + JRinlineHot + " end",
        "if (" + RA + "~=" + RB + ") then " + JRinlineHot + " end"}));
    mkin(VOP_FLEQ, pickForm({"if #" + RA + "==" + RB + " then " + JRinlineHot + " end", "if " + RB + "==#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_FLNE, pickForm({"if #" + RA + "~=" + RB + " then " + JRinlineHot + " end", "if " + RB + "~=#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_FLLT, pickForm({"if #" + RA + "<" + RB + " then " + JRinlineHot + " end", "if " + RB + ">#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_FLLE, pickForm({"if #" + RA + "<=" + RB + " then " + JRinlineHot + " end", "if " + RB + ">=#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_FLGT, pickForm({"if #" + RA + ">" + RB + " then " + JRinlineHot + " end", "if " + RB + "<#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_FLGE, pickForm({"if #" + RA + ">=" + RB + " then " + JRinlineHot + " end", "if " + RB + "<=#" + RA + " then " + JRinlineHot + " end"}));
    mkin(VOP_CALL,
       "local f=" + RA + " local ag=ins[3] local wg=ins[4] "
       "if wg==2 and ag==1 then r[ins[2]+m]=f() "
       "elseif wg==2 and ag==2 then r[ins[2]+m]=f(r[ins[2]+1+m]) "
       "else local rt "
       "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "elseif ag==5 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m],r[ins[2]+4+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_CALLM,
       "local f=" + RA + " local m0=r[ins[2]+ins[3]+1+m][" + vMk +
           "] local wg=ins[4] "
           "if wg==2 and ins[3]==1 then r[ins[2]+m]=f(r[ins[2]+1+m]," + vUpk + "(m0,1,m0.n)) "
           "else local rt "
           "if ins[3]==0 then rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ins[3]==1 then rt=" + vPk + "(f(r[ins[2]+1+m]," + vUpk + "(m0,1,m0.n))) "
           "elseif ins[3]==2 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m]," + vUpk + "(m0,1,m0.n))) "
           "else local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]) local w=ins[3] "
           "for i=1,m0.n do w=w+1 ar[w]=m0[i] end "
           "rt=" + vPk + "(f(" + vUpk + "(ar,1,w))) end " +
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end end");
    mkin(VOP_TAILCALL,
       "local f=" + RA + " fr.halt={t=1,f=f,a=" + vCra +
           "(r,m,ins[2]+1,ins[2]+ins[3]-1),n=ins[3]-1}", true);
    mkin(VOP_RET,
       "if ins[3]==0 then fr.halt=" + RA + "[" + vMk + "] "
       "elseif ins[3]==1 then local h90=P.hs1 if not h90 then h90={} P.hs1=h90 end h90.t=nil h90.n=0 fr.halt=h90 "
       "elseif ins[3]==2 then local h91=P.hs1 if not h91 then h91={} P.hs1=h91 end h91.t=nil h91.n=1 h91[1]=r[ins[2]+m] fr.halt=h91 "
       "elseif ins[3]==3 then local h92=P.hs1 if not h92 then h92={} P.hs1=h92 end h92.t=nil h92.n=2 h92[1]=r[ins[2]+m] h92[2]=r[ins[2]+1+m] fr.halt=h92 "
       "else local t=" + vCra + "(r,m,ins[2],ins[2]+ins[3]-2) t.n=ins[3]-1 fr.halt=t end", true);
    mkin(VOP_RETM,
       "local t={} local w=0 for i=1,ins[3] do w=w+1 t[w]=r[ins[2]+i-1+m] end "
       "local m0=r[ins[2]+ins[3]+m][" + vMk + "] "
       "for i=1,m0.n do w=w+1 t[w]=m0[i] end t.n=w fr.halt=t", true);
    mkin(VOP_VARARG,
       "if ins[3]==0 then " + RA + "={[" + vMk + "]=fr.va} else for i=1,ins[3]-1 do r[ins[2]+i-1+m]=fr.va[i] end end");
    mkin(VOP_VARARG1, pickForm({RA + "=fr.va[1]",
        "local " + tmpN + "=fr.va " + RA + "=" + tmpN + "[1]"}));
    mkin(VOP_SPILL,
       "local m0=" + RA + "[" + vMk +
           "] for i=1,ins[3] do r[ins[2]+i-1+m]=m0[i] end");
    mkin(VOP_CLOSURE,
       "local cp=" + vPl + "(P.kids[ins[6]],P.st) local nu9=#cp.uv "
       "if nu9==0 then " + RA + "=" + vMc + "(cp," + vUv0 + ") else "
       "if not vo then vo={} end "
       "local cells={} "
       "for i=1,nu9 do local ds=cp.uv[i] "
       "if ds[1]==0 then local rg=ds[2] local c0=vo[rg] "
       "if not c0 then c0={v=r[rg+m],r=r,m=m,idx=rg} vo[rg]=c0 end "
       "cells[i]=c0 else cells[i]=uv[ds[2]] end end " + RA +
           "=" + vMc + "(cp,cells) end");
    mkin(VOP_CLOSE, vCl + "(vo,r,m,ins[2])");
    mkin(VOP_FORPREP,
       std::string("if r[ins[2]+2+m]==0 then " + vErr + "(" + nmRef("for step is zero") +
                   ") end ") +
           RA + "=" + RA + "-r[ins[2]+2+m] " + JRinline);
    mkin(VOP_FORLOOP,
       "local st=r[ins[2]+2+m] " + RA + "=" + RA + "+st "
       "if st>0 then if " + RA + "<=r[ins[2]+1+m] then r[ins[2]+3+m]=" + RA +
       " " + JRinlineHot + " end "
       "elseif st<0 then if " + RA + ">=r[ins[2]+1+m] then r[ins[2]+3+m]=" +
       RA + " " + JRinlineHot + " end end");
    mkin(VOP_TFOR,
       std::string("local f=" + RA +
           " if type(f)~=" + vTfn + " then "
           "if type(f)==" + vTtb + " then local mt=" + vGmt +
           "(f) local it=mt and rawget(mt," + nmRef("__iter") + ") "
           "if type(it)==" + vTfn + " then local t0=" + vPk +
           "(it(f)) r[ins[2]+m]=t0[1] r[ins[2]+1+m]=t0[2] r[ins[2]+2+m]=t0[3] "
           "else r[ins[2]+m]=" + vNxt + " r[ins[2]+1+m]=f end end end "
           "f=r[ins[2]+m] local rs=" + vPk +
           "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "for i=1,ins[4] do r[ins[2]+2+i+m]=rs[i] end "
           "if r[ins[2]+3+m]~=nil then r[ins[2]+2+m]=r[ins[2]+3+m] else " + JRinlineHot + " end"));
    mkin(VOP_GETGF,
       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])]");
    mkin(VOP_RETK, "fr.halt={n=1," + KI + "}", true);
    mkin(VOP_GCALL,
       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])] local f=" + RA +
           " local rt local ag=ins[5] "
           "if ag==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "elseif ag==1 then rt=" + vPk + "(f()) "
           "elseif ag==2 then rt=" + vPk + "(f(r[ins[2]+1+m])) "
           "elseif ag==3 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m])) "
           "elseif ag==4 then rt=" + vPk + "(f(r[ins[2]+1+m],r[ins[2]+2+m],r[ins[2]+3+m])) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ag-1),1,ag-1))) end " +
       "local wg=ins[4] "
       "if wg==0 then r[ins[2]+m]={[" + vMk + "]=rt} "
       "elseif wg==2 then r[ins[2]+m]=rt[1] "
       "elseif wg==3 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] "
       "elseif wg==4 then r[ins[2]+m]=rt[1] r[ins[2]+1+m]=rt[2] r[ins[2]+2+m]=rt[3] "
       "elseif wg>1 then for i=1,wg-1 do r[ins[2]+i-1+m]=rt[i] end end");
    mkin(VOP_MTAIL,
       "r[ins[2]+m]=r[ins[3]+m][" + KI + "] local ar=" + vCra +
       "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
       "fr.halt={t=1,f=r[ins[2]+m],a=ar,n=ins[5]-1}", true);
    mkin(VOP_GTAIL,
       RA + "=" + vGnv + "(" + KI + ",fr.st)[" + vKs + "(P,ins[3])] local ar=" + vCra +
       "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
       "fr.halt={t=1,f=" + RA + ",a=ar,n=ins[5]-1}", true);
    mkin(VOP_KRET,
       "fr.halt={n=1," + RB + "[" + KI + "]}", true);
    mkin(VOP_CRET,
       "local f=" + RA + " local rt "
       "if ins[3]==0 then local m0=r[ins[2]+1+m][" + vMk +
           "] rt=" + vPk + "(f(" + vUpk + "(m0,1,m0.n))) "
           "else rt=" + vPk + "(f(" + vUpk + "(" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]-1),1,ins[3]-1))) end "
           "fr.halt=rt", true);
    mkin(VOP_SCT,
       "r[ins[2]+1+m]=r[ins[3]+m] " + RA + "=r[ins[3]+m][" + KI +
           "] local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[5]-1) "
           "fr.halt={t=1,f=" + RA + ",a=ar,n=ins[5]-1}", true);
    mkin(VOP_CRTM,
       "local f=" + RA + " local m0=r[ins[2]+ins[3]+1+m][" + vMk +
           "] local ar=" + vCra + "(r,m,ins[2]+1,ins[2]+ins[3]) local w=ins[3] "
           "for i=1,m0.n do w=w+1 ar[w]=m0[i] end "
           "fr.halt=" + vPk + "(f(" + vUpk + "(ar,1,w)))", true);
    mkin(VOP_TSETK,
       "r[" + PA + "+m][" + KI + "]=" + vKs + "(P,ins[3])");
    mkin(VOP_TGET2,
       "r[" + PA + "+m]=r[" + PCc + "+m][" + vKs + "(P,ins[3])] r[" + PA + "+m+1]=r[" + PCc + "+m][" + KI + "]");
    mkin(VOP_TGETC,
       "r[" + PA + "+m]=r[" + PCc + "+m][" + vKs + "(P,ins[3])][" + KI + "]");
    mkin(VOP_TADDK,
       std::string("local x=r[") + PCc + "+m][" + vKs + "(P,ins[3])] local w5=" + KI +
       " local s5=ins[5] " +
       "if s5==1 then x=x+w5 elseif s5==2 then x=x-w5 elseif s5==3 then x=x*w5 "
       "elseif s5==4 then x=x/w5 elseif s5==5 then x=x%w5 elseif s5==6 then x=x^w5 "
       "elseif s5==7 then x=w5-x elseif s5==8 then x=w5/x else x=w5^x end "
       "r[" + PA + "+m]=x");
    mkin(VOP_KARITH,
       "local x=r[" + PCc + "+m] local s5=ins[5]-1 local w5=" + vKs + "(P,ins[3]) local q1=s5-s5%6 "
       "if q1==0 then x=x+w5 elseif q1==6 then x=x-w5 elseif q1==12 then x=x*w5 elseif q1==18 then x=x/w5 elseif q1==24 then x=x%w5 else x=x^w5 end "
       "local m6=s5%6 "
       "if m6==0 then x=x+" + KI + " elseif m6==1 then x=x-" + KI + " elseif m6==2 then x=x*" + KI + " elseif m6==3 then x=x/" + KI + " elseif m6==4 then x=x%" + KI + " else x=x^" + KI + " end "
       "r[" + PA + "+m]=x");
    mkin(VOP_MVSETK,
       "r[" + PA + "+m][" + KI + "]=r[" + PBb + "+m]");
    mkin(VOP_RSUBK, RA + "=" + KI + "-" + RB);
    mkin(VOP_RDIVK, RA + "=" + KI + "/" + RB);
    mkin(VOP_RPOWK, RA + "=" + KI + "^" + RB);
    mkin(VOP_IFKLT, "if " + KI + "<" + RA + " then " + JRinlineHot + " end");
    mkin(VOP_IFKLE, "if " + KI + "<=" + RA + " then " + JRinlineHot + " end");
    mkin(VOP_IFKGT, "if " + KI + ">" + RA + " then " + JRinlineHot + " end");
    mkin(VOP_IFKGE, "if " + KI + ">=" + RA + " then " + JRinlineHot + " end");
    mkin(VOP_GETTK, RA + "=" + RB + "[" + KI + "][" + RC + "]");
    mkin(VOP_GETTRK, RA + "=" + RB + "[" + RC + "][" + KI + "]");
    mkin(VOP_SETTRK, RB + "[" + RC + "]=" + KI);
    mkin(VOP_NEWTAB_LIST,
       "local t={} for i=1,ins[3] do t[i]=r[ins[2]+i+m] end r[ins[2]+m]=t");
    mkin(VOP_LOAD2K,
       RA + "=" + KI + " r[ins[2]+1+m]=" + vKs + "(P,ins[3])");
    mkin(VOP_MOVE2,
       RA + "=" + RB + " r[ins[2]+1+m]=r[ins[3]+1+m]");
    mkin(VOP_MOVE3,
       "do " + RA + "=" + RB + " r[ins[2]+1+m]=r[ins[3]+1+m] r[ins[2]+2+m]=r[ins[3]+2+m] end");
    mkin(VOP_CONCAT2, RA + "=" + RB + ".." + RC);
    mkin(VOP_CONCAT3,
       RA + "=" + RB + "..r[ins[3]+1+m]..r[ins[3]+2+m]");
    mkin(VOP_CONCATK, RA + "=" + RB + ".." + KI);
    mkin(VOP_SETT_I, RB + "[ins[5]]=" + RA);
    mkin(VOP_FORPREP1, RA + "=" + RA + "-1 " + JRinline);
    mkin(VOP_FORLOOP1,
       RA + "=" + RA + "+1 if " + RA + "<=r[ins[2]+1+m] then r[ins[2]+3+m]=" +
       RA + " " + JRinlineHot + " end");
    mkin(VOP_FDIV,
       pickForm({RA + "=" + vFlr + "(" + RB + "/" + RC + ")",
                 "do " + RA + "=" + vFlr + "(" + RB + "/" + RC + ") end",
                 "local " + tmpN + "=" + vFlr + "(" + RB + "/" + RC + ") " + RA + "=" + tmpN}));
    auto freqOfOpid = [&](int opid) -> int {
        int cn = canonicalOf[(size_t)opid];
        if (cn < 0 || cn >= (int)b.opFreq.size()) return 0;
        return b.opFreq[(size_t)cn];
    };
    auto freqOrder = [&](std::vector<HotDef>& v) {
        std::stable_sort(v.begin(), v.end(),
            [&](const HotDef& a, const HotDef& c) {
                return freqOfOpid(a.opid) > freqOfOpid(c.opid);
            });
    };
    {


        if (!decoyHotBodies.empty()) {
            std::ofstream ddbg;
            if (std::getenv("EXF_MKDBG")) ddbg.open("/tmp/decoydbg.txt", std::ios::trunc);
            for (const auto& dhb : decoyHotBodies) {
                const int dcanon = dhb.first;
                if (dcanon < 0 || dcanon >= (int)b.opFreq.size() || b.opFreq[(size_t)dcanon] <= 0)
                    continue;
                std::string hc = repNames(hotFr(hoistIns(repSlots(
                    constStrip(dhb.second, dcanon), opSlots[(size_t)dcanon]))));
                if (ddbg.is_open())
                    ddbg << "canon=" << dcanon << " opid=" << b.opId[(size_t)dcanon]
                         << "\nRAW: " << dhb.second << "\nHOT: " << hc << "\n\n";
                hotDefs.push_back({b.opId[(size_t)dcanon], hc});
            }
        }
        freqOrder(hotDefs);
        const size_t kChainCap = 48;
        if (hotDefs.size() > kChainCap) hotDefs.resize(kChainCap);
    }
    std::vector<HotDef> hotDefsB;
    hotDefsB.reserve(hotDefs.size());
    for (const HotDef& h : hotDefs) {
        std::string bd = h.body;
        const std::string jrs = JRinline + " end";
        size_t jp = bd.rfind(" then " + jrs);
        if (bd.size() > jrs.size() + 7 && bd.compare(0, 3, "if ") == 0 &&
            jp != std::string::npos && jp + jrs.size() + 6 == bd.size() &&
            bd.find(" then ", 3) == jp) {
            std::string cond = bd.substr(3, jp - 3);
            bd = "if not(" + cond + ") then else " + JRinline + " end";
        } else {
            bd = "do " + bd + " end";
        }
        hotDefsB.push_back({h.opid, bd});
    }
    auto buildDisp = [&](const std::vector<HotDef>& hdefs, int dhvForce = -1) {
        std::string hd0;
        int dhv = dhvForce >= 0 ? dhvForce : (int)rng.range(9);


        std::vector<HotDef> hsrc;
        std::vector<HotDef> pre3;
        if (dhv >= 2 && hdefs.size() > 3 && !std::getenv("EXF_NOPRE3")) {


            std::vector<HotDef> orderedAll = hdefs;
            freqOrder(orderedAll);
            double totF = 0;
            for (const HotDef& h : hdefs) totF += (double)freqOfOpid(h.opid);
            double cum = 0;
            size_t take = 0;
            for (size_t x = 0; x < orderedAll.size() && x < 4; ++x) {
                cum += (double)freqOfOpid(orderedAll[x].opid);
                take = x + 1;
                if (totF > 0 && cum / totF >= 0.5) break;
            }
            if (totF > 0 && take >= 1 && cum / totF >= 0.5) {
                for (size_t x = 0; x < take; ++x) pre3.push_back(orderedAll[x]);
                for (const HotDef& h : hdefs) {
                    bool taken = false;
                    for (const HotDef& p3 : pre3) if (p3.opid == h.opid) { taken = true; break; }
                    if (!taken) hsrc.push_back(h);
                }
            } else {
                hsrc = hdefs;
            }
        } else {
            hsrc = hdefs;
        }
        if (dhv == 0 || hdefs.empty()) {
            std::vector<HotDef> ordered = hdefs;
            freqOrder(ordered);
            for (size_t x = 2; x < ordered.size(); ++x)
                if (rng.chance(0.06)) std::swap(ordered[x - 1], ordered[x]);
            int cform = (int)rng.range(3);
            for (size_t hi = 0; hi < ordered.size(); ++hi) {
                if (hi == 0) hd0 += "if ";
                else hd0 += "elseif ";
                if (cform == 0) hd0 += "t==" + std::to_string(ordered[hi].opid);
                else if (cform == 1) hd0 += std::to_string(ordered[hi].opid) + "==t";
                else hd0 += "(t==" + std::to_string(ordered[hi].opid) + ")";
                hd0 += " then " + ordered[hi].body + "\n";
            }
            if (hd0.empty()) hd0 = "if t==-1 then\n";
            hd0 += "else pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 1) {
            int mn = hdefs[0].opid, mx = mn;
            for (const auto& h : hdefs) {
                if (h.opid < mn) mn = h.opid;
                if (h.opid > mx) mx = h.opid;
            }
            std::vector<std::string> slots((size_t)(mx - mn + 1));
            std::vector<bool> used((size_t)(mx - mn + 1), false);
            for (const auto& h : hdefs) {
                slots[(size_t)(h.opid - mn)] = h.body;
                used[(size_t)(h.opid - mn)] = true;
            }
            std::vector<size_t> ord1;
            for (size_t si2 = 0; si2 < slots.size(); ++si2)
                if (used[si2]) ord1.push_back(si2);
            std::stable_sort(ord1.begin(), ord1.end(),
                [&](size_t a, size_t c) {
                    return freqOfOpid(mn + (int)a) > freqOfOpid(mn + (int)c);
                });
            for (size_t x = 2; x < ord1.size(); ++x)
                if (rng.chance(0.05)) std::swap(ord1[x - 1], ord1[x]);
            bool first = true;
            for (size_t si2 : ord1) {
                hd0 += first ? "if t9==" : "elseif t9==";
                hd0 += std::to_string(si2) + " then " + slots[si2] + "\n";
                first = false;
            }
            hd0 += "else pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
            hd0 = "do local t9=t-" + std::to_string(mn) + " " + hd0 + " end";
        } else if (dhv == 2) {
            hd0 = "local q7f=false ";
            std::vector<HotDef> hd = hsrc;
            std::sort(hd.begin(), hd.end(), [](const HotDef& a, const HotDef& c) { return a.opid < c.opid; });
            size_t gi2 = 0;
            bool outerFirst = true;
            while (gi2 < hd.size()) {
                size_t take = 5 + (size_t)rng.range(4);
                if (gi2 + take > hd.size()) take = hd.size() - gi2;
                int lo = hd[gi2].opid, hi2 = hd[gi2 + take - 1].opid;
                std::string blk;
                bool f2 = true;
                for (size_t z = 0; z < take; ++z) {
                    blk += f2 ? "if t==" : "elseif t==";
                    blk += std::to_string(hd[gi2 + z].opid) + " then " + hd[gi2 + z].body + "\n";
                    f2 = false;
                }
                blk += "else q7f=1 end ";
                hd0 += (outerFirst ? "if t>=" : "elseif t>=") + std::to_string(lo) +
                       " and t<=" + std::to_string(hi2) + " then " + blk;
                outerFirst = false;
                gi2 += take;
            }
            hd0 += "else q7f=1 end if q7f then q7f=false pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 3) {
            std::vector<HotDef> hd = hsrc;
            std::sort(hd.begin(), hd.end(), [](const HotDef& a, const HotDef& c) { return a.opid < c.opid; });
            const int cform3 = (int)rng.range(3);
            auto eqCmp3 = [&](const std::string& tv, int oid) -> std::string {
                if (cform3 == 0) return tv + "==" + std::to_string(oid);
                if (cform3 == 1) return std::to_string(oid) + "==" + tv;
                return "(" + tv + "==" + std::to_string(oid) + ")";
            };
            const int cformB3 = (int)rng.range(3);
            auto leCmp3 = [&](const std::string& tv, int oid) -> std::string {
                if (cformB3 == 0) return tv + "<=" + std::to_string(oid);
                if (cformB3 == 1) return std::to_string(oid) + ">=" + tv;
                return "(" + tv + "<=" + std::to_string(oid) + ")";
            };
            std::function<std::string(size_t, size_t)> rec2 =
                [&](size_t lo, size_t hi) -> std::string {
                const std::string fb = "else q7f=1 end";
                if (hi - lo == 1) {
                    return "if " + eqCmp3("t", hd[lo].opid) + " then " + hd[lo].body + "\n" + fb;
                }
                if (hi - lo == 2) {
                    return "if " + eqCmp3("t", hd[lo].opid) + " then " + hd[lo].body +
                           "\nelseif " + eqCmp3("t", hd[lo + 1].opid) + " then " + hd[lo + 1].body + "\n" + fb;
                }
                size_t mid = lo + (hi - lo) / 2;
                return "if " + leCmp3("t", hd[mid - 1].opid) + " then " + rec2(lo, mid) + " else " + rec2(mid, hi) + " end\n";
            };
            hd0 = "local q7f=false " + rec2(0, hd.size()) +
                  " if q7f then q7f=false pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 4) {
            std::vector<HotDef> hd = hsrc;
            freqOrder(hd);
            for (size_t x = 2; x < hd.size(); ++x)
                if (rng.chance(0.08)) std::swap(hd[x - 1], hd[x]);
            int form4 = (int)rng.range(3);
            bool first5 = true;
            for (const HotDef& h : hd) {
                hd0 += first5 ? "if " : "elseif ";
                if (form4 == 0) hd0 += "t-" + std::to_string(h.opid) + "==0";
                else if (form4 == 1) hd0 += std::to_string(h.opid) + "-t==0";
                else hd0 += "t==" + std::to_string(h.opid);
                hd0 += " then " + h.body + "\n";
                first5 = false;
            }
            if (first5) hd0 = "if t==-1 then\n";
            hd0 += "else pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 5) {
            hd0 = "local q7f=false ";
            const int nb = 5 + (int)rng.range(3);
            std::vector<std::vector<HotDef>> bk((size_t)nb);
            for (const HotDef& h : hsrc)
                bk[(size_t)((h.opid % nb + nb) % nb)].push_back(h);
            for (int bi0 = 0; bi0 < nb; ++bi0) {
                freqOrder(bk[(size_t)bi0]);
                for (size_t x = 1; x < bk[(size_t)bi0].size(); ++x)
                    if (rng.chance(0.06)) std::swap(bk[(size_t)bi0][x - 1], bk[(size_t)bi0][x]);
            }
            bool firstB5 = true;
            for (int bi5 = 0; bi5 < nb; ++bi5) {
                if (bk[(size_t)bi5].empty()) continue;
                hd0 += firstB5 ? "if t%" : "elseif t%";
                hd0 += std::to_string(nb) + "==" + std::to_string(bi5) + " then ";
                bool firstC5 = true;
                for (const HotDef& h : bk[(size_t)bi5]) {
                    hd0 += firstC5 ? "if t==" : "elseif t==";
                    hd0 += std::to_string(h.opid) + " then " + h.body + "\n";
                    firstC5 = false;
                }
                hd0 += "else q7f=1 end";
                firstB5 = false;
            }
            if (firstB5) hd0 = "if t==-1 then\n";
            hd0 += "else q7f=1 end if q7f then q7f=false pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 6) {
            hd0 = "local q7f=false ";
            std::vector<HotDef> hd = hsrc;
            std::sort(hd.begin(), hd.end(), [](const HotDef& a, const HotDef& c) { return a.opid < c.opid; });
            int span = 9 + (int)rng.range(10);
            size_t gi3 = 0;
            bool firstR = true;
            while (gi3 < hd.size()) {
                size_t gj = gi3;
                while (gj < hd.size() && hd[gj].opid < hd[gi3].opid + span) ++gj;
                int lo = hd[gi3].opid, hi2 = hd[gj - 1].opid;
                std::string blk;
                bool f3 = true;
                for (size_t z = gi3; z < gj; ++z) {
                    blk += f3 ? "if t==" : "elseif t==";
                    blk += std::to_string(hd[z].opid) + " then " + hd[z].body + "\n";
                    f3 = false;
                }
                blk += "else q7f=1 end ";
                int form6 = (int)rng.range(3);
                if (form6 == 0)
                    hd0 += (firstR ? "if t>=" : "elseif t>=") + std::to_string(lo) +
                           " and t<=" + std::to_string(hi2) + " then " + blk;
                else if (form6 == 1)
                    hd0 += (firstR ? "if " : "elseif ") + std::to_string(lo) +
                           "<=t and t<=" + std::to_string(hi2) + " then " + blk;
                else
                    hd0 += (firstR ? "if t>=" : "elseif t>=") + std::to_string(lo) +
                           " and t<" + std::to_string(hi2 + 1) + " then " + blk;
                firstR = false;
                gi3 = gj;
            }
            if (hd0.empty()) hd0 = "if t==-1 then\n";
            hd0 += "else q7f=1 end if q7f then q7f=false pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else if (dhv == 7) {
            const int MOD7 = 16777216;
            const int half7 = MOD7 / 2 - 1;
            int A7 = (int)(1 + 2 * rng.range((std::uint64_t)half7));
            int B7 = (int)rng.range((std::uint64_t)MOD7);
            int nb7 = 4 + (int)rng.range(4);
            std::vector<int> C7((size_t)nb7), D7((size_t)nb7);
            for (int bi = 0; bi < nb7; ++bi) {
                C7[(size_t)bi] = (int)(1 + 2 * rng.range((std::uint64_t)half7));
                D7[(size_t)bi] = (int)rng.range((std::uint64_t)MOD7);
            }
            struct BkEnt7 { int t2; int real; std::string body; };
            std::vector<std::vector<BkEnt7>> bk7((size_t)nb7);
            for (const HotDef& h : hsrc) {
                long long u1 = ((long long)h.opid * (long long)A7 + (long long)B7) % MOD7;
                int bkt = (int)(u1 % nb7);
                long long u2 = (u1 * (long long)C7[(size_t)bkt] + (long long)D7[(size_t)bkt]) % MOD7;
                bk7[(size_t)bkt].push_back({(int)u2, h.opid, h.body});
            }
            hd0 = "do local u=(t*" + std::to_string(A7) + "+" + std::to_string(B7) + ")%" +
                  std::to_string(MOD7) + " ";
            bool f7 = true;
            for (int bi = 0; bi < nb7; ++bi) {
                if (bk7[(size_t)bi].empty()) continue;
                hd0 += f7 ? "if u%" : "elseif u%";
                hd0 += std::to_string(nb7) + "==" + std::to_string(bi) + " then ";
                hd0 += "u=(u*" + std::to_string(C7[(size_t)bi]) + "+" + std::to_string(D7[(size_t)bi]) +
                       ")%" + std::to_string(MOD7) + " ";
                std::vector<BkEnt7> inner = bk7[(size_t)bi];
                if (rng.chance(0.7)) {
                    std::stable_sort(inner.begin(), inner.end(),
                        [&](const BkEnt7& a, const BkEnt7& c) {
                            return freqOfOpid(a.real) > freqOfOpid(c.real);
                        });
                    for (size_t x = 1; x < inner.size(); ++x)
                        if (rng.chance(0.2)) std::swap(inner[x - 1], inner[x]);
                }
                bool f7i = true;
                for (const BkEnt7& h : inner) {
                    hd0 += f7i ? "if u==" : "elseif u==";
                    hd0 += std::to_string(h.t2) + " then " + h.body + "\n";
                    f7i = false;
                }
                hd0 += "else q7f=1 end";
                f7 = false;
            }
            if (f7) hd0 = "if t==-1 then\n";
            hd0 += "else q7f=1 end end if q7f then q7f=false pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
            hd0 = "local q7f=false " + hd0;
        } else if (dhv == 8) {
            std::vector<HotDef> hd = hsrc;
            freqOrder(hd);
            for (size_t x = 1; x < hd.size(); ++x)
                if (rng.chance(0.25)) std::swap(hd[x - 1], hd[x]);
            int A8 = (int)(1 + 2 * rng.range(498));
            int B8 = (int)rng.range(1000000);
            std::vector<long long> E8;
            E8.reserve(hd.size());
            for (const HotDef& h : hd)
                E8.push_back((long long)h.opid * (long long)A8 + (long long)B8);
            const std::string fl8 = N();
            hd0 = "local " + fl8 + "=false local u=t*" + std::to_string(A8) + "+" +
                  std::to_string(B8) + " ";
            for (size_t k = 0; k < hd.size(); ++k) {
                long long dl = E8[k] - (k ? E8[k - 1] : 0);
                hd0 += "u=u";
                if (dl >= 0) hd0 += "-" + std::to_string(dl);
                else hd0 += "+" + std::to_string(-dl);
                hd0 += " if u==0 then " + fl8 + "=true " + hd[k].body + "\n";
                if (k + 1 < hd.size()) hd0 += "else ";
            }
            if (!hd.empty()) {
                for (size_t k = 0; k + 1 < hd.size(); ++k) hd0 += " end";
                hd0 += " end ";
            }
            hd0 += "if not " + fl8 + " then pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        } else {
            std::vector<HotDef> hd = hsrc;
            for (size_t x = hd.size() - 1; x > 0; --x) {
                size_t j = (size_t)rng.range(x + 1);
                std::swap(hd[x], hd[j]);
            }
            bool first5 = true;
            for (const HotDef& h : hd) {
                int form5 = (int)rng.range(3);
                hd0 += first5 ? "if " : "elseif ";
                if (form5 == 0) hd0 += "t-" + std::to_string(h.opid) + "==0";
                else if (form5 == 1) hd0 += std::to_string(h.opid) + "-t==0";
                else hd0 += "t==" + std::to_string(h.opid);
                hd0 += " then " + h.body + "\n";
                first5 = false;
            }
            if (first5) hd0 = "if t==-1 then\n";
            hd0 += "else pc,va,vo,jc,halt,fr=@FBQ@(P,st,uv,r,m,ins,pc,va,vo,jc,halt,fr) end";
        }
        if (!pre3.empty()) {
            std::string pf;
            bool firstP = true;
            for (const HotDef& h : pre3) {
                pf += firstP ? "if t==" : "elseif t==";
                pf += std::to_string(h.opid) + " then " + h.body + "\n";
                firstP = false;
            }
            hd0 = pf + "else " + hd0 + " end";
        }
        return hd0;
    };
    auto pickDhvTrio = [&](const std::vector<HotDef>& hdefs) -> std::array<int, 3> {
        double score[9];
        for (int v = 0; v < 9; ++v) score[v] = 1.0;
        const int n = (int)hdefs.size();
        double tot = 0;
        for (const HotDef& h : hdefs) tot += (double)freqOfOpid(h.opid);
        if (n > 1 && tot > 0) {
            std::vector<std::pair<int, double>> fr(n);
            for (int i = 0; i < n; ++i)
                fr[i] = {hdefs[i].opid, (double)freqOfOpid(hdefs[i].opid)};
            std::sort(fr.begin(), fr.end(),
                [](const std::pair<int, double>& a, const std::pair<int, double>& c) {
                    return a.second > c.second;
                });
            double chainFreq = 0;
            for (int i = 0; i < n; ++i)
                chainFreq += (fr[i].second / tot) * (double)(i + 1);
            score[0] = chainFreq;
            score[1] = chainFreq + 0.25;
            score[4] = chainFreq * 1.12 + 0.2;
            score[8] = chainFreq * 2.0;
            score[7] = chainFreq * 1.3 + 0.8;
            double lg = 1.0;
            {
                int bn = n;
                while (bn > 1) { bn = (bn + 1) / 2; lg += 1.0; }
            }
            score[3] = lg;
            std::vector<HotDef> hd = hdefs;
            std::sort(hd.begin(), hd.end(),
                [](const HotDef& a, const HotDef& c) { return a.opid < c.opid; });
            for (int blk = 0; blk < 2; ++blk) {
                const int bs = blk == 0 ? 6 : 12;
                double cost = 0;
                int gi = 0;
                while (gi < n) {
                    int take = bs;
                    if (gi + take > n) take = n - gi;
                    for (int z = 0; z < take; ++z) {
                        double qz = (double)freqOfOpid(hd[(size_t)(gi + z)].opid) / tot;
                        cost += qz * (double)(z + 2);
                    }
                    gi += take;
                }
                score[blk == 0 ? 2 : 6] = cost;
            }
            {
                const int nb = 6;
                double cost = 0;
                int bi = 0;
                for (int bkt = 0; bkt < nb && bi < n; ++bkt) {
                    bool any = false;
                    for (int i = 0; i < n; ++i)
                        if (((hdefs[i].opid % nb) + nb) % nb == bkt) { any = true; break; }
                    if (!any) continue;
                    ++bi;
                    for (int i = 0; i < n; ++i)
                        if (((hdefs[i].opid % nb) + nb) % nb == bkt)
                            cost += ((double)freqOfOpid(hdefs[i].opid) / tot) * (double)(bi + 1);
                }
                score[5] = cost * 1.1;
            }
        }
        static const double emp[9] = {1.235, 1.230, 1.105, 1.000, 1.292, 1.131, 1.153, 1.184, 1.526};
        for (int v = 0; v < 9; ++v)
            score[v] *= emp[v];
        for (int v = 0; v < 9; ++v)
            score[v] *= 0.94 + 0.12 * ((double)rng.range(1000) / 1000.0);
        int order[9];
        for (int v = 0; v < 9; ++v) order[v] = v;
        for (int i = 1; i < 9; ++i) {
            int kd = order[i];
            double ks = score[kd];
            int j = i - 1;
            while (j >= 0 && score[order[j]] > ks) { order[j + 1] = order[j]; --j; }
            order[j + 1] = kd;
        }
        if (n > 8) return {3, 3, 2};
        return {order[0], order[1], order[2]};
    };
    std::array<int, 3> trio = pickDhvTrio(hotDefs);
    int dhvSel = trio[0];
    int dhvB = trio[1];
    int dhvC = trio[2];
    if (std::getenv("EXF_DHV")) {
        int f = std::atoi(std::getenv("EXF_DHV"));
        dhvSel = dhvB = dhvC = f;
    }
    {
        auto isPairKOp = [](int canon) -> bool {
            switch (canon) {
                case VOP_ADDK: case VOP_SUBK: case VOP_MULK:
                case VOP_GETT_K: case VOP_LOADK:
                    return true;
            }
            return false;
        };
        auto pairSrc = [&](int canon) -> std::string {
            switch (canon) {
                case VOP_MOVE: return RA + "=" + RB;
                case VOP_ADD: return RA + "=" + RB + "+" + RC;
                case VOP_SUB: return RA + "=" + RB + "-" + RC;
                case VOP_MUL: return RA + "=" + RB + "*" + RC;
                case VOP_DIV: return RA + "=" + RB + "/" + RC;
                case VOP_MOD: return RA + "=" + RB + "%" + RC;
                case VOP_GETT: return RA + "=" + RB + "[" + RC + "]";
                case VOP_SETT: return RB + "[" + RC + "]=" + RA;
                case VOP_NOT: return RA + "=not " + RB;
                case VOP_UNM: return RA + "=-" + RB;
                case VOP_LEN: return RA + "=#" + RB;
                case VOP_ADDK: return RA + "=" + RB + "+" + KI;
                case VOP_SUBK: return RA + "=" + RB + "-" + KI;
                case VOP_MULK: return RA + "=" + RB + "*" + KI;
                case VOP_DIVK: return RA + "=" + RB + "/" + KI;
                case VOP_MODK: return RA + "=" + RB + "%" + KI;
                case VOP_POWK: return RA + "=" + RB + "^" + KI;
                case VOP_RSUBK: return RA + "=" + KI + "-" + RB;
                case VOP_RDIVK: return RA + "=" + KI + "/" + RB;
                case VOP_RPOWK: return RA + "=" + KI + "^" + RB;
                case VOP_GETT_K: return RA + "=" + RB + "[" + KI + "]";
                case VOP_ADDI: return RA + "=" + RB + "+" + KI;
                case VOP_SUBI: return RA + "=" + RB + "-" + KI;
                case VOP_MULI: return RA + "=" + RB + "*" + KI;
                case VOP_DIVI: return RA + "=" + RB + "/" + KI;
                case VOP_LOADK: return RA + "=" + KI;
            }
            return "";
        };
        const std::array<int, 5> slotA = {2, 3, 4, 5, 6};
        const std::array<int, 5> slotB = {9, 10, 11, 5, 12};        const std::array<int, 5> slotC = {14, 15, 16, 5, 17};
        for (size_t pk2 = 0; pk2 < b.pairShapes.size(); ++pk2) {
            const int canonA = b.pairOps[(size_t)(2 * pk2)];
            const int canonB = b.pairOps[(size_t)(2 * pk2 + 1)];
            const int pairCanon = VOP_PAIR0 + (int)pk2;
            const int pairOpid = b.opId[(size_t)pairCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            if (srcA.empty() || srcB.empty()) continue;
            std::string preB = constStrip(srcB, canonB);
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(preB, slotB);
            const std::string combined = bodyA + " " + bodyB;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({pairOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({pairOpid, hot});
        }
        for (size_t tk2 = 0; tk2 < b.tripShapes.size(); ++tk2) {
            const int canonA = b.tripOps[(size_t)(3 * tk2)];
            const int canonB = b.tripOps[(size_t)(3 * tk2 + 1)];
            const int canonC = b.tripOps[(size_t)(3 * tk2 + 2)];
            const int tripCanon = VOP_TRIP0 + (int)tk2;
            const int tripOpid = b.opId[(size_t)tripCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            if (srcA.empty() || srcB.empty() || srcC.empty()) continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            const std::string combined = bodyA + " " + bodyB + " " + bodyC;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({tripOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({tripOpid, hot});
        }
        const std::array<int, 5> slotD = {18, 19, 20, 5, 21};
        const std::array<int, 5> slotE = {22, 23, 24, 5, 25};
        const std::array<int, 5> slotF = {26, 27, 28, 5, 29};
        for (size_t qk2 = 0; qk2 < b.quadK.size(); ++qk2) {
            const int canonA = b.quadOps[(size_t)(4 * qk2)];
            const int canonB = b.quadOps[(size_t)(4 * qk2 + 1)];
            const int canonC = b.quadOps[(size_t)(4 * qk2 + 2)];
            const int canonD = b.quadOps[(size_t)(4 * qk2 + 3)];
            const int quadCanon = VOP_QUAD0 + (int)qk2;
            const int quadOpid = b.opId[(size_t)quadCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty()) continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            const std::string combined = bodyA + " " + bodyB + " " + bodyC + " " + bodyD;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({quadOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({quadOpid, hot});
        }
        for (size_t pk5 = 0; pk5 < b.pentaK.size(); ++pk5) {
            const int canonA = b.pentaOps[(size_t)(5 * pk5)];
            const int canonB = b.pentaOps[(size_t)(5 * pk5 + 1)];
            const int canonC = b.pentaOps[(size_t)(5 * pk5 + 2)];
            const int canonD = b.pentaOps[(size_t)(5 * pk5 + 3)];
            const int canonE = b.pentaOps[(size_t)(5 * pk5 + 4)];
            const int pentaCanon = VOP_PENTA0 + (int)pk5;
            const int pentaOpid = b.opId[(size_t)pentaCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            std::string srcE = pairSrc(canonE);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty() || srcE.empty())
                continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            std::string bodyE = repSlots(constStrip(srcE, canonE), slotE);
            const std::string combined =
                bodyA + " " + bodyB + " " + bodyC + " " + bodyD + " " + bodyE;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({pentaOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({pentaOpid, hot});
        }
        for (size_t hk2 = 0; hk2 < b.hexaK.size(); ++hk2) {
            const int canonA = b.hexaOps[(size_t)(6 * hk2)];
            const int canonB = b.hexaOps[(size_t)(6 * hk2 + 1)];
            const int canonC = b.hexaOps[(size_t)(6 * hk2 + 2)];
            const int canonD = b.hexaOps[(size_t)(6 * hk2 + 3)];
            const int canonE = b.hexaOps[(size_t)(6 * hk2 + 4)];
            const int canonF = b.hexaOps[(size_t)(6 * hk2 + 5)];
            const int hexaCanon = VOP_HEXAN + (int)hk2;
            const int hexaOpid = b.opId[(size_t)hexaCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            std::string srcE = pairSrc(canonE);
            std::string srcF = pairSrc(canonF);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty() ||
                srcE.empty() || srcF.empty())
                continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            std::string bodyE = repSlots(constStrip(srcE, canonE), slotE);
            std::string bodyF = repSlots(constStrip(srcF, canonF), slotF);
            const std::string combined =
                bodyA + " " + bodyB + " " + bodyC + " " + bodyD + " " + bodyE + " " + bodyF;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({hexaOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({hexaOpid, hot});
        }
        const std::array<int, 5> slotH = {30, 31, 32, 5, 33};
        for (size_t sk2 = 0; sk2 < b.septaK.size(); ++sk2) {
            const int canonA = b.septaOps[(size_t)(7 * sk2)];
            const int canonB = b.septaOps[(size_t)(7 * sk2 + 1)];
            const int canonC = b.septaOps[(size_t)(7 * sk2 + 2)];
            const int canonD = b.septaOps[(size_t)(7 * sk2 + 3)];
            const int canonE = b.septaOps[(size_t)(7 * sk2 + 4)];
            const int canonF = b.septaOps[(size_t)(7 * sk2 + 5)];
            const int canonG = b.septaOps[(size_t)(7 * sk2 + 6)];
            const int septaCanon = VOP_SEPTAN + (int)sk2;
            const int septaOpid = b.opId[(size_t)septaCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            std::string srcE = pairSrc(canonE);
            std::string srcF = pairSrc(canonF);
            std::string srcG = pairSrc(canonG);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty() ||
                srcE.empty() || srcF.empty() || srcG.empty())
                continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            std::string bodyE = repSlots(constStrip(srcE, canonE), slotE);
            std::string bodyF = repSlots(constStrip(srcF, canonF), slotF);
            std::string bodyG = repSlots(constStrip(srcG, canonG), slotH);
            const std::string combined = bodyA + " " + bodyB + " " + bodyC + " " + bodyD +
                                         " " + bodyE + " " + bodyF + " " + bodyG;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({septaOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({septaOpid, hot});
        }
        const std::array<int, 5> slotI = {34, 35, 36, 5, 37};
        for (size_t ok2 = 0; ok2 < b.octaK.size(); ++ok2) {
            const int canonA = b.octaOps[(size_t)(8 * ok2)];
            const int canonB = b.octaOps[(size_t)(8 * ok2 + 1)];
            const int canonC = b.octaOps[(size_t)(8 * ok2 + 2)];
            const int canonD = b.octaOps[(size_t)(8 * ok2 + 3)];
            const int canonE = b.octaOps[(size_t)(8 * ok2 + 4)];
            const int canonF = b.octaOps[(size_t)(8 * ok2 + 5)];
            const int canonG = b.octaOps[(size_t)(8 * ok2 + 6)];
            const int canonH = b.octaOps[(size_t)(8 * ok2 + 7)];
            const int octaCanon = VOP_OCTAN + (int)ok2;
            const int octaOpid = b.opId[(size_t)octaCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            std::string srcE = pairSrc(canonE);
            std::string srcF = pairSrc(canonF);
            std::string srcG = pairSrc(canonG);
            std::string srcH = pairSrc(canonH);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty() ||
                srcE.empty() || srcF.empty() || srcG.empty() || srcH.empty())
                continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            std::string bodyE = repSlots(constStrip(srcE, canonE), slotE);
            std::string bodyF = repSlots(constStrip(srcF, canonF), slotF);
            std::string bodyG = repSlots(constStrip(srcG, canonG), slotH);
            std::string bodyH = repSlots(constStrip(srcH, canonH), slotI);
            const std::string combined = bodyA + " " + bodyB + " " + bodyC + " " + bodyD +
                                         " " + bodyE + " " + bodyF + " " + bodyG + " " + bodyH;
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({octaOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({octaOpid, hot});
        }
        const std::array<int, 5> slotJ = {38, 39, 40, 5, 41};
        for (size_t nk2 = 0; nk2 < b.nonaK.size(); ++nk2) {
            const int canonA = b.nonaOps[(size_t)(9 * nk2)];
            const int canonB = b.nonaOps[(size_t)(9 * nk2 + 1)];
            const int canonC = b.nonaOps[(size_t)(9 * nk2 + 2)];
            const int canonD = b.nonaOps[(size_t)(9 * nk2 + 3)];
            const int canonE = b.nonaOps[(size_t)(9 * nk2 + 4)];
            const int canonF = b.nonaOps[(size_t)(9 * nk2 + 5)];
            const int canonG = b.nonaOps[(size_t)(9 * nk2 + 6)];
            const int canonH = b.nonaOps[(size_t)(9 * nk2 + 7)];
            const int canonI = b.nonaOps[(size_t)(9 * nk2 + 8)];
            const int nonaCanon = VOP_NONAN + (int)nk2;
            const int nonaOpid = b.opId[(size_t)nonaCanon];
            std::string srcA = pairSrc(canonA);
            std::string srcB = pairSrc(canonB);
            std::string srcC = pairSrc(canonC);
            std::string srcD = pairSrc(canonD);
            std::string srcE = pairSrc(canonE);
            std::string srcF = pairSrc(canonF);
            std::string srcG = pairSrc(canonG);
            std::string srcH = pairSrc(canonH);
            std::string srcI = pairSrc(canonI);
            if (srcA.empty() || srcB.empty() || srcC.empty() || srcD.empty() ||
                srcE.empty() || srcF.empty() || srcG.empty() || srcH.empty() ||
                srcI.empty())
                continue;
            std::string bodyA = repSlots(constStrip(srcA, canonA), slotA);
            std::string bodyB = repSlots(constStrip(srcB, canonB), slotB);
            std::string bodyC = repSlots(constStrip(srcC, canonC), slotC);
            std::string bodyD = repSlots(constStrip(srcD, canonD), slotD);
            std::string bodyE = repSlots(constStrip(srcE, canonE), slotE);
            std::string bodyF = repSlots(constStrip(srcF, canonF), slotF);
            std::string bodyG = repSlots(constStrip(srcG, canonG), slotH);
            std::string bodyH = repSlots(constStrip(srcH, canonH), slotI);
            std::string bodyI = repSlots(constStrip(srcI, canonI), slotJ);
            const std::string combined = bodyA + " " + bodyB + " " + bodyC + " " + bodyD +
                                         " " + bodyE + " " + bodyF + " " + bodyG + " " + bodyH +
                                         " " + bodyI;
            if (std::getenv("EXF_WINDBG")) {
                auto traceOf = [](const std::string& body, const char* tag) -> std::string {
                    std::string regs;
                    size_t q = 0;
                    while ((q = body.find("+m]", q)) != std::string::npos) {
                        size_t st = body.rfind("ins[", q);
                        if (st == std::string::npos || body.compare(st, 4, "ins[") != 0) { ++q; continue; }
                        size_t en = body.find(']', st);
                        regs += (regs.empty() ? "" : ",") + body.substr(st + 4, en - st - 4);
                        q = en;
                    }
                    if (regs.empty()) return "";
                    std::string t2 = "print(\"WIN " + std::string(tag) + " \".." + regs + ") ";
                    std::string ex;
                    for (size_t z = 0; z < regs.size();) {
                        size_t cm = regs.find(',', z);
                        std::string one = regs.substr(z, cm == std::string::npos ? std::string::npos : cm - z);
                        ex += (ex.empty() ? "" : "..\",\"..") + std::string("r[ins[") + one + "]+m]";
                        if (cm == std::string::npos) break;
                        z = cm + 1;
                    }
                    (void)t2;
                    return "print(\"WIN " + std::string(tag) + "\"," + ex + ") ";
                };
                std::string trA = traceOf(bodyA, "A"), trB = traceOf(bodyB, "B"), trC = traceOf(bodyC, "C"),
                            trD = traceOf(bodyD, "D"), trE = traceOf(bodyE, "E"), trF = traceOf(bodyF, "F"),
                            trG = traceOf(bodyG, "G"), trH = traceOf(bodyH, "H"), trI = traceOf(bodyI, "I");
                std::string combined2 = trA + bodyA + " " + trB + bodyB + " " + trC + bodyC + " " +
                                        trD + bodyD + " " + trE + bodyE + " " + trF + bodyF + " " +
                                        trG + bodyG + " " + trH + bodyH + " " + trI + bodyI;
                std::string cold2 = "function(fr,r,m,ins,pc) local P=fr.P " + combined2 +
                                    " return pc end";
                cold2 = repNames(cold2);
                defs.push_back({nonaOpid, cold2});
                static std::ofstream wf("/tmp/windbg.txt", std::ios::app);
                wf << "NONA" << nk2 << " TRACED\n";
                continue;
            }
            std::string cold = "function(fr,r,m,ins,pc) local P=fr.P " + combined +
                               " return pc end";
            cold = repNames(cold);
            defs.push_back({nonaOpid, cold});
            std::string hot = repNames(hotFr(hoistIns(combined)));
            hotDefs.push_back({nonaOpid, hot});
        }
    }

    double m1 = tick2();
    if (std::getenv("EXF_HOTPRE")) {
        std::ofstream hp2("/tmp/hotpre.txt");
        hp2 << buildDisp(hotDefs, dhvSel);
    }
    std::string hotdisp = renameIdents(buildDisp(hotDefs, dhvSel));
    std::string hotdisp2 = renameIdents(buildDisp(hotDefsB, dhvB));
    {
        auto fbqFix = [&](std::string& t) {
            size_t qp = 0;
            while ((qp = t.find("@FBQ@", qp)) != std::string::npos) {
                t.replace(qp, 5, vFbq);
                qp += vFbq.size();
            }
        };
        fbqFix(hotdisp);
        fbqFix(hotdisp2);
    }
    {
        const std::string g1 = "function(fr,r,m,ins,pc) local P=fr.P r[ins[2]+m]=r[ins[3]+m][" +
                               vKs + "(P,ins[6])] local x=r[ins[2]+m] if not x then r[ins[2]+m]=P end return pc end";
        const std::string g2 = "function(fr,r,m,ins,pc) local t={} local w=0 for i=ins[3],ins[4] do w=w+1 t[w]=r[i+m] end r[ins[2]+m]=" +
                               vCat + "(t) return pc end";
        const std::string g3 = "function(fr,r,m,ins,pc) local P=fr.P if ins[5]>0 then r[ins[2]+m]=#r[ins[3]+m] else r[ins[2]+m]=" +
                               vEnv + "[" + vKs + "(P,ins[6])] end return pc end";
        defs.push_back({913, g1});
        defs.push_back({929, g2});
        defs.push_back({947, g3});
        const std::string g4 = "function(fr,r,m,ins,pc) r[ins[2]+m]=" + vCat + "({r[ins[3]+m],r[ins[4]+m]}) return pc end";
        const std::string g5 = "function(fr,r,m,ins,pc) local P=fr.P r[ins[2]+m]=(ins[5]>0) and #r[ins[3]+m] or " + vEnv + "[" + vKs + "(P,ins[6])] return pc end";
        const std::string g6 = "function(fr,r,m,ins,pc) local P=fr.P r[ins[2]+m]=" + vCat + "({r[ins[3]+m],r[ins[3]+m]}).." + vKs + "(P,ins[6]) return pc end";
        defs.push_back({961, g4});
        defs.push_back({977, g5});
        defs.push_back({997, g6});
    }

    struct VDef { int opid; std::vector<std::string> bodies; };
    std::vector<VDef> vdefs;
    {
        auto addVariant = [&](int canon, bool withP, bool isHalt, const std::string& body) {
            int opid = b.opId[canon];
            std::vector<HDef> tmp;
            mkInto(tmp, canon, withP, isHalt, body);
            for (VDef& vd : vdefs) {
                if (vd.opid == opid) {
                    vd.bodies.push_back(tmp[0].code);
                    return;
                }
            }
            std::string base;
            for (const HDef& d : defs) {
                if (d.opid == opid) { base = d.code; break; }
            }
            vdefs.push_back({opid, {base, tmp[0].code}});
        };
        addVariant(VOP_GETGLOBAL, true, false,
           "local " + tmpN + "=" + vGnv + "(" + KI + ",fr.st) " + RA + "=" + tmpN);
        addVariant(VOP_GETGLOBAL, true, false,
           "local " + tmpN + "=fr.st.gm local w8=" + tmpN + " and " + tmpN + "[" + KI +
           "] or nil if w8~=nil then " + RA + "=w8[1] else " + RA + "=" + vGnv + "(" + KI + ",fr.st) end");


        if (std::getenv("EXF_NOVAR") == nullptr) {
            const std::string vA = N(), vB = N();
            auto maybeVariants = [&](int canon, bool withP, bool isHalt,
                                     const std::vector<std::string>& pool,
                                     double pOn) {
                if (!rng.chance(pOn)) return;
                int n = 1 + (int)rng.range(2);
                if (n > (int)pool.size()) n = (int)pool.size();
                for (int q = 0; q < n; ++q)
                    addVariant(canon, withP, isHalt, pool[(size_t)q]);
            };
            const std::string kExpr = "P.k[ins[6]]";
            maybeVariants(VOP_MOVE, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + vA + " " + RA + "=" + vB}, 0.7);
            maybeVariants(VOP_LOADNIL, false, false,
                {"local " + vA + "=nil " + RA + "=" + vA}, 0.5);
            maybeVariants(VOP_LOADTRUE, false, false,
                {"local " + vA + "=true " + RA + "=" + vA}, 0.5);
            maybeVariants(VOP_LOADFALSE, false, false,
                {"local " + vA + "=false " + RA + "=" + vA}, 0.5);
            maybeVariants(VOP_LOADK, true, false,
                {"local " + vA + "=" + KI + " " + RA + "=" + vA}, 0.7);
            maybeVariants(VOP_GETT, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "[" + vB + "]"}, 0.7);
            maybeVariants(VOP_SETT, false, false,
                {"local " + vA + "=" + RA + " " + RB + "[" + RC + "]=" + vA}, 0.6);
            maybeVariants(VOP_GETT_K, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "[" + KI + "]"}, 0.7);
            maybeVariants(VOP_SETT_K, true, false,
                {"local " + vA + "=" + RA + " " + RB + "[" + KI + "]=" + vA}, 0.7);
            maybeVariants(VOP_ADD, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "+" + vB}, 0.7);
            maybeVariants(VOP_SUB, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "-" + vB}, 0.7);
            maybeVariants(VOP_MUL, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "*" + vB}, 0.7);
            maybeVariants(VOP_DIV, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "/" + vB}, 0.7);
            maybeVariants(VOP_MOD, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "%" + vB}, 0.6);
            maybeVariants(VOP_POW, false, false,
                {"local " + vA + "=" + RB + " local " + vB + "=" + RC + " " + RA + "=" + vA + "^" + vB}, 0.6);
            maybeVariants(VOP_ADDK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "+" + kExpr}, 0.7);
            maybeVariants(VOP_SUBK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "-" + kExpr}, 0.7);
            maybeVariants(VOP_MULK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "*" + kExpr}, 0.7);
            maybeVariants(VOP_DIVK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "/" + kExpr}, 0.7);
            maybeVariants(VOP_MODK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "%" + kExpr}, 0.6);
            maybeVariants(VOP_POWK, true, false,
                {"local " + vA + "=" + RB + " " + RA + "=" + vA + "^" + kExpr}, 0.6);
            maybeVariants(VOP_UNM, false, false,
                {"local " + vA + "=" + RB + " " + RA + "=-" + vA}, 0.6);
            maybeVariants(VOP_NOT, false, false,
                {"local " + vA + "=" + RB + " " + RA + "=not " + vA}, 0.6);
            maybeVariants(VOP_LEN, false, false,
                {"local " + vA + "=" + RB + " " + RA + "=#" + vA}, 0.6);
            maybeVariants(VOP_CONCAT, false, false,
                {"local " + vA + "=" + RB + " for qi=ins[3]+1,ins[4] do " + vA + "=" + vA + "..r[qi+m] end " + RA + "=" + vA}, 0.5);
            maybeVariants(VOP_IFEQ, false, false,
                {"if " + RB + "==" + RA + " then " + JRinline + " end"}, 0.7);
            maybeVariants(VOP_IFNE, false, false,
                {"if " + RB + "~=" + RA + " then " + JRinline + " end"}, 0.7);
            maybeVariants(VOP_IFEK, true, false,
                {"if " + KI + "==" + RA + " then " + JRinline + " end"}, 0.6);
            maybeVariants(VOP_IFNK, true, false,
                {"if " + KI + "~=" + RA + " then " + JRinline + " end"}, 0.6);
        }

    }


    {
        std::unordered_set<int> keepOpid;
        bool anyUsed = false;
        for (size_t cN = 0;
             cN < b.usedCanon.size() && cN < b.opId.size(); ++cN) {
            if (b.usedCanon[cN]) {
                anyUsed = true;
                keepOpid.insert(b.opId[cN]);
            }
        }
        for (int dId : b.decoyIds) keepOpid.insert(dId);
        if (anyUsed && !keepOpid.empty()) {
            const size_t beforeD = defs.size();
            const size_t beforeV = vdefs.size();
            defs.erase(std::remove_if(defs.begin(), defs.end(),
                          [&](const HDef& d) {
                              return d.opid < 900 &&
                                     keepOpid.find(d.opid) == keepOpid.end();
                          }),
                defs.end());
            vdefs.erase(std::remove_if(vdefs.begin(), vdefs.end(),
                           [&](const VDef& vd) {
                               return vd.opid < 900 &&
                                      keepOpid.find(vd.opid) == keepOpid.end();
                           }),
                vdefs.end());
            if (std::getenv("EXF_RUNDBG"))
                std::fprintf(stderr, "DBG handler-prune defs %zu->%zu vdefs %zu->%zu\n",
                             beforeD, defs.size(), beforeV, vdefs.size());
        }
    }

    for (size_t x = defs.size() - 1; x > 0; --x) {
        size_t j = (size_t)rng.range(x + 1);
        std::swap(defs[x], defs[j]);
    }
    int gcount = 6 + (int)rng.range(4);
    std::vector<std::vector<HDef>> groups(gcount);
    for (const HDef& h : defs) groups[rng.range(gcount)].push_back(h);
    std::vector<std::string> gNames;
    for (int g = 0; g < gcount; ++g) gNames.push_back(N());
    std::vector<int> gOrder(gcount);
    for (int g = 0; g < gcount; ++g) gOrder[g] = g;
    for (int g = gcount - 1; g > 0; --g) {
        int j = (int)rng.range((std::uint64_t)(g + 1));
        std::swap(gOrder[g], gOrder[j]);
    }

    const std::string q1 = N(), q2 = N();
    std::string handlers = vDsp + "={}\n";
    const size_t hpre0 = handlers.size();
    for (int g : gOrder) {
        std::string block = "local " + gNames[g] + "={";
        bool first = true;
        for (const HDef& h : groups[g]) {
            if (!first) block += ",";
            first = false;
            block += "[" + std::to_string(h.opid) + "]=" + h.code;
        }
        block += "}\n";
        handlers += block;
    }
    for (int g : gOrder)
        handlers += "for " + q1 + "," + q2 + " in pairs(" + gNames[g] +
                    ") do " + vDsp + "[" + q1 + "]=" + q2 + " end " + gNames[g] + "=nil \n";
    handlers += vDs + "={} for " + q1 + "," + q2 + " in pairs(" + vDsp +
                ") do " + vDs + "[" + q1 + "]=" + q2 + " end\n";
    if (!vdefs.empty()) {
        handlers += vVar + "={}\n";
        for (const VDef& vd : vdefs) {
            handlers += vVar + "[" + std::to_string(vd.opid) + "]={";
            for (size_t vi = 0; vi < vd.bodies.size(); ++vi) {
                if (vi) handlers += ",";
                handlers += vd.bodies[vi];
            }
            handlers += "}\n";
        }
    }
    if (std::getenv("EXF_HDUMP")) {
        std::ofstream hpre("/tmp/h_pre.txt");
        hpre << handlers;
    }
    handlers = renameIdents(handlers);
    if (std::getenv("EXF_HDUMP")) {
        std::ofstream hpost("/tmp/h_post.txt");
        hpost << handlers;
    }

    {
        const std::string sd1 = N(), sd2 = N(), sd3 = N(), sd4 = N();
        const int nsh = 13 + (int)rng.range(8);
        std::string entries;
        for (int s2 = 0; s2 < nsh; ++s2) {
            const int sopid = 500 + (int)rng.range(210);
            std::string c = "function(fr,r,m,ins,pc) local P=fr.P ";
            if (rng.chance(0.35)) {
                c += trapGuard("ins[2]");
            }
            int sform = (int)rng.range(30);
            if (sform == 0)
                c += "r[ins[2]+m]=r[ins[3]+m]+r[ins[4]+m]";
            else if (sform == 1)
                c += "r[ins[2]+m]=r[ins[3]+m][" + vKs + "(P,ins[6])]";
            else if (sform == 2)
                c += "r[ins[2]+m]=not r[ins[3]+m]";
            else if (sform == 3)
                c += "r[ins[2]+m]={} local w9=r[ins[3]+m]";
            else if (sform == 4)
                c += "r[ins[2]+m]=#r[ins[3]+m]";
            else if (sform == 5)
                c += "r[ins[2]+m]=" + vEnv + "[" + vKs + "(P,ins[6])]";
            else if (sform == 6)
                c += "r[ins[2]+m]=" + vCat + "({r[ins[3]+m],r[ins[4]+m]})";
            else if (sform == 7)
                c += "if r[ins[3]+m] then r[ins[2]+m]=r[ins[3]+m] end";
            else if (sform == 8)
                c += "r[ins[2]+m]=r[ins[3]+m]*1";
            else if (sform == 9)
                c += "if r[ins[3]+m]==nil then r[ins[2]+m]=0 end";
            else if (sform == 10)
                c += "r[ins[2]+m]=r[ins[3]+m]-r[ins[3]+m]";
            else if (sform == 11)
                c += "r[ins[2]+m]=(" + vKs + "(P,ins[6]) or r[ins[3]+m])";
            else if (sform == 12)
                c += "r[ins[2]+m]=r[ins[3]+m]+0";
            else if (sform == 13)
                c += "if r[ins[4]+m] then r[ins[2]+m]=r[ins[3]+m] else r[ins[2]+m]=nil end";
            else if (sform == 14)
                c += "r[ins[2]+m]=" + vCat + "({r[ins[3]+m]})";
            else if (sform == 15)
                c += "local w7=r[ins[3]+m] r[ins[2]+m]=w7";
            else if (sform == 16)
                c += "r[ins[2]+m]=(function(q8) return q8 end)(r[ins[3]+m])";
            else if (sform == 17)
                c += "r[ins[2]+m]=r[ins[3]+m] and true or false";
            else if (sform == 18)
                c += "r[ins[2]+m]=" + vCat + "({r[ins[3]+m],r[ins[3]+m]})";
            else if (sform == 19)
                c += "r[ins[2]+m]=(r[ins[3]+m])";
            else if (sform == 20)
                c += "r[ins[2]+m]={r[ins[3]+m]}";
            else if (sform == 21)
                c += "local t2={ins[3],ins[4]} r[ins[2]+m]=t2[1]";
            else if (sform == 22)
                c += "r[ins[2]+m]=r[ins[3]+m] and r[ins[3]+m] or r[ins[4]+m]";
            else if (sform == 23)
                c += "for i2=ins[3],ins[3] do r[ins[2]+m]=r[i2+m] end";
            else if (sform == 24)
                c += "r[ins[2]+m]=r[ins[3]+m] r[ins[3]+m]=nil";
            else if (sform == 25)
                c += "if ins[5]==0 then r[ins[2]+m]=r[ins[3]+m] end";
            else if (sform == 26)
                c += "r[ins[2]+m]=(r[ins[3]+m]==r[ins[4]+m])";
            else if (sform == 27)
                c += "local q6=r[ins[3]+m] if q6==r[ins[4]+m] then r[ins[2]+m]=q6 end";
            else if (sform == 28)
                c += "do r[ins[2]+m]=r[ins[3]+m] r[ins[2]+m]=r[ins[4]+m] end";
            else
                c += "r[ins[2]+m]=(nil~=r[ins[3]+m])";
            if (rng.chance(0.25)) {
                c += " " + trapGuard("ins[4]");
            }
            c += " return pc end";
            c = repNames(repSlots(c, opSlots[(size_t)rng.range((std::uint64_t)VOP_DECOY11 + 1)]));
            if (!entries.empty()) entries += ",";
            entries += "[" + std::to_string(sopid) + "]=" + c + " ";
        }
        const size_t hpre = handlers.size();
        std::string shadow = "local " + sd1 + "={" + entries + "} local " + sd2 + "={} ";
        shadow += "for " + sd3 + "=1,91 do " + sd2 + "[" + sd3 + "]=" + sd1 + "[" + sd3 + "] end ";
        shadow += "local " + sd4 + "=#" + sd2 + " " + sd4 + "=" + sd4 + "+" +
                  std::to_string(1 + (int)rng.range(88)) + " ";
        handlers += shadow;
        if (std::getenv("EXF_RUNDBG"))
            std::fprintf(stderr, "DBG handlers pre-shadow=%zu post-shadow=%zu\n", hpre, handlers.size());
        handlers = renameIdents(handlers);
    }

    double m2 = tick2();
    std::vector<std::pair<std::string, std::string>> vars;
    std::vector<std::pair<std::string, size_t>> vDbgSizes;

    const std::pair<const char*, std::string> ktabs[11] = {
        {"KMA", std::to_string(g_bc.ma)}, {"KMB", std::to_string(g_bc.mb)},
        {"KMC", std::to_string(g_bc.mc)}, {"KMD", std::to_string(g_bc.md)},
        {"KME", std::to_string(g_bc.me)}, {"KM4", std::to_string(g_bc.m4)},
        {"KSA", std::to_string(g_bc.sa)}, {"KSB", std::to_string(g_bc.sb)},
        {"KSC", std::to_string(g_bc.sc)}, {"KSD", std::to_string(g_bc.sd)},
        {"KPR", std::to_string(g_bc.pr)}};
    std::string ktoks[11];
    for (int ki = 0; ki < 11; ++ki) ktoks[ki] = std::string("@") + ktabs[ki].first + "@";
    auto V = [&](const std::string& k, std::string v) {
        for (int ki = 0; ki < 11; ++ki) {
            const std::string& tok = ktoks[ki];
            const std::string& rep = ktabs[ki].second;
            size_t tp = 0;
            while ((tp = v.find(tok, tp)) != std::string::npos) {
                v.replace(tp, tok.size(), rep);
                tp += rep.size();
            }
        }
        if (std::getenv("EXF_RUNDBG")) vDbgSizes.push_back({k, v.size()});
        vars.push_back({k, std::move(v)});
    };
    double v0 = tick2();
    V("VEK", std::to_string(b.veilK));
    V("WM", watermark);
    {
        std::string wm = wmPlainOf(watermark);
        std::string wmEnc;
        std::uint32_t& wmSeal = gWmSeal;
        std::uint32_t& wmCmm = gWmCmm;
        std::uint32_t& wmP7 = gWmP7;
        std::uint32_t& wmLG = gWmLG;
        std::uint32_t& wmLC = gWmLC;
        gWmSeal = 0; gWmCmm = 0; gWmP7 = 0; gWmLG = 0; gWmLC = 0;
        if (!wm.empty()) {
            Rng wr(seed ^ 0x574D4B45ULL);
            wmCmm = (std::uint32_t)(wr.range(1000000) + 500000);
            wmP7 = (std::uint32_t)(wr.range(997) + 11);


            wmLG = 1000003u + (std::uint32_t)wr.range(999983);
            wmLC = 12345u + (std::uint32_t)wr.range(999983);
            std::uint32_t fd2b = 0;
            {
                const std::string& bl = b.blob;
                for (size_t t1 = 1; t1 <= bl.size(); t1 += 13) {
                    std::uint32_t x =
                        (std::uint32_t)(std::uint8_t)bl[t1 - 1] *
                            (std::uint32_t)(t1 % 89 + 3) +
                        (std::uint32_t)t1;
                    std::uint32_t y = fd2b >> 16;
                    fd2b = (fd2b * g_bc.sfM + (x ^ y)) % 4294967296u;
                }
                fd2b = fd2b ^ (fd2b >> 11);
                fd2b = (fd2b * g_bc.cmM2 + g_bc.ivM2) % 4294967296u;
            }
            std::uint32_t wst = (fd2b * wmCmm + wmP7) % 4294967296u;
            for (size_t wi = 0; wi < wm.size(); ++wi) {
                wst = (wst * wmLG + wmLC) % 4294967296u;
                unsigned char p = (unsigned char)((wst >> 24) & 0xFFu);
                unsigned char e = (unsigned char)((unsigned char)wm[wi] ^ p);
                wmEnc.push_back((char)e);
                wmSeal = (wmSeal * wmCmm + (std::uint32_t)(wm[wi] & 0xFF)
                          + (std::uint32_t)(wi + 1) * wmP7) % 4294967296u;
            }
        }
        V("WENC", wmEnc.empty() ? std::string("\"\"") : d1chain(wmEnc));
        V("WCMM", std::to_string(wmCmm));
        V("WP7", std::to_string(wmP7));
        V("WLG", std::to_string(wmLG));
        V("WLC", std::to_string(wmLC));
        V("WSEAL", std::to_string(wmSeal));
        V("WMA", N());
        V("WMA2", N());
        V("WMI", N());
        V("WMD", N());
        V("WMP", N());
    }
    V("RDRS", rdrs);
    V("JK1", junkStmts(2));
    V("JK2", junkStmts(3) + abTraps());
    V("JK3", junkStmts(1) + abTraps());
    V("KMA", std::to_string(g_bc.ma));
    V("CKW", std::to_string(g_bc.ckW));
    V("CKA", std::to_string(g_bc.ckA));
    V("CMM", std::to_string(g_bc.cmM));
    V("CMM2", std::to_string(g_bc.cmM2));
    V("IVM2", std::to_string(g_bc.ivM2));
    V("SFM", std::to_string(g_bc.sfM));
    V("BSALT", std::to_string(b.blobSalt));
    V("NSF", std::to_string(b.nsf));
    V("IVUP", ivUp);
    V("KMB", std::to_string(g_bc.mb));
    V("KMC", std::to_string(g_bc.mc));
    V("KMD", std::to_string(g_bc.md));
    V("KME", std::to_string(g_bc.me));
    V("KSA", std::to_string(g_bc.sa));
    V("KSB", std::to_string(g_bc.sb));
    V("KSC", std::to_string(g_bc.sc));
    V("KM4", std::to_string(g_bc.m4));
    V("KSD", std::to_string(g_bc.sd));
    V("KPR", std::to_string(g_bc.pr));


    auto lmStepGen = [&](const std::string& in, const std::string& out,
                         bool localDecl) -> std::string {
        const std::string m4s = std::to_string(g_bc.m4);
        const std::string sh = std::to_string(1u << g_bc.lmS);
        std::string s;
        if (g_bc.lmOrd == 0u) {
            s += (localDecl ? std::string("local ") : std::string()) + out +
                 "=((" + in + "%32768)*" + m4s + "+((" + vFlr + "(" + in +
                 "/32768)*" + m4s + ")%2147483647)*32768)%2147483647 ";
            s += out + "=" + vKx + "(" + out + "," + vFlr + "(" + out + "/" + sh + ")) ";
        } else {
            s += (localDecl ? std::string("local ") : std::string()) + out + "=" +
                 vKx + "(" + in + "," + vFlr + "(" + in + "/" + sh + ")) ";
            s += out + "=((" + out + "%32768)*" + m4s + "+((" + vFlr + "(" + out +
                 "/32768)*" + m4s + ")%2147483647)*32768)%2147483647 ";
        }
        if (g_bc.lmMode == 2u)
            s += out + "=" + out + "-(" + out + "%256)+" + vBx + "(" + out + "%256," +
                 std::to_string(g_bc.lmKxb) + ") ";
        if (g_bc.lmMode == 1u)
            s += out + "=(" + out + "+" + std::to_string(kMod31 - g_bc.sd) + ")%2147483647 ";
        else
            s += out + "=(" + out + "+" + std::to_string(g_bc.sd) + ")%2147483647 ";
        if (g_bc.lmMode == 3u)
            s += out + "=" + out + "-(" + out + "%256)+" + vBx + "(" + out + "%256," +
                 std::to_string(g_bc.lmKxb) + ") ";
        s += "if " + out + "<1 then " + out + "=" + out + "+2147483646 end ";
        return s;
    };
    auto mixTailGen = [&](const std::string& v) -> std::string {
        if (g_bc.mxTail == 0u) return "";
        return " " + v + "=" + v + "-(" + v + "%256)+" + vBx + "(" + v + "%256," +
               std::to_string(g_bc.mxKxb) + ")";
    };


    V("LMBODY", renameIdents(lmStepGen("a", "a", false)));
    V("LMSTEP1", renameIdents(lmStepGen("s1", "ua", false)));
    V("LMSTEP2", renameIdents(lmStepGen("ua", "ub", false)));
    V("LMSTEP3", renameIdents(lmStepGen("ub", "uc", false)));
    V("LMSTEP4", renameIdents(lmStepGen("uc", "ud", false)));
    V("LMSTEP5", renameIdents(lmStepGen("s2", "na", false)));
    V("LMSTEP6", renameIdents(lmStepGen("na", "nb", false)));
    V("LMSTEP7", renameIdents(lmStepGen("nb", "ncw", false)));
    V("LMSTEP8", renameIdents(lmStepGen("ncw", "ndw", false)));
    V("LMSTEP9", renameIdents(lmStepGen("s1", "wa", false)));
    V("LMSTEP10", renameIdents(lmStepGen("wa", "wb", false)));
    V("LMSTEP11", renameIdents(lmStepGen("wb", "wc", false)));
    V("LMSTEP12", renameIdents(lmStepGen("wc", "wd", false)));
    V("LMSTEP13", renameIdents(lmStepGen("s1", "wa", true)));
    V("LMSTEP14", renameIdents(lmStepGen("wa", "wb", true)));
    V("LMSTEP15", renameIdents(lmStepGen("wb", "wc", true)));
    V("LMSTEP16", renameIdents(lmStepGen("wc", "wd", true)));
    V("LMSTEP17", renameIdents(lmStepGen("w0", "wa9", false)));
    V("LMSTEP18", renameIdents(lmStepGen("wa9", "wb9", false)));
    V("LMSTEP19", renameIdents(lmStepGen("wb9", "wc9", false)));
    V("LMSTEP20", renameIdents(lmStepGen("wc9", "wd9", false)));
    V("MIXT1", renameIdents(mixTailGen("s1")));
    V("MIXT2", renameIdents(mixTailGen("s2")));
    V("MIXT5", renameIdents(mixTailGen("w0")));
    V("MXTAIL", renameIdents(mixTailGen("a")));
    V("ALS", std::to_string(g_bc.als));
    V("SBXM", std::to_string(g_bc.sbx));
    V("SMX", std::to_string(g_bc.smx));
    V("KCB", std::to_string(g_bc.kcb));
    V("KCBS", std::to_string(g_bc.kcbS));
    V("KSCS", std::to_string(g_bc.kcsS));
    V("PX1", std::to_string(g_bc.px1));
    V("PX2", std::to_string(g_bc.px2));
    {


        const std::string& k9 = idMap.count("key") ? idMap["key"] : std::string("key");
        const std::string& i9 = idMap.count("i") ? idMap["i"] : std::string("i");
        const std::string& o9 = idMap.count("op") ? idMap["op"] : std::string("op");
        const std::string& b19 = idMap.count("m1") ? idMap["m1"] : std::string("m1");
        const std::string& b29 = idMap.count("m2") ? idMap["m2"] : std::string("m2");
        const std::string m24 = std::getenv("EXF_NOJMFORM") ? "16777216" : "%16777216";
        (void)m24;
        std::string e1, e2;
        switch (g_bc.jmF) {
            case 1:
                e1 = "(" + k9 + ",(" + i9 + "*5+" + std::to_string(g_bc.jmD) + ")*" +
                     std::to_string(g_bc.jmA) + "+" + o9 + "*" + std::to_string(g_bc.jmB) + ")";
                e2 = "(" + k9 + ",(" + i9 + "*5+" + std::to_string(g_bc.jmE) + ")*" +
                     std::to_string(g_bc.jmA) + "+" + o9 + "*" + std::to_string(g_bc.jmC) + ")";
                break;
            case 2:
                e1 = "(" + vMx + "(" + k9 + ",(" + i9 + "*4+2)*" + std::to_string(g_bc.jmA) +
                     "+" + o9 + "*" + std::to_string(g_bc.jmB) + ")," + std::to_string(g_bc.jmD) + ")";
                e2 = "(" + vMx + "(" + k9 + ",(" + i9 + "*4+3)*" + std::to_string(g_bc.jmA) +
                     "+" + o9 + "*" + std::to_string(g_bc.jmC) + ")," + std::to_string(g_bc.jmE) + ")";
                break;
            case 3:
                e1 = "(" + k9 + ",(" + i9 + "*4+2)*" + std::to_string(g_bc.jmA) + "+" + o9 +
                     "*" + std::to_string(g_bc.jmB) + "+" + i9 + "*" + std::to_string(g_bc.jmD) + ")";
                e2 = "(" + k9 + ",(" + i9 + "*4+3)*" + std::to_string(g_bc.jmA) + "+" + o9 +
                     "*" + std::to_string(g_bc.jmC) + "+" + i9 + "*" + std::to_string(g_bc.jmE) + ")";
                break;
            default:
                e1 = "(" + k9 + ",(" + i9 + "*4+2)*" + std::to_string(g_bc.jmA) + "+" + o9 +
                     "*" + std::to_string(g_bc.jmB) + ")";
                e2 = "(" + k9 + ",(" + i9 + "*4+3)*" + std::to_string(g_bc.jmA) + "+" + o9 +
                     "*" + std::to_string(g_bc.jmC) + ")";
                break;
        }
        std::string jmBody = " " + b19 + "=" + vMx + e1 + "%16777216 " + b29 + "=" +
                             vMx + e2 + "%16777216\n";
        V("JMFORM", jmBody);
    }
    V("JMA", std::to_string(g_bc.jmA));
    V("JMB", std::to_string(g_bc.jmB));
    V("JMC", std::to_string(g_bc.jmC));
    V("GK1", std::to_string(g_bc.gk1));
    V("GK2", std::to_string(g_bc.gk2));


    {
        const bool poolPermOff = std::getenv("EXF_NOPOOLPERM") != nullptr;
        const std::string vH2n = N();
        std::string plp =
            "  local " + vH2n + "=" + vPd + "(pd3,3," +
            (poolPermOff ? "2" : "4") + "*cnt+2," + vPe + ")\n"
            "  if #" + vH2n + "<cnt*" + (poolPermOff ? "2" : "4") + " then " + vWp + "() end\n"
            "  local L={} local ac2=" + (poolPermOff ? "2" : "4") + "*cnt+3 local fl2={} local lp={}\n"
            "  for t1=1,cnt do local ln=" + vByt + "(" + vH2n + ",t1*2-1)*256+" + vByt + "(" + vH2n +
            ",t1*2) local fg2=0 if ln>=32768 then fg2=1 ln=ln-32768 end L[t1]={ac2,ln} fl2[t1]=fg2 ac2=ac2+ln end\n";
        if (!poolPermOff)
            plp += "  for t1=1,cnt do local gi2=" + vByt + "(" + vH2n + ",2*cnt+t1*2-1)*256+" +
                   vByt + "(" + vH2n + ",2*cnt+t1*2) if gi2<1 or gi2>cnt or lp[gi2] then " + vWp +
                   "() end lp[gi2]=t1 end\n";
        else
            plp += "  for t1=1,cnt do lp[t1]=t1 end\n";


        V("PLPARSE", renameIdents(plp));
    }
    V("K", vK);
    V("KDEF", kdefLit);
    V("FLR", vFlr);
    V("NXT", vNxt);
    V("GMTM", vGmt);
    V("CHR", vChr);
    V("BYT", vByt);
    V("CAT", vCat);
    V("UPK", vUpk);
    V("ENV", vEnv);
    V("MHV", vMhv);
    V("SLV", vSlv);
    V("UKV", vUkv);
    V("RB", vRb);
    V("SMP", vSm);
    V("FMS", fMs);
    V("FVA2", fVa2);
    V("FCLR", fClr);
    V("FDMK", fDmk);
    V("KMAP", std::getenv("EXF_NOKMAP") ? "0" : "1");
    V("WMFN", vWmfn);
    V("WMON", std::getenv("EXF_NOWMSEAL") ? "0" : "1");
    V("WFC1", std::to_string(g_bc.wm1));
    V("WFC2", std::to_string(g_bc.wm2));
    V("BC1", std::to_string(g_bc.bc1));
    V("BC2", std::to_string(g_bc.bc2));
    V("BC3", std::to_string(g_bc.bc3));
    V("BC4", std::to_string(g_bc.bc4));
    V("BC5", std::to_string(g_bc.bc5));
    V("BC6", std::to_string(g_bc.bc6));
    V("BC7", std::to_string(g_bc.bc7));
    V("SUB", vSub);
    V("ALN", vAlb);
    if (std::getenv("EXF_RUNDBG"))
        std::fprintf(stderr, "DBG sizes: B85=%zu nmB85=%zu tblB85=%zu kB85=%zu ghost=%zu tmpl=%zu\n",
                     b85text.size(), nmB85.size(), tblB85.size(), kB85text.size(),
                     kB85ghost.size(), tmpl.size());
    V("B85", b85text);


    V("RC4U", vRc4);
    V("R4DP", std::to_string(g_bc.r4drop));
    V("R4S", N());
    V("R4K", N());
    V("R4D", N());
    V("R4T5", N());
    V("R4I", N());
    V("R4J", N());
    V("R4KBA", N());
    V("R4KN", N());
    V("R4W1", N());
    V("R4WV", N());
    V("R4TM", N());
    V("R4TM2", N());
    V("R4DI", N());
    V("R4O", N());
    V("R4OI", N());
    V("R4LN", N());
    V("R4BP", N());
    V("R4BE", N());
    V("R4CS", N());
    V("R4CQ", N());
    V("R4YV", N());
    V("R4XV", N());
    V("R4OC", N());
    V("R4OCI", N());
    V("R4OB", N());
    V("R4OH", N());
    if (rc4on) {
        const std::string dbgCall = vEnv + "[" + nmRef("print") + "]";
        const std::string dbgPfx2 = rdbgOn ? (dbgCall + "(\"R4S blob\") ") : std::string();
        const std::string dbgPfx3 = rdbgOn ? (dbgCall + "(\"R4S tb\") ") : std::string();
        const std::string kwB1 =
            vMx + "(" + vKx + "(((" + vFd2 + "+" + vWmfn + "*" +
            std::to_string(g_bc.r4m1) + "+(" + vK + "[1]%2097151)*" +
            std::to_string(g_bc.r4m2) + "+" + vK + "[3])%4294967296)," +
            std::to_string(g_bc.r4n1) + "+" + vKq1 + "*" + std::to_string(g_bc.r4nS) + ")," +
            std::to_string(g_bc.r4nb) + "+" + vKq1 + "*" + std::to_string(g_bc.r4nbS) + ")";
        V("RC4NB", "do local " + vKw1 + "={} for " + vKq1 + "=1,8 do " + vKw1 + "[" +
                   vKq1 + "]=" + kwB1 + " end " + vNmd + "=" + vRc4 + "(" + vNmd + "," +
                   vKw1 + "," + std::to_string(g_bc.r4drop) + ") end ");
        const std::string kwB2 =
            vMx + "(" + vKx + "(((" + vEf + "+" + vWmfn + "*" +
            std::to_string(g_bc.r4m1) + "+(" + vK + "[1]%2097151)*" +
            std::to_string(g_bc.r4m3) + "+" + vK + "[3])%4294967296)," +
            std::to_string(g_bc.r4c1) + "+" + vKq2 + "*" + std::to_string(g_bc.r4cS) + ")," +
            std::to_string(g_bc.r4cb) + "+" + vKq2 + "*" + std::to_string(g_bc.r4cbS) + ")";
        V("RC4B", dbgPfx2 + "do local " + vKw2 + "={} for " + vKq2 + "=1,8 do " + vKw2 + "[" +
                  vKq2 + "]=" + kwB2 + " end " + vB + "=" + vRc4 + "(" + vB + "," +
                  vKw2 + "," + std::to_string(g_bc.r4drop) + ") end ");
        const std::string kwB3 =
            vMx + "(" + vKx + "(((" + vFd2 + "+" + vK + "[1]+(" + vK +
            "[3]%1048575)*" + std::to_string(g_bc.r4m3) + ")%4294967296)," +
            std::to_string(g_bc.r4t1) + "+" + vKq3 + "*" + std::to_string(g_bc.r4tS) + ")," +
            std::to_string(g_bc.r4tb) + "+" + vKq3 + "*" + std::to_string(g_bc.r4tbS) + ")";
        V("RC4TB", dbgPfx3 + "do local " + vKw3 + "={} for " + vKq3 + "=1,8 do " + vKw3 + "[" +
                   vKq3 + "]=" + kwB3 + " end " + vTb + "=" + vRc4 + "(" + vTb + "," +
                   vKw3 + "," + std::to_string(g_bc.r4drop) + ") end ");
    } else {
        V("RC4NB", "");
        V("RC4B", "");
        V("RC4TB", "");
    }


    std::string vHfG;
    {
        const bool huffOn = std::getenv("EXF_NOHUFF") == nullptr;
        const std::string vHf = N();
        vHfG = huffOn ? vHf : std::string();
        std::string hf = R"HFTEMPLATE(local function @HF@(d)
 local n5=#d
 if n5<9 then @WP@() end
 local @HL@=@BYT@(d,1)*16777216+@BYT@(d,2)*65536+@BYT@(d,3)*256+@BYT@(d,4)
 local @HMb@=@BYT@(d,5)
 local @HFm@=@FLR@(@HMb@/16)
 local @HMl@=@HMb@%16
 if @HFm@>1 then @WP@() end
 local @HB@=@BYT@(d,6)*256+@BYT@(d,7)
 local @HN@=@BYT@(d,8)*256+@BYT@(d,9)
 if @HN@<1 or @HN@>32766 then @WP@() end
 local @HLn@ local @HCn@ local @HFs@ local @HSy@
 local @HBp@=10
 if @HMl@>0 then
  if n5<@HBp@+128 or @HL@<1 then @WP@() end
  @HLn@={} @HCn@={}
  for i5=1,@HMl@ do @HCn@[i5]=0 end
  for i5=0,127 do
   local b5=@BYT@(d,@HBp@+i5)
   local h5=@FLR@(b5/16) local l5=b5%16
   if h5>0 then @HLn@[i5*2]=h5 @HCn@[h5]=@HCn@[h5]+1 end
   if l5>0 then @HLn@[i5*2+1]=l5 @HCn@[l5]=@HCn@[l5]+1 end
  end
  @HBp@=@HBp@+128
  @HFs@={} local cd5=0
  for i5=1,@HMl@ do @HFs@[i5]=cd5 cd5=(cd5+@HCn@[i5])*2 end
  @HSy@={}
  for s5=0,255 do
   local q5=@HLn@[s5]
   if q5 then
    local r5=@HSy@[q5]
    if not r5 then r5={} @HSy@[q5]=r5 end
    r5[#r5+1]=s5
   end
  end
 end
 local @HBt@={} local @HBn@=0
 while @HBp@<=n5 do
  local be5=@HBp@+4096 if be5>n5 then be5=n5 end
  local cs5={@BYT@(d,@HBp@,be5)}
  for cq5=1,be5-@HBp@+1 do @HBn@=@HBn@+1 @HBt@[@HBn@]=cs5[cq5] end
  @HBp@=be5+1
 end
 local @HOt@={} local @HO@=1 local @HP@=1 local @HRm@=@HL@
 local @HHs@=nil
 if @HFm@==1 then
  @HHs@={}
  local hq8=@HP@
  for w8=1,@HB@ do
   if hq8+1>@HBn@ then @WP@() end
   @HHs@[w8]=@HBt@[hq8]*256+@HBt@[hq8+1] hq8=hq8+2
  end
  @HP@=@HP@+2*@HB@
 end
 for b5=1,@HB@ do
  local hh5
  if @HHs@ then
   hh5=@HHs@[b5]
  else
   if @HP@+1>@HBn@ then @WP@() end
   hh5=@HBt@[@HP@]*256+@HBt@[@HP@+1] @HP@=@HP@+2
  end
  local md5=@FLR@(hh5/32768) local el5=hh5%32768
  local @HTk@=@HN@ if @HTk@>@HRm@ then @HTk@=@HRm@ end
  if md5==0 then
   local @HEb@=@HP@+el5-1
   if @HEb@>@HBn@ or el5~=@HTk@ then @WP@() end
   for i5=1,el5 do @HOt@[@HO@]=@CHR@(@HBt@[@HP@]) @HO@=@HO@+1 @HP@=@HP@+1 end
  else
   if not @HCn@ then @WP@() end
   local @HEb@=@HP@+el5-1
   if @HEb@>@HBn@ then @WP@() end
   local bf5=0 local bc5=0
   for i5=1,@HTk@ do
    local c55=0 local ln5=0
    while true do
     if bc5==0 then
      if @HP@>@HEb@ then @WP@() end
      bf5=@HBt@[@HP@] @HP@=@HP@+1 bc5=8
     end
     local bt5=@FLR@(bf5/128)
     bf5=(bf5%128)*2 bc5=bc5-1
     c55=c55*2+bt5 ln5=ln5+1
     local c05=@HCn@[ln5]
     if c05 and c05>0 and c55-@HFs@[ln5]<c05 then
      @HOt@[@HO@]=@CHR@(@HSy@[ln5][c55-@HFs@[ln5]+1]) @HO@=@HO@+1 break
     end
     if ln5>=@HMl@ then @WP@() end
    end
   end
   @HP@=@HEb@+1
  end
  @HRm@=@HRm@-@HTk@
 end
 if @HRm@~=0 or @HP@~=@HBn@+1 then @WP@() end
 local @HC9@={} local @HCi@=0
 for @HBase@=1,@HO@-1,65536 do
  local @HHi@=@HBase@+65535 if @HHi@>@HO@-1 then @HHi@=@HO@-1 end
  @HCi@=@HCi@+1 @HC9@[@HCi@]=@CAT@(@HOt@,"",@HBase@,@HHi@)
 end
 return @CAT@(@HC9@)
end )HFTEMPLATE";


        {
            const std::pair<const char*, std::string> htoks[] = {
                {"@HF@", vHf},      {"@HL@", N()},  {"@HMb@", N()},
                {"@HFm@", N()},     {"@HMl@", N()}, {"@HHs@", N()},
                {"@HB@", N()},      {"@HN@", N()},  {"@HLn@", N()},
                {"@HCn@", N()},     {"@HFs@", N()}, {"@HSy@", N()},
                {"@HBt@", N()},     {"@HBn@", N()}, {"@HBp@", N()},
                {"@HOt@", N()},     {"@HO@", N()},  {"@HP@", N()},
                {"@HRm@", N()},     {"@HTk@", N()}, {"@HEb@", N()},
                {"@HC9@", N()},     {"@HCi@", N()}, {"@HBase@", N()},
                {"@HHi@", N()}};
            for (const auto& tk : htoks) {
                size_t p0 = 0;
                while ((p0 = hf.find(tk.first, p0)) != std::string::npos) {
                    hf.replace(p0, std::strlen(tk.first), tk.second);
                    p0 += tk.second.size();
                }
            }

            auto sub = [&](const char* tok, const char* rep) {
                size_t p0 = 0;
                std::string t = tok, r = rep;
                while ((p0 = hf.find(t, p0)) != std::string::npos) {
                    hf.replace(p0, t.size(), r);
                    p0 += r.size();
                }
            };
            const std::string vvWp = vWp, vvByt = vByt, vvFlr = vFlr,
                              vvCat = vCat, vvChr = vChr;
            sub("@WP@", vvWp.c_str());
            sub("@BYT@", vvByt.c_str());
            sub("@FLR@", vvFlr.c_str());
            sub("@CAT@", vvCat.c_str());
            sub("@CHR@", vvChr.c_str());
        }
        V("HUFFDEF", huffOn ? hf : std::string());


        const bool secHuff = huffOn && std::getenv("EXF_NOSECHUFF") == nullptr;
        V("HFC", secHuff ? vHf : std::string("(function(qq0) return qq0 end)"));
    }
    {
        if (g_mathGate.on) {
            const MathGatePlan& mg = g_mathGate;
            const std::string vMgv = N();
            std::string mgb = R"MGTEMPLATE(local @MGV@=0
do
 local @MGF@=@MTH@
 local @MGZ@=@MGP@ local @MGA@=@MGCA@
 local function @MGMM@(x,y,m)
  local r=0
  while y>0 do
   local b9=y%2
   if b9==1 then r=r+x if r>=m then r=r-m end end
   x=x+x if x>=m then x=x-m end
   y=(y-b9)/2
  end
  return r
 end
 local function @MGMP@(b9,e9,m)
  local r=1
  b9=b9%m
  while e9>0 do
   local eb9=e9%2
   if eb9==1 then r=@MGMM@(r,b9,m) end
   b9=@MGMM@(b9,b9,m)
   e9=(e9-eb9)/2
  end
  return r
 end
 local function @MGMI@(x,m) return @MGMP@(x,m-2,m) end
 local function @MGEA@(ax,ay,bx,by)
  if ax==0 and ay==0 then return bx,by end
  if bx==0 and by==0 then return ax,ay end
  local l9
  if ax==bx then
   if (ay+by)%@MGZ@==0 then return 0,0 end
   l9=@MGMM@((3*@MGMM@(ax,ax,@MGZ@)+@MGA@)%@MGZ@,@MGMI@(2*ay%@MGZ@,@MGZ@),@MGZ@)
  else
   l9=@MGMM@((by-ay)%@MGZ@,@MGMI@((bx-ax)%@MGZ@,@MGZ@),@MGZ@)
  end
  local x39=(@MGMM@(l9,l9,@MGZ@)+4*@MGZ@-ax-bx)%@MGZ@
  local y39=(@MGMM@(l9,(ax-x39+@MGZ@)%@MGZ@,@MGZ@)+@MGZ@-ay)%@MGZ@
  return x39,y39
 end
 local function @MGEM@(k9,gx9,gy9)
  local rx9,ry9=0,0
  while k9>0 do
   local kb9=k9%2
   if kb9==1 then rx9,ry9=@MGEA@(rx9,ry9,gx9,gy9) end
   gx9,gy9=@MGEA@(gx9,gy9,gx9,gy9)
   k9=(k9-kb9)/2
  end
  return rx9,ry9
 end
 local @MGQX@,@MGQY@=@MGEM@(@MGSC@,@MGX@,@MGY@)
 @MGV@=(@MGQX@*@MGMA@+@MGQY@*@MGMB@+@MGMC@)%2147483647
 if @MGV@<1 then @MGV@=@MGV@+2147483646 end
 if @MGMP@(2,@MGZ@-1,@MGZ@)~=1 then @WP@() end
 local function @MGIS@(n9)
  if n9<2 then return n9 end
  local x9=n9 local y9=0
  while true do
   y9=@FLR@((x9+(n9-n9%x9)/x9)/2)
   if y9>=x9 then return x9 end
   x9=y9
  end
 end
 if @MGIS@(@MGQ@*@MGQ@)~=@MGQ@ then @WP@() end
 local @MGHR@=@MGMM@(@MGH3@,@MGHX@,2147483647)
 @MGHR@=(@MGHR@+@MGH2@)%2147483647
 @MGHR@=@MGMM@(@MGHR@,@MGHX@,2147483647)
 @MGHR@=(@MGHR@+@MGH1@)%2147483647
 if @MGHR@~=@MGHV@ then @WP@() end
 if @MGF@.abs(@MGF@.sin(0.5)*@MGF@.sin(0.5)+@MGF@.cos(0.5)*@MGF@.cos(0.5)-1)>1e-9 then @WP@() end
 if @MGF@.abs(@MGF@.log(@MGF@.exp(1))-1)>1e-9 then @WP@() end
 if @MGF@.abs(@MGF@.atan(@MGF@.tan(0.3))-0.3)>1e-9 then @WP@() end
 if @MGF@.abs(@MGF@.sqrt(2)-1.4142135623730951)>1e-12 then @WP@() end
 if @MGF@.abs(@MGF@.asin(0.5)-0.5235987755982988)>1e-9 then @WP@() end
 if @MGF@.abs(@MGF@.acos(0.5)-1.0471975511965979)>1e-9 then @WP@() end
 if @MGF@.abs(@MGF@.log10(1000)-3)>1e-12 then @WP@() end
 if @MGF@.abs(@MGF@.cosh(0.7)*@MGF@.cosh(0.7)-@MGF@.sinh(0.7)*@MGF@.sinh(0.7)-1)>1e-6 then @WP@() end
 if @MGF@.abs(@MGF@.tanh(0.8)-@MGF@.sinh(0.8)/@MGF@.cosh(0.8))>1e-12 then @WP@() end
 if @MGF@.fmod(7.5,2)~=1.5 then @WP@() end
 if @MGF@.ldexp(0.625,4)~=10 then @WP@() end
 local @MGM1@,@MGM2@=@MGF@.modf(3.75)
 if @MGM1@~=3 or @MGF@.abs(@MGM2@-0.75)>1e-15 then @WP@() end
 local @MGF1@,@MGF2@=@MGF@.frexp(12)
 if @MGF@.abs(@MGF1@-0.75)>1e-15 or @MGF2@~=4 then @WP@() end
 if @MGF@.floor(4.75)~=4 or @MGF@.ceil(4.25)~=5 or @MGF@.max(2,7)~=7 or @MGF@.min(2,7)~=2 or @MGF@.abs(-9)~=9 then @WP@() end
end )MGTEMPLATE";
            {
                const std::string mgZn = N(), mgAn = N();
                const std::pair<const char*, std::string> mtoks[] = {
                    {"@MGV@", vMgv},
                    {"@MGF@", vMth},
                    {"@MGZ@", mgZn},
                    {"@MGP@", std::to_string(mg.p)},
                    {"@MGA@", mgAn},
                    {"@MGCA@", std::to_string(mg.ca)},
                    {"@MGMM@", N()},
                    {"@MGMP@", N()},
                    {"@MGMI@", N()},
                    {"@MGEA@", N()},
                    {"@MGEM@", N()},
                    {"@MGIS@", N()},
                    {"@MGQX@", N()},
                    {"@MGQY@", N()},
                    {"@MGHR@", N()},
                    {"@MGM1@", N()},
                    {"@MGM2@", N()},
                    {"@MGF1@", N()},
                    {"@MGF2@", N()},
                    {"@MGSC@", std::to_string(mg.sc)},
                    {"@MGX@", std::to_string(mg.gx)},
                    {"@MGY@", std::to_string(mg.gy)},
                    {"@MGMA@", std::to_string(mg.ma)},
                    {"@MGMB@", std::to_string(mg.mb)},
                    {"@MGMC@", std::to_string(mg.mc)},
                    {"@MGQ@", std::to_string(mg.q2)},
                    {"@MGH3@", std::to_string(mg.h3)},
                    {"@MGH2@", std::to_string(mg.h2)},
                    {"@MGH1@", std::to_string(mg.h1)},
                    {"@MGHX@", std::to_string(mg.hx)},
                    {"@MGHV@", std::to_string(mg.hv)}};
                for (const auto& tk : mtoks) {
                    size_t p0 = 0;
                    while ((p0 = mgb.find(tk.first, p0)) != std::string::npos) {
                        mgb.replace(p0, std::strlen(tk.first), tk.second);
                        p0 += tk.second.size();
                    }
                }
                const std::string vvWp = vWp, vvFlr = vFlr, vvMth = vMth;
                auto sub2 = [&](const char* tok, const std::string& rep) {
                    size_t p0 = 0;
                    while ((p0 = mgb.find(tok, p0)) != std::string::npos) {
                        mgb.replace(p0, std::strlen(tok), rep);
                        p0 += rep.size();
                    }
                };
                sub2("@WP@", vvWp);
                sub2("@FLR@", vvFlr);
                sub2("@MTH@", vvMth);
            }
            V("MATHGATE", mgb);
            V("MGTERM", "+" + vMgv);
        } else {
            V("MATHGATE", "");
            V("MGTERM", "");
        }
    }

    V("D8", vD8);
    V("B", vB);
    V("IZ", vIz);
    V("DM", vDm);
    V("VD", vVd);
    V("PD", vPd);
    V("PE", vPe);
    V("DS", vDs);
    V("EV", vEv);
    V("SV", vSv);
    V("WP", vWp);
    V("WPD", vWpd);
    V("WPE", vWpe);
    V("WPEV", std::to_string(wpev));
    {
        const std::string st6 = vK + "[6]";
        std::string sd9 = "do local e9=" + vErr + " local t9=" + vNma +
                          " local k9=" + vK + " " + st6 + "={}\n";
        sd9 += st6 + "[1]=function() k9[2]=" + vKx + "(k9[2]," + vFd2 +
               ") e9(9401,0) end\n";
        sd9 += st6 + "[2]=function() k9[5]=" + vKx + "(k9[5]," +
               std::to_string(b.blobSalt) + ") e9(9402,1) end\n";
        sd9 += st6 + "[3]=function() k9[1]=" + vKx + "(k9[1]," + std::to_string(aggVal) +
               ") e9(9403,2) end\n";
        sd9 += st6 + "[4]=function() e9(t9[" + std::to_string(sinkIdx[4]) + "].." +
               vChr + "(" + vByt + "(t9[" + std::to_string(sinkIdx[5]) +
               "],1)+1),0) end\n";
        sd9 += st6 + "[5]=function() e9(t9[" + std::to_string(sinkIdx[6]) +
               "],1) end\n";
        sd9 += st6 + "[6]=function() k9[2]=" + vMx + "(k9[2]," + std::to_string(wpev) +
               ") e9(9406,2) end\n";
        sd9 += st6 + "[7]=function() e9(t9[" + std::to_string(sinkIdx[8]) +
               "],0) end\n";
        sd9 += st6 + "[8]=function() e9(" + vSub + "(t9[" + std::to_string(sinkIdx[9]) +
               "],2)..t9[" + std::to_string(sinkIdx[0]) + "],1) end\n";
        sd9 += "end\n";
        V("SINKDEF", sd9);
    }
    V("CKVF", vCkvf);
    V("BLDR", vBldr);
    V("CMF", vCmf);
    V("PSF", vPsf);
    V("PSD", vPsd);
    V("PSD2", vPsd2);
    V("NC", vNc);
    V("NOP", std::to_string(VOP_COUNT));


    V("CCB1", std::to_string(g_bc.ccB));
    V("CCS", std::to_string(g_bc.ccS));
    V("CCM", std::to_string(g_bc.ccM));
    V("CCMS", std::to_string(g_bc.ccMS));
    V("CCNS", std::to_string(g_bc.ccNS));
    V("CCE", std::to_string(g_bc.ccE));
    V("CCON", std::getenv("EXF_NOCCROOT") ? "0" : "1");
    V("SL", spotLit);
    V("JSET", jsLit);
    V("TB85", tblB85);
    V("NB85", nmB85);
    V("AGG", std::to_string(aggVal));
    V("MX", vMx);
    V("APL", vApl);
    V("AST", vAst);
    V("FD2", vFd2);
    V("NMD", vNmd);
    V("NMS", vNms);
    V("NMA", vNma);
    V("TB", vTb);
    V("TBS", vTbs);
    V("AGGV", vAggv);
            V("FRV", vFrv);
    V("SUV", vSuv);
    V("STR", vStr);
    V("MTH", vMth);
    V("TBL", vTbl);


    {
        std::string srl = "\"";
        for (unsigned char sc : std::string("string")) {
            srl += "\\" + std::to_string((int)sc);
        }
        srl += "\"";
        V("SRL", srl);
    }
    V("IVM", std::to_string(g_bc.ivM));
    V("SN", vSn);
    V("SB", vSb);
    V("TT", vTt);
    V("TC", vTc);
    V("PS", std::to_string(probeSalt));
    V("PV", std::to_string(probeVal));
    V("XT", vXt);
    V("SPM", vSpm);
    V("EF", vEf);


    {
        const EnvLockPlan& ep = g_envLockPlan;
        const std::string vEvL = N();
        if (ep.on) {
            const std::string vR = N(), vKb = N(), vBt = N(), vNt = N(),
                vIv = N(), vBv = N(), vTb = N(), vEc = N(), vEs = N(),
                vTcv = N(), vNmb = N(), vHcv = N(), vJv = N(), vHv = N(),
                vPv = N(), vEv2 = N(), vGv = N(), vTv = N(), vCv = N(),
                vDq = N(), vDw = N();
            const std::uint32_t xk = g_bc.envXk;
            std::string esc = "\"";
            for (unsigned char cb2 : ep.encoded)
                esc += "\\" + std::to_string((int)cb2);
            esc += "\"";
            std::string blk;
            blk += "local " + vEvL + "={} " + vEvL + ".ev=" +
                   std::to_string(g_bc.envC) + " " + vEvL + ".sum=0 ";
            blk += "do local " + vR + "=" + esc + " local " + vKb + "={" +
                   std::to_string(xk & 0xFFu) + "," +
                   std::to_string((xk >> 8) & 0xFFu) + "," +
                   std::to_string((xk >> 16) & 0xFFu) + "," +
                   std::to_string((xk >> 24) & 0xFFu) + "} local " + vBt +
                   "={} local " + vNt + "=#" + vR + " ";
            blk += "for " + vIv + "=1," + vNt + " do " + vBt + "[" + vIv +
                   "]=" + vBx + "(" + vByt + "(" + vR + "," + vIv + ")," +
                   vKb + "[(" + vIv + "-1)%4+1]) end ";
            blk += "local " + vTb + "={} local " + vEc + "=0 local " + vEs +
                   "=1 ";
            blk += "for " + vIv + "=1," + vNt + "+1 do local " + vBv + "=(" +
                   vIv + "<=" + vNt + ") and " + vBt + "[" + vIv + "] or 10 ";
            blk += "if " + vBv + "==10 and " + vEs + "<=" + vNt + " then local " + vTcv + "=" + vBt + "[" +
                   vIv + "-1]-48 local " + vNmb + "={} local " + vHcv + "=0 ";
            blk += "for " + vJv + "=" + vEs + "," + vIv + "-2 do " + vHcv +
                   "=" + vHcv + "+1 " + vNmb + "[" + vHcv + "]=" + vChr + "(" +
                   vBt + "[" + vJv + "]) end ";
            blk += "local " + vHv + "=5381 ";
            blk += "for " + vJv + "=" + vEs + "," + vIv + "-2 do " + vHv +
                   "=(" + vHv + "*33+" + vBt + "[" + vJv + "])%4294967296 end ";
            blk += vEc + "=" + vEc + "+1 " + vTb + "[" + vEc + "]={" + vCat +
                   "(" + vNmb + ")," + vTcv + "," + vHv + "} " + vEs + "=" +
                   vIv + "+1 end end ";
            blk += vEvL + ".tab=" + vTb + " end ";
            blk += vEvL + ".ti={[\"function\"]=1,[\"table\"]=2,[\"userdata\"]=3,"
                            "[\"string\"]=4,[\"boolean\"]=5,[\"number\"]=6,"
                            "[\"thread\"]=7} ";
            blk += "do local " + vTb + "=" + vEvL + ".tab ";
            blk += "for " + vPv + "=1,#" + vTb + " do local " + vEv2 + "=" +
                   vTb + "[" + vPv + "] local " + vGv + "=" + vEnv + "[" +
                   vEv2 + "[1]] local " + vTcv + "=" + vEv2 + "[2] local " +
                   vCv + " ";
            blk += "if " + vGv + "==nil then " + vCv + "=(" + vTcv + "==8) and " +
                   vMx + "(" + vMx + "(" + std::to_string(g_bc.envA) + "," +
                   vEv2 + "[3]),8) or " + vMx + "(" + vMx + "(" +
                   std::to_string(g_bc.envB) + "," + vEv2 + "[3])," + vPv +
                   "+13) ";
            blk += "else local " + vTv + "=(" + vEvL + ".ti[type(" + vGv +
                   ")] or 0) ";
            blk += "if " + vTcv + "==8 or (" + vTcv + "~=0 and " + vTv + "~=" +
                   vTcv + ") then " + vCv + "=" + vMx + "(" + vMx + "(" +
                   std::to_string(g_bc.envB) + "," + vEv2 + "[3])," + vPv +
                   "+13) else " + vCv + "=" + vMx + "(" + vMx + "(" +
                   std::to_string(g_bc.envA) + "," + vEv2 + "[3]),(" + vTcv +
                   "==0) and 0 or " + vTcv + ") end ";
            blk += "end ";
            blk += vEvL + ".sum=" + vEvL + ".sum+" + vCv + " " + vEvL +
                   ".ev=" + vMx + "(" + vEvL + ".ev," + vCv + ") ";
            if (std::getenv("EXF_ENVDBG"))
                blk += vEnv + "[" + nmRef("print") + "](\"ENVDBG e \".." + vPv +
                       "..\" \".." + vEv2 + "[1]..\" tcv=\".." + vTcv + "..\" tv=\".." +
                       "tostring(" + vTv + ")..\" c=\".." + vCv + ") ";
            blk += "end end ";
            blk += vEvL + ".tab=nil ";
            if (std::getenv("EXF_ENVDBG")) {
                std::fprintf(stderr,
                             "ENVDBG build sum=%llu evr=%u entries=%zu\n",
                             (unsigned long long)ep.sumExpected,
                             ep.evrExpected, ep.entries.size());
                blk += vEnv + "[" + nmRef("print") + "](\"ENVDBG rt sum=\".." +
                       vEvL + ".sum..\" ev=\".." + vEvL + ".ev) ";
            }
            blk += "if " + vEvL + ".sum~=" + std::to_string(ep.sumExpected) +
                   " then local " + vDq + "=" + std::to_string(g_bc.envDqs) +
                   " for " + vDw + "=1," + std::to_string(g_bc.envDqn) +
                   " do " + vDq + "=" + vMx + "(" + vDq + ",(" + vDw +
                   "*2654435+" + std::to_string(g_bc.envDqs) +
                   ")%4294967296) end return end";
            V("ENVLOCK", blk);
            V("EVTERM", "+" + vEvL + ".ev*" + std::to_string(g_bc.evm));
        } else {
            V("ENVLOCK", "");
            V("EVTERM", "");
        }
    }

    V("EFC", efcLit);
    V("EFD", efdLit);
    V("IST", vIst);
            V("GT", vGt);
        V("AT", vAt);
    V("OT", vOt);
    V("A8", vA8);
    V("O8", vO8);
    V("ANDF", vAnd);
    V("ORF", vOrr);
    V("CKU", vCku);
    V("NSC", vNsc);
    V("Q4", vQ4);
    V("BX", vBx);
    V("LM", vLm);
    V("KX", vKx);
    V("KX2", vKx2);
    V("CHN", vChn);
    V("CK", vCk);
    V("PK", vPk);
    V("MK", vMk);
    V("EM", vEm);
    V("FM", vFm);
    V("RDV", vRdv);
    V("OP", vOp);
    V("DC", vDc);
    V("D", vDsp);
    V("IV", vIv);
    V("IVV", std::to_string(iv));
    V("K31", vC31);
    V("K31B", vC31B);
    V("K31H", vC31H);
    V("K32", vC32);
    V("K24", vC24);
    V("K23", vC23);
    V("K16", vC16);
    V("E31", e31);
    V("E31B", e31b);
    V("E31H", e31h);
    V("E32", e32);
    V("E24", e24);
    V("E23", e23);
    V("E16", e16);
    V("VAR", vVar);
    V("JS", vJs);
    V("JSET", jsLit);
    V("A1", vA1);
    V("A2", vA2);
    V("A3", vA3);
    V("SC1", std::to_string(b.sc1));
    V("SC2", std::to_string(b.sc2));
    V("SC3", std::to_string(b.sc3));
    V("PR", vPr);
    V("SS", vSs);
    V("SC", vSc);
    V("LT", vLt);
    V("LTF", vLtf);
    V("CL", vCl);
    V("KS", vKs);
    V("GS", vGs);
    V("PL", vPl);
    V("MC", vMc);
    V("RT", vRt);
    V("RN", vRn);
    V("RNA", vRnA);
    V("RNB", vRnB);
    V("RNC", vRnC);
    V("BT", vBt);
    V("ROT", std::to_string(b.rotationEvery));
    if (std::getenv("EXF_RUNDBG")) vDbgSizes.push_back({"HANDLERS", handlers.size()});
    V("HANDLERS", handlers);
    V("PKV", std::to_string(b.poolKey));
    V("SIDX", std::to_string(b.stringsIdx));
    V("PFQ", std::to_string(b.probeEvery));
    V("SBX", vSbx);
    V("SIX", vSix);
    V("MKSBX", vMk2);
    V("VD2", vV2);
    V("PPV", vPv);
    std::string fakeboot = " ";
    for (const auto& fk : b.bootFakes) {
        const std::string fp = N();
        const std::string fr = N();
        char lit[48];
        std::snprintf(lit, sizeof(lit), "%.17g", fk.second);
        fakeboot += "do local " + fp + "=" + vPl + "(" + std::to_string(fk.first) + "," + vIst +
                    ") local " + fr + "=" + vMc + "(" + fp + ",{})() if " + fr + "~=" + lit +
                    " then " + vWp + "() end end ";
    }
    V("FAKEBOOT", fakeboot);
    V("TW", vTw);
    V("AN2", vAn2);
    V("AN3", vAn3);
    V("AN", vAn);
    V("CRA", vCra);
    V("UV0", vUv0);
    V("JR", vJr);
    V("BL", b.bLayer ? "1" : "0");
    V("ISAB", std::getenv("EXF_NO_ISAB") ? "0" : "1");
    V("IKP", std::to_string(g_bc.ikP));
    V("IKV1", std::to_string(g_bc.ikV1));
    V("IKV2", std::to_string(g_bc.ikV2));
    V("IK4", std::to_string(g_bc.ik4));
    V("IK5", std::to_string(g_bc.ik5));
    V("IK6", std::to_string(g_bc.ik6));
    V("IKO", std::to_string(g_bc.ikO));
    V("IKB", std::to_string(g_bc.ikB));
    V("IKS", std::to_string(g_bc.ikS));
    V("FNP", fNp);
    V("FVA", fVa);
    V("FUV", fUv);


    {


        bool frPool = std::getenv("EXF_FRPOOL") != nullptr;
        const std::string Pn = noRen ? "P" : idMap.at("P");
        const std::string rn = noRen ? "r" : idMap.at("r");
        if (frPool) {


            const std::string pln = N();
            const std::string inn = N();
            V("FRPOOL_POP",
              " do\n"
              "  local " + pln + "=" + Pn + "[" + fPol + "]\n"
              "  " + rn + "=" + pln + "[#" + pln + "]\n"
              "  if " + rn + " then " + pln + "[#" + pln + "]=nil else " + rn + "={} end\n"
              "  for " + inn + "=1," + Pn + "[" + fPsp + "] do " + rn + "[" + inn + "]=nil end\n"
              " end\n");
            V("FRPOOL_PUSH",
              " do local " + pln + "=" + Pn + "[" + fPol + "] if #" + pln + "<2 then " + pln +
              "[#" + pln + "+1]=" + rn + " end end\n");
        } else {
            V("FRPOOL_POP", " " + rn + "={}\n");
            V("FRPOOL_PUSH", "");
        }
    }
    V("FPOL", fPol);
    V("FPSP", fPsp);
    V("FK", fK);
    V("FKS", fKs);
    V("FKCT", fKct);
    V("FPR", fPr);
    V("CCB", vCcb);
    V("KSBB", vKsb);
    V("KSBB1", vKsb1);
    V("KCT", vKct);
    V("KCD", vKcd);
    V("FCO", fCo);
    V("FFL", fFl);
    V("FKD", fKid);
    V("FKE", fKe);
    V("FNR", fNr);
    V("FRB", fRb);
    V("FDM", fDm);
    V("FLD", fLd);
    V("FJT", fJt);
    V("FM0", fM0);
    V("FMP", fMp);
    if (std::getenv("EXF_RUNDBG")) vDbgSizes.push_back({"KVM", kvm.size()});
    V("KVM", kvm);
    V("STT", kSt);
    V("STT2", kS2);
    V("KVMR", kKvmr);
    V("KVMR2", kR2);
    V("KPS", std::to_string(b.kPS));
    V("KPK", std::to_string(b.kPK));
    V("MV", vMv);
    V("CM", vCm);
    V("VE", vXe);
        V("FVE", fVe);
    V("FVC", fVc);
    V("FRW", fRw);
    V("FLN", fLn);
    V("FOF", fOf);
    V("FCC", fCc);
    V("FBK", fBk);
    V("FLS", fLs);
    V("FLC", fLcx);
    V("FCK", fCk3);
    V("FDQ", fDq);
    V("FTP", fTp);
    V("FTN", fTn);
    V("FPH", fPh);
    V("FEP", fEp);
    V("FAFI", fafi);
    V("FAFB", fafb);
    V("FAII", faii);
    V("FW2", fW2);
    V("FW2I", fW2I);
    V("FW3", fW3);
    V("FW3I", fW3I);
    V("FW4", fW4);
    V("FW4F", fW4F);
    V("ST0", vSt0);
                                V("FKSD", fKsd);
    V("SLN", vSln);
    V("SRP", vSrp);
    V("SEL", vSel);
            V("FCM", fCm);
    V("FCE", fCe);
    V("CLSID", std::to_string(b.opId[(std::size_t)VOP_CLOSURE]));
    V("TRP", vTrp);
    V("FIB", fIb);
    {
        auto rn = [&](const std::string& nm) -> std::string {
            auto it = idMap.find(nm);
            return it != idMap.end() ? it->second : nm;
        };
        auto bn2 = [&](int idx) -> std::string {
            return idx == 19 ? rn("b19d") : rn("b" + std::to_string(idx));
        };
        static const char* hkv[6] = {"kv", "kvB", "kv3", "kv4", "kv5", "kv6"};
        static const char* hav[6] = {"", "a2v", "a3v", "a4v", "a5v", "a6v"};
        static const char* hbv[6] = {"b2v", "b2v2", "b3v2", "b4v2", "b5v2", "b6v2"};
        static const char* hcv[6] = {"c2v", "c2v2", "c3v2", "c4v2", "c5v2", "c6v2"};
        std::string rHkv[6], rHav[6], rHbv[6], rHcv[6];
        for (int s6 = 0; s6 < 6; ++s6) {
            rHkv[s6] = rn(hkv[s6]);
            rHav[s6] = rn(hav[s6]);
            rHbv[s6] = rn(hbv[s6]);
            rHcv[s6] = rn(hcv[s6]);
        }
        const std::string rL = rn("L");
        const std::string rIsaB = rn("isaB");
        const std::string rKm = rn("km");
        const std::string rKu = rn("ku");
        const std::string rA = rn("a");
        std::string hexaln, hexdec, hexxor;
        const std::string clsid = std::to_string(b.opId[(std::size_t)VOP_CLOSURE]);
        const size_t hn = b.hexaK.size() < 8 ? b.hexaK.size() : 8;
        for (size_t hk = 0; hk < hn; ++hk) {
            const int d6 = b.hexaK[hk];
            const int layId = (int)VL_HEXAN + (int)hk;
            int len = 1;
            int pos = 3;
            std::string body = " " + rA + "=" + bn2(2) + " ";
            for (int s6 = 0; s6 < 6; ++s6) {
                const int t6 = (d6 >> (2 * s6)) & 3;
                len += 1;
                if (s6 > 0) {
                    body += rHav[s6] + "=" + bn2(pos) + " ";
                    pos += 1;
                }
                if (t6 == 0) {
                    body += rHbv[s6] + "=" + bn2(pos) + " " + rHcv[s6] + "=" +
                            bn2(pos + 1) + " ";
                    pos += 2;
                    len += 2;
                } else if (t6 == 1) {
                    body += rHkv[s6] + "=" + rKu + "(((" + rIsaB + "==1 and (" +
                            bn2(pos) + "+" + bn2(pos + 1) + "*256) or (" + bn2(pos) + "*256+" +
                            bn2(pos + 1) + "))), " + rKm + ") ";
                    pos += 2;
                    len += 2;
                } else {
                    body += rHbv[s6] + "=" + bn2(pos) + " " + rHkv[s6] +
                            "=" + rKu + "(((" + rIsaB + "==1 and (" + bn2(pos + 1) + "+" +
                            bn2(pos + 2) + "*256) or (" + bn2(pos + 1) + "*256+" + bn2(pos + 2) +
                            "))), " + rKm + ") ";
                    pos += 3;
                    len += 3;
                }
            }
            hexaln += vMw + "[" + std::to_string(layId) + "]=" + std::to_string(len) + "\n";
            hexdec += "elseif " + rL + "==" + std::to_string(layId) + " then\n" + body + "\n";
            std::string xorb;
            for (int s6 = 0; s6 < 6; ++s6) {
                if (((d6 >> (2 * s6)) & 3) != 0)
                    xorb += rHkv[s6] + "=" + vKx2 + "(" + rHkv[s6] + "," +
                            rn("kmv") + ") ";
            }
            if (!xorb.empty())
                hexxor += "if " + rL + "==" + std::to_string(layId) + " and " + rn("op") + "~=" + clsid +
                          " then " + xorb + " end\n";
        }
        V("HEXALN", hexaln);
        V("HEXDEC", hexdec);
        V("HEXXOR", hexxor);
        static const char* qkv[9] = {"kv", "kvB", "kv3", "kv4", "kv5", "kv6", "kv7", "kv8", "kv9"};
        static const char* qav[9] = {"", "a2v", "a3v", "a4v", "a5v", "a6v", "a7v", "a8v", "a9v"};
        static const char* qbv[9] = {"b2v", "b2v2", "b3v2", "b4v2", "b5v2", "b6v2", "b7v2", "b8v2", "b9v2"};
        static const char* qcv[9] = {"c2v", "c2v2", "c3v2", "c4v2", "c5v2", "c6v2", "c7v2", "c8v2", "c9v2"};
        std::string rQkv[9], rQav[9], rQbv[9], rQcv[9];

        for (int s7 = 0; s7 < 9; ++s7) {
            rQkv[s7] = rn(qkv[s7]);
            rQav[s7] = rn(qav[s7]);
            rQbv[s7] = rn(qbv[s7]);
            rQcv[s7] = rn(qcv[s7]);
        }
        std::string qpln, qpdec, qpxor;
        auto genWindow = [&](int layId, int desc, int nslots) {
            int len = 1;
            int pos = 3;
            std::string body = " " + rA + "=" + bn2(2) + " ";
            for (int s7 = 0; s7 < nslots; ++s7) {
                const int t7 = (desc >> (2 * s7)) & 3;
                len += 1;
                if (s7 > 0) {
                    body += rQav[s7] + "=" + bn2(pos) + " ";
                    pos += 1;
                }
                if (t7 == 0) {
                    body += rQbv[s7] + "=" + bn2(pos) + " " + rQcv[s7] + "=" +
                            bn2(pos + 1) + " ";
                    pos += 2;
                    len += 2;
                } else if (t7 == 1) {
                    body += rQkv[s7] + "=" + rKu + "(((" + rIsaB + "==1 and (" +
                            bn2(pos) + "+" + bn2(pos + 1) + "*256) or (" + bn2(pos) +
                            "*256+" + bn2(pos + 1) + "))), " + rKm + ") ";
                    pos += 2;
                    len += 2;
                } else {
                    body += rQbv[s7] + "=" + bn2(pos) + " " + rQkv[s7] +
                            "=" + rKu + "(((" + rIsaB + "==1 and (" + bn2(pos + 1) + "+" +
                            bn2(pos + 2) + "*256) or (" + bn2(pos + 1) + "*256+" +
                            bn2(pos + 2) + "))), " + rKm + ") ";
                    pos += 3;
                    len += 3;
                }
            }
            qpln += vMw + "[" + std::to_string(layId) + "]=" + std::to_string(len) + "\n";
            qpdec += "elseif " + rL + "==" + std::to_string(layId) + " then\n" + body + "\n";
            std::string xorb;
            for (int s7 = 0; s7 < nslots; ++s7) {
                if (((desc >> (2 * s7)) & 3) != 0)
                    xorb += rQkv[s7] + "=" + vKx2 + "(" + rQkv[s7] + "," +
                            rn("kmv") + ") ";
            }
            if (!xorb.empty())
                qpxor += "if " + rL + "==" + std::to_string(layId) + " and " + rn("op") + "~=" +
                         clsid + " then " + xorb + " end\n";
        };
        const size_t qn7 = b.quadK.size() < 8 ? b.quadK.size() : 8;
        for (size_t qk = 0; qk < qn7; ++qk)
            genWindow((int)VL_QUAD0 + (int)qk, b.quadK[qk], 4);
        const size_t pn7 = b.pentaK.size() < 8 ? b.pentaK.size() : 8;
        for (size_t pk = 0; pk < pn7; ++pk)
            genWindow((int)VL_PENTA0 + (int)pk, b.pentaK[pk], 5);
        const size_t sn7 = b.septaK.size() < 8 ? b.septaK.size() : 8;
        for (size_t sk = 0; sk < sn7; ++sk)
            genWindow((int)VL_SEPTAN + (int)sk, b.septaK[sk], 7);
        const size_t on7 = b.octaK.size() < 8 ? b.octaK.size() : 8;
        for (size_t ok = 0; ok < on7; ++ok)
            genWindow((int)VL_OCTAN + (int)ok, b.octaK[ok], 8);
        const size_t nn7 = b.nonaK.size() < 7 ? b.nonaK.size() : 7;
        for (size_t nk = 0; nk < nn7; ++nk)
            genWindow((int)VL_NONAN + (int)nk, b.nonaK[nk], 9);
        if (std::getenv("EXF_QPDBG")) {
            static std::ofstream qf("/tmp/qpdec.txt", std::ios::trunc);
            qf << "NAMES:";
            for (int s7 = 0; s7 < 8; ++s7)
                qf << " [" << qkv[s7] << "->" << rQkv[s7] << "] [" << qav[s7] << "->"
                   << rQav[s7] << "] [" << qbv[s7] << "->" << rQbv[s7] << "] ["
                   << qcv[s7] << "->" << rQcv[s7] << "]";
            qf << "\nDESCS:";
            for (size_t qk = 0; qk < b.quadK.size(); ++qk)
                qf << " Q" << qk << "=" << b.quadK[qk];
            for (size_t pk = 0; pk < b.pentaK.size(); ++pk)
                qf << " P" << pk << "=" << b.pentaK[pk];
            for (size_t sk = 0; sk < b.septaK.size(); ++sk)
                qf << " S" << sk << "=" << b.septaK[sk];
            for (size_t ok2 = 0; ok2 < b.octaK.size(); ++ok2)
                qf << " O" << ok2 << "=" << b.octaK[ok2];
            qf << "\nBODY:" << qpdec;
        }
        V("QPSLN", qpln);
        V("QPDEC", qpdec);
        V("QPXOR", qpxor);
    }
    V("RUNDBG", std::getenv("EXF_RUNDBG") ? "1" : "0");
    V("RDBG", std::getenv("EXF_RUNDBG") ? "1" : "0");
    V("PNMPRT", nmRef("print"));
    V("MWLN", vMw);
    V("MWLN9", vMwln9);
    double v1 = tick2();
    if (timing2) {
        std::fprintf(stderr, "TIME5 Vcalls=%.1f\n", v1 - v0);
    }
    V("CK3", vCk3);
    V("KEP", vKep);
    V("K9", vK9);
    V("A9", vA9);
    V("LA9", vLa9);
    V("LB9", vLb9);

    std::string pinInit;
    {
        static const char* pinned[] = {
            "print", "string", "math", "table", "select", "unpack",
            "pairs", "ipairs", "next", "type", "tostring", "tonumber",
            "rawget", "rawset", "rawequal", "setmetatable", "getmetatable",
            "pcall", "xpcall", "error", "assert"
        };
        const std::string q9n = N(), t9n = N();
        std::unordered_set<std::string> pinnedSeen;
        pinInit = "local " + vPin + "={} do local " + q9n + "=" + vEnv + " local " + t9n + "=" + vPin + "\n";
        for (const char* nm : pinned) {
            std::string e = nmRef(nm);
            pinInit += t9n + "[" + e + "]=" + q9n + "[" + e + "]\n";
            pinnedSeen.insert(nm);
        }
        for (const std::string& nm : b.pinNames) {
            if (pinnedSeen.count(nm)) continue;
            pinnedSeen.insert(nm);
            std::string e = nmRef(nm);
            pinInit += t9n + "[" + e + "]=" + q9n + "[" + e + "]\n";
        }
        pinInit += "end\n";
    }
    V("PININI", pinInit);

    {
        std::string pkLit = "\"";
        const std::uint8_t* pkB = ed25519::publisherPubkey();
        for (int i = 0; i < 32; ++i) {
            pkLit += "\\";
            pkLit += std::to_string((unsigned)pkB[i]);
        }
        pkLit += "\"";

        if (b.sig.empty()) {
            V("SIGEAGER", "");
            V("SGF", "0");
            V("SIGCHK", "");
        } else {

            std::string sg85 = b85Encode(b.sig, alpha);
            std::string lic85 = b85Encode(b.licSeal, alpha);
            const std::string kw9 = N(), n19 = N(), s99 = N(), f99 = N(), c19 = N();
            std::string eager =
                vK + "[8]=" + vD8 + "(\"" + sg85 + "\")\n"
                "if not " + vK + "[8] or #" + vK + "[8]~=64 then " + vWpe + "() end\n"
                + vK + "[11]=" + vD8 + "(\"" + lic85 + "\")\n"
                "if not " + vK + "[11] or #" + vK + "[11]~=16 then " + vWpe + "() end\n"
                "local " + kw9 + "={}\n"
                "for " + c19 + "=1,8 do " + kw9 + "[" + c19 + "]=" + vByt + "(" + pkLit + ",(" +
                c19 + "-1)*4+1)*16777216+" + vByt + "(" + pkLit + ",(" + c19 + "-1)*4+2)*65536+" +
                vByt + "(" + pkLit + ",(" + c19 + "-1)*4+3)*256+" + vByt + "(" + pkLit + ",(" +
                c19 + "-1)*4+4) end\n"
                "local " + s99 + "=" + vKsb + "(" + kw9 + "," + vByt + "(" + vK +
                "[11],1)*16777216+" + vByt + "(" + vK + "[11],2)*65536+" + vByt + "(" + vK +
                "[11],3)*256+" + vByt + "(" + vK + "[11],4),0,64)\n"
                "for " + c19 + "=1,64 do if " + s99 + "[" + c19 + "]~=" + vByt + "(" + vK +
                "[8]," + c19 + ") then " + vWpe + "() end end\n"
                "local " + f99 + "=0\n"
                "for " + c19 + "=1,64 do " + f99 + "=(" + f99 + "*33+" + s99 + "[" + c19 +
                "]*(" + c19 + "%7+3)+" + c19 + ")%4294967296 end\n"
                + f99 + "=(" + f99 + "*" + std::to_string(g_bc.cmM2) + "+" +
                std::to_string(g_bc.ivM2) + ")%4294967296\n"
                + vK + "[10]=" + f99 + "\n";
            V("SIGEAGER", eager);
            V("SGF", "((" + vK + "[10]+" + vK + "[7])%2147483647)");
            V("SIGCHK", "local " + f99 + "=0 for " + c19 + "=1,64 do " + f99 + "=(" + f99 +
                        "*33+" + vByt + "(" + vK + "[8]," + c19 + ")*(" + c19 + "%7+3)+" + c19 +
                        ")%4294967296 end " + f99 + "=(" + f99 + "*" +
                        std::to_string(g_bc.cmM2) + "+" + std::to_string(g_bc.ivM2) +
                        ")%4294967296 if " + f99 + "~=" + vK + "[10] then " + vWp + "() end");
        }
        V("PKS", pkLit);
        V("SGV", vSgv);
        V("X8", vX8);
        V("XRF", vXrf);
    }
    V("PIN", vPin);
    V("FBQ", vFbq);
    V("GNV", vGnv);
    V("SNV", vSnv);

    V("GWR", b.sandboxGlobals ? "" : " " + vEnv + "[nm]=val");
    V("ERR", vErr);
    V("XP", vXp);
    V("VG2", std::to_string(56 + (int)rng.range(160)));

    int vr2 = b.totalInstr / 6;
    if (vr2 < 12) vr2 = 12;
    if (vr2 > 200) vr2 = 200;
    if (std::getenv("EXF_NO_CMVER")) vr2 = 1000000;
    V("VR2", std::to_string(vr2));
    V("HOTTH", std::to_string(4 + (int)rng.range(6)));
    V("HOTM", std::to_string(4 + (int)rng.range(4)));
    V("VR3", std::to_string(vr2 + (vr2 / 3 < 8 ? 8 : vr2 / 3)));
    V("CMK", std::to_string(b.rotationEvery >= 4096 ? 2 : 6));
    static const int kRraCandidates[] = {48271, 69621, 210843};
    int rra = kRraCandidates[(int)rng.range(sizeof(kRraCandidates) / sizeof(int))];
    V("RROT", std::to_string(4));
    V("RRA", std::to_string(rra));
    V("RRB", std::to_string((int)(rng.range(1000) * 2)));
    {
        std::string csLit = "{";
        bool f9 = true;
        std::unordered_set<int> doneOps;
        for (auto& cse : csSlots) {
            int canon = cse.first;
            if (canon < 0 || canon >= (int)VOP_COUNT) continue;
            int opid = b.opId[(size_t)canon];
            if (!doneOps.insert(opid).second) continue;
            std::sort(cse.second.begin(), cse.second.end());
            cse.second.erase(std::unique(cse.second.begin(), cse.second.end()), cse.second.end());
            if (!f9) csLit += ",";
            f9 = false;
            csLit += "[" + std::to_string(opid) + "]={";
            for (size_t q = 0; q < cse.second.size(); ++q) {
                if (q) csLit += ",";
                csLit += std::to_string(cse.second[q]);
            }
            csLit += "}";
        }
        csLit += "}";
        V("CSARR", "local " + vCsArr + "=" + csLit);
    V("CSARRV", vCsArr);
    }
    if (std::getenv("EXF_RUNDBG")) {
        vDbgSizes.push_back({"HOTDISP", hotdisp.size()});
        vDbgSizes.push_back({"HOTDISP2", hotdisp2.size()});

    }
    V("HOTDISP", hotdisp);
    V("HOTDISP2", hotdisp2);
    V("HOTDISP3", hotdisp2);
    V("RNS", std::to_string((int)rng.range(3)));
    if (std::getenv("EXF_HOTDBG")) {
        std::ofstream hf("/tmp/hotdisp.txt");
        hf << hotdisp;
    }
    if (std::getenv("EXF_HDBG2")) {
        std::ofstream hd2("/tmp/hotdefs_dbg.txt", std::ios::trunc);
        hd2 << "hotDefs " << hotDefs.size() << "\n";
        for (const HotDef& h : hotDefs)
            hd2 << "  opid=" << h.opid << " canon=" << canonicalOf[(size_t)h.opid]
                << " freq=" << freqOfOpid(h.opid) << "\n";
        hd2 << "program canons (freq>0) missing from chain:\n";
        for (int c4 = 0; c4 < VOP_DECOY0; ++c4) {
            if (b.opFreq[(size_t)c4] <= 0) continue;
            int wop = b.opId[(size_t)c4];
            bool inChain = false;
            for (const HotDef& h : hotDefs) if (h.opid == wop) { inChain = true; break; }
            if (!inChain)
                hd2 << "  canon=" << c4 << " opid=" << wop << " freq=" << b.opFreq[(size_t)c4] << "\n";
        }
        hd2 << "window canons in program:\n";
        for (int c4 = VOP_SEPTAN; c4 < VOP_COUNT; ++c4) {
            if (b.opFreq[(size_t)c4] <= 0) continue;
            int wop = b.opId[(size_t)c4];
            bool inChain = false;
            for (const HotDef& h : hotDefs) if (h.opid == wop) { inChain = true; break; }
            hd2 << "  canon=" << c4 << " opid=" << wop << " freq=" << b.opFreq[(size_t)c4]
                << " inChain=" << (inChain ? 1 : 0) << "\n";
        }
        hd2 << "FULLMAP\n";
        for (int c4 = 0; c4 < VOP_COUNT; ++c4) {
            int wop = b.opId[(size_t)c4];
            bool inChain = false;
            for (const HotDef& h : hotDefs) if (h.opid == wop) { inChain = true; break; }
            hd2 << "  c=" << c4 << " op=" << wop << " f=" << b.opFreq[(size_t)c4]
                << " ic=" << (inChain ? 1 : 0) << "\n";
        }
    }

    auto minifyOut = [](const std::string& s) {
        auto idch = [](char x) {
            return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
                   (x >= '0' && x <= '9') || x == '_';
        };
        std::string o;
        o.reserve(s.size());
        bool inStr = false;
        char q = 0;
        size_t i = 0;
        while (i < s.size()) {
            if (inStr) {
                size_t j = i;
                while (j < s.size()) {
                    char c = s[j];
                    if (c == '\\') {
                        j += 2;
                        continue;
                    }
                    if (c == q) {
                        ++j;
                        break;
                    }
                    ++j;
                }
                if (j > s.size()) j = s.size();
                o.append(s, i, j - i);
                i = j;
                if (i > 0 && i <= s.size() && s[i - 1] == q) inStr = false;
                continue;
            }
            char c = s[i];
            if (c == '"' || c == '\'') {
                inStr = true;
                q = c;
                o.push_back(c);
                ++i;
                continue;
            }
            if (c == '-' && i + 1 < s.size() && s[i + 1] == '-') {

                while (i < s.size() && s[i] != '\n') ++i;
                continue;
            }
            if (c == '\n') {
                size_t j = i + 1;
                while (j < s.size() && (s[j] == ' ' || s[j] == '\t')) ++j;
                char prev = o.empty() ? ' ' : o.back();
                char next = (j < s.size()) ? s[j] : ' ';
                if (idch(prev) && idch(next)) o.push_back(' ');
                i = j;
                continue;
            }
            size_t j = i;
            while (j < s.size()) {
                char d = s[j];
                if (d == '"' || d == '\'' || d == '\n') break;
                ++j;
            }
            o.append(s, i, j - i);
            i = j;
        }
        return o;
    };

    auto subst = [&](const std::string& t) {
        std::string o;
        o.reserve(t.size() + t.size() / 4 + 4096);
        std::unordered_map<std::string, std::string> map(vars.begin(), vars.end());
        size_t pos = 0;
        while (pos < t.size()) {
            size_t at = t.find('@', pos);
            if (at == std::string::npos) {
                o += t.substr(pos);
                break;
            }
            o += t.substr(pos, at - pos);
            size_t end = t.find('@', at + 1);
            if (end == std::string::npos) {
                o += t.substr(at);
                break;
            }
            std::string key = t.substr(at + 1, end - at - 1);
            auto it = map.find(key);
            if (it != map.end()) {
                o += it->second;
                pos = end + 1;
            } else {
                if (std::getenv("EXF_SUBDBG"))
                    std::fprintf(stderr, "SUBMISS key=%s ctx=%s\n", key.c_str(),
                                 t.substr(at > 60 ? at - 60 : 0, 100).c_str());
                o += '@';
                pos = at + 1;
            }
        }
        return o;
    };

    double e3 = tick2();
    double m4 = tick2();
    V("D1", vD1n);
    V("TFN", vTfn);
    V("TTB", vTtb);
    V("GTB", vGtb);
    V("GTF", vGtf);
    V("APC", vApc);
    V("TFNX", d1chain("function"));
    V("TTBX", d1chain("table"));
    V("TSTX", d1chain("string"));
    V("TST", vTst);
    V("LDXIDX", nmRef("ldexp"));
    V("TBLFE", vEnv + "[" + d1chain("table") + "]");
    V("CATFE", vTbl + "[" + d1chain("concat") + "]");
    V("MTHFE", vEnv + "[" + d1chain("math") + "]");
    V("FLRFE", vMth + "[" + d1chain("floor") + "]");
    V("ERRFE", vEnv + "[" + d1chain("error") + "]");
    V("NXTFE", vEnv + "[" + d1chain("next") + "]");
    V("GMTFE", vEnv + "[" + d1chain("getmetatable") + "]");
    V("XPFE", vEnv + "[" + d1chain("xpcall") + "]");
    {
        auto gcond = [&](const std::string& var, bool isFn, int form) -> std::string {
            const std::string& tl = isFn ? vTfn : vTtb;
            const std::string& gt = isFn ? vGtf : vGtb;
            switch (form) {
                case 0: return "type(" + var + ")~=" + tl;
                case 1: return "type(" + var + ")==" + tl;
                case 2: return "not(type(" + var + ")==" + tl + ")";
                case 3: return "not rawequal(type(" + var + ")," + tl + ")";
                default: return "not " + gt + "[type(" + var + ")]";
            }
        };
        auto gstmt = [&](const std::vector<std::pair<std::string, bool>>& items,
                         int form, bool pos) -> std::string {
            std::string conds;
            for (size_t i = 0; i < items.size(); ++i) {
                if (i) conds += (pos ? " and " : " or ");
                conds += gcond(items[i].first, items[i].second, form);
            }
            if (pos) return "if " + conds + " then else " + vWp + "() end";
            return "if " + conds + " then " + vWp + "() end";
        };
        auto pickF = [&](const std::vector<std::pair<std::string, bool>>& items) -> std::string {
            int form = (int)rng.range(5);
            return gstmt(items, form, form == 1);
        };
        V("GUARD_ENV", pickF({{vEnv, false}}));
        V("GUARD_STRM", pickF({{vStr, false}, {vMth, false}, {vTbl, false}}));
        V("GUARD_FNA", pickF({{vByt, true}, {vChr, true}, {vSub, true}}));
        V("GUARD_FNB", pickF({{vSln, true}, {vSrp, true}, {vCat, true}, {vFlr, true},
                              {vNxt, true}, {vGmt, true}}));
        V("GUARD_TABS", pickF({{vXt, false}, {vAt, false}, {vOt, false}}));
        V("GUARD_SU", pickF({{vSel, true}, {vUpk, true}}));
        V("GUARD_XP", pickF({{vXp, true}}));
        auto buildProbe = [&](const std::string& lv) -> std::string {
            int pn = 3 + (int)rng.range(2);
            int pb[4];
            for (int i = 0; i < pn; ++i) pb[i] = 97 + (int)rng.range(26);
            std::string pa = vChr + "(" + std::to_string(pb[0]);
            for (int i = 1; i < pn; ++i) pa += "," + std::to_string(pb[i]);
            pa += ")";
            std::vector<std::string> ck;
            int pi1 = (int)rng.range(pn);
            ck.push_back(vByt + "(" + pa + "," + std::to_string(pi1 + 1) + ")~=" +
                         std::to_string(pb[pi1]));
            int pi2 = (int)rng.range(pn);
            ck.push_back(vByt + "(" + vChr + "(" + std::to_string(pb[pi2]) + "),1)~=" +
                         std::to_string(pb[pi2]));
            int sA = (int)rng.range(pn - 1);
            int sB = sA + 1 + (int)rng.range(pn - 1 - sA);
            std::string sexp = vChr + "(" + std::to_string(pb[sA]);
            for (int i = sA + 1; i <= sB; ++i) sexp += "," + std::to_string(pb[i]);
            sexp += ")";
            ck.push_back(vSub + "(" + pa + "," + std::to_string(sA + 1) + "," +
                         std::to_string(sB + 1) + ")~=" + sexp);
            ck.push_back(vSln + "(" + pa + ")~=" + std::to_string(pn));
            int rp = 2 + (int)rng.range(2);
            std::string rexp = pa;
            for (int i = 1; i < rp; ++i) rexp += ".." + pa;
            ck.push_back(vSrp + "(" + pa + "," + std::to_string(rp) + ")~=" + rexp);
            int af = 2 + (int)rng.range(97), bf = 1 + (int)rng.range(9);
            ck.push_back(vFlr + "(" + std::to_string(af) + "." + std::to_string(bf) +
                         ")~=" + std::to_string(af));
            int cf = 2 + (int)rng.range(97), df = 1 + (int)rng.range(9);
            ck.push_back(vFlr + "(-" + std::to_string(cf) + "." + std::to_string(df) +
                         ")~=" + std::to_string(-(cf + 1)));
            if (lv == vPb) {
                int j1 = 1 + (int)rng.range(999), j2 = 1 + (int)rng.range(999),
                    j3 = 1 + (int)rng.range(999);
                int sk = 2 + (int)rng.range(2);
                ck.push_back(vSel + "(" + std::to_string(sk) + "," + std::to_string(j1) +
                             "," + std::to_string(j2) + "," + std::to_string(j3) + ")~=" +
                             std::to_string(sk == 2 ? j2 : j3));
            }
            for (size_t i = ck.size(); i > 1; --i) {
                size_t k2 = (size_t)rng.range((std::uint32_t)i);
                std::string tmpc = ck[k2];
                ck[k2] = ck[i - 1];
                ck[i - 1] = tmpc;
            }
            std::string conds;
            for (size_t i = 0; i < ck.size(); ++i) {
                if (i) conds += " or ";
                conds += ck[i];
            }
            std::string body = "local " + lv + "=" + pa + " ";
            if (lv == vPa) {
                body += vK + "[7]=0 ";
                body += vK + "[7]=(" + vK + "[7]*33+(" + vFlr + "(-11.3)))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*33+(" + vFlr + "(64.7)))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*33+(" + vFlr + "(-0.5)))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*33+(" + vByt + "(\"kwz\",2)))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*33+((-7)%3))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*33+(7%(-3)))%4294967296 ";
                body += vK + "[7]=(" + vK + "[7]*" + std::to_string(g_bc.cmM2) + "+" +
                        std::to_string(g_bc.ivM2) + ")%4294967296 ";
            }
            body += "if " + conds + " then " +
                    ((lv == vPb) ? (vWpd + "(st)") : (vWp + "()")) + " end";
            return body;
        };
        V("PROBE_A", buildProbe(vPa));
        V("PROBE_B", buildProbe(vPb));
        auto buildProbeC = [&]() -> std::string {
            const int sA = 331 + (int)rng.range(300);
            const int sM = 61 + (int)rng.range(500);
            const int fm2 = (const int[]){2, 3, 5, 7}[(int)rng.range(4)];
            std::vector<std::string> stmts;
            std::vector<std::string> ck;
            stmts.push_back("local e1=1+(" + vMx + "(" + vK + "[3]+st.nc," + std::to_string(sA) +
                            ")%" + std::to_string(sM) + ")");
            const bool doSwap = rng.chance(0.5);
            int e2m = 0;
            if (doSwap) e2m = 2 + (int)rng.range(29);
            stmts.push_back("r[MR+m+1]=e1");
            stmts.push_back("r[MR+m+2]=r[MR+m+1]");
            if (doSwap) {
                stmts.push_back("local e2=(e1*" + std::to_string(e2m) + "+" +
                                std::to_string((int)rng.range(50)) + ")%" +
                                std::to_string(sM + 1));
                stmts.push_back("r[MR+m+3]=e2");
                stmts.push_back("local t9=r[MR+m+1]");
                stmts.push_back("r[MR+m+1]=r[MR+m+3]");
                stmts.push_back("r[MR+m+3]=t9");
                ck.push_back("r[MR+m+1]~=e2");
                ck.push_back("r[MR+m+3]~=e1");
            } else {
                ck.push_back("r[MR+m+1]~=e1");
            }
            const bool boolEcho = !rng.chance(0.5);
            if (!boolEcho) {
                const int fa = 2 + (int)rng.range(8);
                stmts.push_back("r[MR+m+2]=e1*" + std::to_string(fa + 1) + "-e1*" +
                                std::to_string(fa));
                ck.push_back("r[MR+m+2]~=e1");
            } else {
                stmts.push_back("r[MR+m+2]=(e1%" + std::to_string(fm2) + "==0)");
                ck.push_back("r[MR+m+2]~=(e1%" + std::to_string(fm2) + "==0)");
            }
            for (size_t i2 = ck.size(); i2 > 1; --i2) {
                size_t k2 = (size_t)rng.range((std::uint32_t)i2);
                std::string tmpc = ck[k2];
                ck[k2] = ck[i2 - 1];
                ck[i2 - 1] = tmpc;
            }
            std::string conds;
            for (size_t i2 = 0; i2 < ck.size(); ++i2) {
                if (i2) conds += " or ";
                conds += ck[i2];
            }
            std::string body;
            for (const std::string& stx : stmts) body += stx + " ";
            return "do " + body + "if " + conds + " then " + vWpd + "(st) end end";
        };
        V("PROBE_C", buildProbeC());
        {
            const std::string vDbv = N(), vOcf = N(), vGhf = N(), vGcf = N(),
                vAegQ = N(), vAegT = N(), vAegG = N(),
                vOk9 = N(), vH9 = N(), vC9 = N(), vG9 = N(), vTmp9 = N(),
                vOst9 = N();
            const int aegQ = 37 + (int)rng.range(60);
            const std::string aegQs = std::to_string(aegQ);
            std::string aegisBoot =
                "if st.egD==nil then\n"
                " st.egD=" + vEnv + "[" + vDbgn + "]\n"
                " st.egO=" + vEnv + "[" + vOsn + "]\n"
                " if type(st.egO)==" + vTbtb + " then st.egC=st.egO[" + vClkn + "] or false end\n"
                " if type(st.egD)==" + vTbtb + " then st.egH=st.egD[" + vGhkn + "] or false end\n"
                " st.egG=" + vEnv + "[" + vGcin + "] or false\n"
                " st.egU=" + vEnv + "[" + nmRef("tonumber") + "] or false\n"
                " if type(" + vEnv + "[" + nmRef("math") + "])==" + vTbtb + " then st.egM=" + vEnv + "[" + nmRef("math") + "] end\n"
                " if type(" + vEnv + "[" + nmRef("string") + "])==" + vTbtb + " then st.egS=" + vEnv + "[" + nmRef("string") + "] end\n"
                "end\n";
if (std::getenv("EXF_NOAEGIS")) {
                V("AEGISB", "");
                V("AEGIS", "");
            } else {
                const bool noSwap = std::getenv("EXF_AEG_NOSWAP") != nullptr;
                const bool noHook = std::getenv("EXF_AEG_NOHOOK") != nullptr;
                const bool noClk = std::getenv("EXF_AEG_NOCLK") != nullptr;
                const bool noGc = std::getenv("EXF_AEG_NOGC") != nullptr;
                std::string rt2 = "do\n";
                const std::string dbgSwap = " if st.egD~=nil and type(st.egD)==" + vTbtb + " and not rawequal(" + vEnv + "[" + vDbgn + "],st.egD) then " + vWpd + "(st) end\n";
                const std::string osSwap = " if st.egO~=nil and type(st.egO)==" + vTbtb + " and not rawequal(" + vEnv + "[" + vOsn + "],st.egO) then " + vWpd + "(st) end\n";
                const std::string hookBlk =
                    " if st.egH then\n"
                    "  local " + vOk9 + "," + vH9 + "=pcall(st.egH)\n"
                    "  if " + vOk9 + " and " + vH9 + " and " + vH9 + "~=\"\" then " + vWpd + "(st) end\n"
                    " end\n";
                const std::string clkBlk =
                    "  if st.egC then\n"
                    "   local " + vOk9 + "," + vC9 + "=pcall(st.egC)\n"
                    "   if " + vOk9 + " and type(" + vC9 + ")==" + vTnnm + " then\n"
                    "    if " + vC9 + "~=" + vC9 + " or (st.egT~=nil and " + vC9 + "<st.egT) then " + vWpd + "(st) end\n"
                    "    st.egT=" + vC9 + "\n"
                    "   end\n"
                    "  end\n";
                const std::string gcBlk =
                    "  if st.egG then\n"
                    "   local " + vOk9 + "," + vG9 + "=pcall(st.egG)\n"
                    "   if " + vOk9 + " and type(" + vG9 + ")==" + vTnnm + " then\n"
                    "    if st.egGv~=nil and " + vG9 + ">st.egGv+524288 then " + vWpd + "(st) end\n"
                    "    st.egGv=" + vG9 + "\n"
                    "   end\n"
                    "  end\n";
                const bool noInv = std::getenv("EXF_AEG_NOINV") != nullptr;
                std::string invBlk;
                if (!noInv) {
                    const std::string vIa = N(), vIb = N(), vIc = N(), vId = N(),
                        vIe = N(), vIf = N(), vIg = N(), vIh = N();
                    const std::string numHex = nmRef("0x10");
                    const std::string nmFloor = nmRef("floor");
                    const std::string nmAbs = nmRef("abs");
                    const std::string nmMax = nmRef("max");
                    const std::string nmChar = nmRef("char");
                    const std::string nmByte = nmRef("byte");
                    invBlk =
                        std::string("  if st.egU then\n")
                        + "   local " + vIa + "," + vIb + "=pcall(st.egU," + numHex + ")\n"
                        + "   if " + vIa + " and " + vIb + "~=nil and " + vIb + "~=16 then " + vWpd + "(st) end\n"
                        + "  end\n"
                        + "  if st.egM then\n"
                        + "   local " + vIc + "," + vId + "=pcall(st.egM[" + nmFloor + "],-0.5)\n"
                        + "   if " + vIc + " and " + vId + "~=-1 then " + vWpd + "(st) end\n"
                        + "   local " + vIe + "," + vIf + "=pcall(st.egM[" + nmAbs + "],-7)\n"
                        + "   if " + vIe + " and " + vIf + "~=7 then " + vWpd + "(st) end\n"
                        + "   local " + vIg + "," + vIh + "=pcall(st.egM[" + nmMax + "],3,9)\n"
                        + "   if " + vIg + " and " + vIh + "~=9 then " + vWpd + "(st) end\n"
                        + "  end\n"
                        + "  if st.egS and st.egS[" + nmChar + "] and st.egS[" + nmByte + "] then\n"
                        + "   local is1,is2=pcall(st.egS[" + nmChar + "],75,82)\n"
                        + "   if is1 and type(is2)==" + vTst + " then\n"
                        + "    local it1,it2=pcall(st.egS[" + nmByte + "],is2,1)\n"
                        + "    if it1 and it2~=75 then " + vWpd + "(st) end\n"
                        + "   end\n"
                        + "  end\n";
                }
                rt2 += aegisBoot;
                if (!noSwap) rt2 += dbgSwap;
                if (!noSwap) rt2 += osSwap;
                rt2 += " st.egQ=(st.egQ or 0)+1\n";
                rt2 += " if st.egQ>=" + aegQs + " then\n";
                rt2 += "  st.egQ=0\n";
                if (!noHook) rt2 += hookBlk;
                if (!noClk) rt2 += clkBlk;
                if (!noGc) rt2 += gcBlk;
                rt2 += invBlk;
                rt2 += " end\nend\n";
                V("AEGIS", rt2);
                V("AEGISB", aegisBoot);
            }
            V("KSC1", std::to_string(g_bc.kcs1));
            V("KSC2", std::to_string(g_bc.kcs2));
            V("PDKC", std::to_string(g_bc.kfq));
            V("FJTS", std::getenv("EXF_NOFJT") ? "0" : std::to_string(10000000u + rng.range(80000000u)));
            V("FKMI", std::getenv("EXF_NOFKM") ? "0" : std::to_string(4001u + rng.range(3000u)));
            {
                std::uint32_t fkmB2 = 5002u + rng.range(3000u);
                if (fkmB2 == g_bc.cmM || fkmB2 == g_bc.cmM2) fkmB2 += 7u;
                V("FKMI2", std::getenv("EXF_NOFKM") ? "0" : std::to_string(fkmB2));
            }
            V("FK2", fK2);
            V("FKM", fKm9);
            if (std::getenv("EXF_NOEPOCH")) {
                V("EPOCH", "");
            } else {
                const std::string vEa = N(), vEb = N(), vEc = N(), vEd = N(),
                    vEe = N(), vEf = N(), vEg = N();
                std::string ep =
                    "local " + vEa + "=next(st.pr)\n"
                    " while " + vEa + "~=nil do\n"
                    "  local " + vEb + "=st.pr[" + vEa + "]\n"
                    "  if " + vEb + " then\n";


                if (std::getenv("EXF_NOIVEP") == nullptr)
                    ep += "   if " + vEb + "[" + fClr + "] then " + vEb + "[" + fClr +
                          "]() end\n";
                ep +=
                    "   local " + vEc + "=" + vEb + "[" + fK2 + "]\n"
                    "   local " + vEd + "=" + vEb + "[" + fKm9 + "]\n"
                    "   if " + vEc + " and " + vEd + " then\n"
                    "    local " + vEe + "=" + vMx + "((" + vEb + "[" + fKe + "]+st.nc*" +
                        std::to_string(g_bc.ma) + ")%2147483647," +
                        std::string(std::getenv("EXF_NOFKM") ? "0" : "6323") + ")\n"
                    "    if " + vEe + "<1 then " + vEe + "=" + vEe + "+2147483646 end\n"
                    "    if " + vEe + "~=" + vEd + " then\n"
                    "     for " + vEf + "," + vEg + " in pairs(" + vEc + ") do " + vEc + "[" + vEf + "]=" + vEg + "-" + vEd + "+" + vEe + " end\n"
                    "     " + vEb + "[" + fKm9 + "]=" + vEe + "\n"
                    "    end\n"
                    "    for " + vEf + "," + vEg + " in pairs(" + vEb + "[" + fK + "]) do\n"
                    "     if type(" + vEg + ")==" + vTst + " then " + vEb + "[" + fK + "][" + vEf + "]=nil end\n"
                    "    end\n"
                    "   end\n"
                    "  end\n"
                    "  " + vEa + "=next(st.pr," + vEa + ")\n"
                    " end\n";
                V("EPOCH", ep);
            }
            V("TNNM", vTnnm);
            V("TBTB", vTbtb);
            V("DBGN", vDbgn);
        }
        {
            const std::string lx = idMap.count("ldx") ? idMap["ldx"] : std::string("ldx");
            int form = (int)rng.range(4);
            std::string cond;
            if (form == 0) cond = "not(type(" + lx + ")==" + vTfn + ")";
            else if (form == 1) cond = "not rawequal(type(" + lx + ")," + vTfn + ")";
            else if (form == 2) cond = vGtf + "[type(" + lx + ")]~=1";
            else cond = "type(" + lx + ")~=" + vTfn;
            V("LDXG", "if " + cond + " then " + lx +
                          "=function(m,e) return m*2^e end end");
        }
    }
    if (std::getenv("EXF_RUNDBG")) {
        std::sort(vDbgSizes.begin(), vDbgSizes.end(),
                  [](auto& a, auto& b2) { return a.second > b2.second; });
        for (size_t di = 0; di < vDbgSizes.size() && di < 14; ++di)
            std::fprintf(stderr, "DBG V %-12s %zu\n", vDbgSizes[di].first.c_str(),
                         vDbgSizes[di].second);
    }
    std::string out = subst(tmpl);
    {
        std::string marker = vSel + "=" + vEnv + "[" + vNma + "[1]]";
        size_t split = out.find(marker, 0);
        if (split == std::string::npos) split = out.size();
        std::string sinkCalls[8];
        for (int q6 = 0; q6 < 8; ++q6)
            sinkCalls[q6] = vK + "[6][" + std::to_string(q6 + 1) + "]()";
        for (int a9 = 7; a9 > 0; --a9) {
            size_t b9 = (size_t)rng.range((std::uint32_t)(a9 + 1));
            std::string t99 = sinkCalls[a9];
            sinkCalls[a9] = sinkCalls[b9];
            sinkCalls[b9] = t99;
        }
        const std::string tok = vWp + "()";
        const std::string earlyCall = vWpe + "()";
        auto isId9 = [](char x) {
            return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
                   (x >= '0' && x <= '9') || x == '_';
        };
        std::string o9;
        o9.reserve(out.size() + 256);
        size_t pos9 = 0;
        int si9 = 0;
        bool inStr9 = false;
        char q9 = 0;
        size_t i9 = 0;
        const size_t N9 = out.size();
        auto findTok = [&](size_t from) -> size_t {
            while (from < N9) {
                char ch = out[from];
                if (inStr9) {
                    if (ch == '\\') { from += 2; continue; }
                    if (ch == q9) inStr9 = false;
                    ++from;
                    continue;
                }
                if (ch == '"' || ch == '\'') { inStr9 = true; q9 = ch; ++from; continue; }
                if (ch == tok[0] && from + tok.size() <= N9 &&
                    out.compare(from, tok.size(), tok) == 0) {


                    char pv9 = from ? out[from - 1] : (char)' ';
                    if (isId9(pv9) || pv9 == '.' || pv9 == ':') { ++from; continue; }
                    size_t b9 = from;
                    while (b9 > 0 && (out[b9 - 1] == ' ' || out[b9 - 1] == '\t' ||
                                      out[b9 - 1] == '\n' || out[b9 - 1] == '\r')) --b9;
                    if (b9 >= 8 && out.compare(b9 - 8, 8, "function") == 0) { ++from; continue; }
                    return from;
                }
                ++from;
            }
            return std::string::npos;
        };
        while (true) {
            size_t at9 = findTok(pos9);
            if (at9 == std::string::npos) {
                o9 += out.substr(pos9);
                break;
            }
            o9 += out.substr(pos9, at9 - pos9);
            if (at9 < split) o9 += earlyCall;
            else { o9 += "error(9500" + std::to_string(si9) + ",0)"; ++si9; }
            pos9 = at9 + tok.size();
        }
        out = std::move(o9);
    }
    {
        const std::pair<const char*, const std::string*> stab[] = {
            {"2147483647", &vC31}, {"2147483646", &vC31B},
            {"2147483648", &vC31H}, {"4294967296", &vC32},
            {"16777216", &vC24}, {"8388608", &vC23}, {"65536", &vC16}};
        auto isId = [](char x) {
            return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
                   (x >= '0' && x <= '9') || x == '_';
        };
        std::string o;
        o.reserve(out.size() + out.size() / 8);

        static unsigned char scanHit[256];
        static bool scanHitInit = false;
        if (!scanHitInit) {
            for (int c2 = '0'; c2 <= '9'; ++c2) scanHit[c2] = 1;
            scanHit[(unsigned char)'"'] = 1;
            scanHit[(unsigned char)'\''] = 1;
            scanHitInit = true;
        }
        bool inStr = false;
        char q = 0;
        size_t i = 0;
        while (i < out.size()) {
            if (inStr) {
                o.push_back(out[i]);
                if (out[i] == '\\') {
                    if (i + 1 < out.size()) o.push_back(out[i + 1]);
                    i += 2;
                    continue;
                }
                if (out[i] == q) inStr = false;
                ++i;
                continue;
            }
            size_t j = i;
            while (j < out.size() && !scanHit[(unsigned char)out[j]]) ++j;
            if (j > i) {
                o.append(out, i, j - i);
                i = j;
            }
            if (i >= out.size()) break;
            char c = out[i];
            if (c == '"' || c == '\'') {
                inStr = true;
                q = c;
                o.push_back(c);
                ++i;
                continue;
            }
            if (c >= '0' && c <= '9') {
                size_t j = i;
                while (j < out.size() && out[j] >= '0' && out[j] <= '9') ++j;
                char pv = i > 0 ? out[i - 1] : 0;
                char nx = j < out.size() ? out[j] : 0;
                bool hit = false;
                if (!(pv && (isId(pv) || pv == '.')) &&
                    !(nx && (isId(nx) || nx == '.'))) {
                    std::string tok = out.substr(i, j - i);
                    for (const auto& sp : stab) {
                        if (tok == sp.first) {
                            o += *sp.second;
                            hit = true;
                            break;
                        }
                    }
                }
                if (!hit) o.append(out, i, j - i);
                i = j;
                continue;
            }
            o.push_back(c);
            ++i;
        }
        out.swap(o);
    }
    double e4 = tick2();
    if (timing2) {
        std::fprintf(stderr, "TIME2 blob85+alpha=%.1f renTmpl+handlers=%.1f preSubst=%.1f subst+num=%.1f\n",
                     e1 - e0, e2 - e1, e3 - e2, e4 - e3);
        std::fprintf(stderr, "TIME4 mkdefs->hotdisp=%.1f postToVars=%.1f tblFold=%.1f\n", m1 - e2, m2 - m1, m4 - m3);
    }


    const bool splitOff = std::getenv("EXF_NOSPLIT") != nullptr;


    const bool bootProbe = std::getenv("EXF_BOOTPROBE") != nullptr;
    auto probeStmt = [&](const char* tag) -> std::string {
        if (!bootProbe) return "";
        return std::string("if _G.__xp then _G.__xp(\"") + tag + "\") end ";
    };
    std::string outP2;


    std::string s2EnvName, s2EnvLit;
    g_splitStages = 1;
    {
        const std::string mk = "local " + vSpm + "=0";
        size_t sp = out.find(mk);
        if (!splitOff && sp != std::string::npos) {
            g_splitStages = 2;
            std::string outP1 = probeStmt("p1s") + out.substr(0, sp);
            outP2 = probeStmt("p2s") + out.substr(sp + mk.size());

            auto isIdC = [](char x) {
                return (x >= 'a' && x <= 'z') || (x >= 'A' && x <= 'Z') ||
                       (x >= '0' && x <= '9') || x == '_';
            };


            std::vector<std::string> decl;
            {
                std::unordered_set<std::string> seenD;
                size_t i = 0;
                const std::string kw = "local";
                while ((i = outP1.find(kw, i)) != std::string::npos) {
                    bool leftOk = (i == 0) || !isIdC(outP1[(size_t)(i - 1)]);
                    size_t j = i + kw.size();
                    bool rightOk = j < outP1.size() && !isIdC(outP1[(size_t)j]);
                    if (leftOk && rightOk) {
                        while (j < outP1.size() &&
                               (outP1[(size_t)j] == ' ' || outP1[(size_t)j] == '\t' ||
                                outP1[(size_t)j] == '\n' || outP1[(size_t)j] == '\r'))
                            ++j;
                        if (outP1.compare(j, 8, "function") == 0) {
                            j += 8;
                            while (j < outP1.size() &&
                                   (outP1[(size_t)j] == ' ' || outP1[(size_t)j] == '\t'))
                                ++j;
                            if (j < outP1.size() && isIdC(outP1[(size_t)j])) {
                                size_t k2 = j;
                                while (k2 < outP1.size() && isIdC(outP1[(size_t)k2])) ++k2;
                                std::string nm = outP1.substr(j, k2 - j);
                                if (seenD.insert(nm).second) decl.push_back(nm);
                                j = k2;
                            }
                        } else {
                            bool stop = false;
                            while (!stop) {
                                while (j < outP1.size() &&
                                       (outP1[(size_t)j] == ' ' || outP1[(size_t)j] == '\t' ||
                                        outP1[(size_t)j] == '\n' || outP1[(size_t)j] == '\r'))
                                    ++j;
                                if (j < outP1.size() && isIdC(outP1[(size_t)j])) {
                                    size_t k2 = j;
                                    while (k2 < outP1.size() && isIdC(outP1[(size_t)k2])) ++k2;
                                    std::string nm = outP1.substr(j, k2 - j);
                                    if (seenD.insert(nm).second) decl.push_back(nm);
                                    j = k2;
                                    while (j < outP1.size() &&
                                           (outP1[(size_t)j] == ' ' || outP1[(size_t)j] == '\t'))
                                        ++j;
                                    if (j < outP1.size() && outP1[(size_t)j] == ',') {
                                        ++j;
                                        continue;
                                    }
                                }
                                stop = true;
                            }
                        }
                    }
                    i += kw.size();
                }
            }


            {
                std::unordered_map<std::string, size_t> use;
                size_t i = 0;
                while (i < outP2.size()) {
                    if (isIdC(outP2[(size_t)i])) {
                        size_t j = i;
                        while (j < outP2.size() && isIdC(outP2[(size_t)j])) ++j;
                        std::string nm = outP2.substr(i, j - i);
                        use[nm] += 1;
                        i = j;
                    } else {
                        ++i;
                    }
                }
                std::vector<std::pair<std::string, size_t>> ranked;
                for (const std::string& nm : decl) {
                    auto it = use.find(nm);
                    if (it != use.end()) ranked.push_back({nm, it->second});
                }
                std::sort(ranked.begin(), ranked.end(),
                          [](const auto& a, const auto& b2) { return a.second > b2.second; });


                size_t bodyLocals = 0;
                {
                    size_t i = 0;
                    bool atLineStart = true;
                    while (i < outP2.size()) {
                        char ch = outP2[(size_t)i];
                        if (ch == '\n') {
                            atLineStart = true;
                            ++i;
                            continue;
                        }
                        if (atLineStart && (ch == ' ' || ch == '\t' || ch == '\r')) {
                            ++i;
                            continue;
                        }
                        atLineStart = false;
                        if (ch == 'l' && outP2.compare(i, 5, "local") == 0 &&
                            (i + 5 >= outP2.size() || !isIdC(outP2[(size_t)(i + 5)]))) {

                            size_t j = i + 5;
                            for (;;) {
                                while (j < outP2.size() &&
                                       (outP2[(size_t)j] == ' ' || outP2[(size_t)j] == '\t'))
                                    ++j;
                                if (j < outP2.size() && isIdC(outP2[(size_t)j])) {
                                    ++bodyLocals;
                                    while (j < outP2.size() && isIdC(outP2[(size_t)j])) ++j;
                                    while (j < outP2.size() &&
                                           (outP2[(size_t)j] == ' ' || outP2[(size_t)j] == '\t'))
                                        ++j;
                                    if (j < outP2.size() && outP2[(size_t)j] == ',') {
                                        ++j;
                                        continue;
                                    }
                                }
                                break;
                            }
                        }


                        while (i < outP2.size() && outP2[(size_t)i] != '\n') ++i;
                    }
                }
                size_t cap = bodyLocals + ranked.size() + 12 <= 196
                                 ? ranked.size()
                                 : (196 > bodyLocals + 12 ? 196 - bodyLocals - 12 : 0);
                if ((int)rng.range(100) < 40)
                    std::reverse(ranked.begin(), ranked.end());


                std::string hdr;
                {
                    std::vector<std::string> picks;
                    for (size_t q = 0; q < cap && q < ranked.size(); ++q)
                        picks.push_back(ranked[(size_t)q].first);
                    for (size_t q = picks.size(); q > 1; --q) {
                        size_t j2 = (size_t)rng.range((std::uint32_t)q);
                        std::swap(picks[(size_t)j2], picks[q - 1]);
                    }
                    size_t q = 0;
                    while (q < picks.size()) {
                        size_t g = 1 + (size_t)rng.range(3);
                        if (q + g > picks.size()) g = picks.size() - q;
                        hdr += "local ";
                        for (size_t w = 0; w < g; ++w) {
                            if (w) hdr += ",";
                            hdr += picks[(size_t)(q + w)];
                        }
                        hdr += "=";
                        for (size_t w = 0; w < g; ++w) {
                            if (w) hdr += ",";
                            hdr += picks[(size_t)(q + w)];
                        }
                        hdr += " ";
                        q += g;
                    }
                }


                const std::string vF2 = N(), vLs = N(), vP2s = N(), vFn2 = N();
                std::string footer;
                footer += "local " + vF2 + "=setmetatable({},{__index=" + vEnv + "}) ";
                {
                    std::vector<std::string> ex = decl;
                    for (size_t q = ex.size(); q > 1; --q) {
                        size_t j2 = (size_t)rng.range((std::uint32_t)q);
                        std::swap(ex[(size_t)j2], ex[q - 1]);
                    }
                    for (const std::string& nm : ex)
                        footer += vF2 + "[\"" + nm + "\"]=" + nm + " ";
                }
                footer += "local " + vLs + "=loadstring or load ";
                if (std::getenv("EXF_SPLITDBG")) {
                    std::fprintf(stderr, "SPLITDBG p1=%zu p2=%zu azpack=%zu enc=%zu\n",
                                 outP1.size(), outP2.size(),
                                 azPack(outP2).size(),
                                 enc::compress(outP2, enc::Level::High).size());
                }


                std::string s2Wire = azPack(outP2);
                const bool s2Huff = vHfG.size() > 0;
                if (s2Huff) {
                    const std::uint32_t s2blk =
                        4096 + (std::uint32_t)rng.range(8192);


                    const char* s2fe = std::getenv("EXF_S2FRAME");
                    const std::uint32_t s2Frame =
                        (s2fe && s2fe[0] >= '0' && s2fe[0] <= '1')
                            ? (std::uint32_t)(s2fe[0] - '0')
                            : (std::uint32_t)rng.range(2);
                    s2Wire = huffPack(s2Wire, s2blk, s2Frame);
                }
                const std::string s2Enc = b85Encode(s2Wire, alpha);
                if (std::getenv("EXF_S2DUMP")) {
                    std::ofstream sf2("/tmp/s2enc.txt", std::ios::binary);
                    sf2 << s2Enc;
                    std::ofstream sf3("/tmp/alpha.txt", std::ios::binary);
                    sf3 << alpha;
                    std::ofstream sf4("/tmp/s2wire.bin", std::ios::binary);
                    sf4 << s2Wire;
                }

                s2EnvName = N();
                s2EnvLit = s2Enc;
                footer += probeStmt("s2d0");
                footer += "local " + vP2s + "=" + vIz + "(" +
                          (s2Huff ? vHfG + "(" : "") + vD8 + "(" +
                          s2EnvName + "))" + (s2Huff ? ")" : "") + " ";
                footer += probeStmt("s2d1");
                footer += "local " + vFn2 + "=" + vLs + "(" + vP2s + ") ";
                footer += probeStmt("p2c1");
                footer += "if not " + vFn2 + " then " + vWpe + "() end ";
                footer += "if setfenv then setfenv(" + vFn2 + "," + vF2 + ") end ";
                footer += vP2s + "=nil ";
                footer += probeStmt("p2r0");
                footer += "return " + vFn2 + "(...) ";
                outP1 += footer;
                out = outP1;
            }
        }
    }

    int pick = -1;
    const char* wf = std::getenv("EXF_WRAP");
    if (wf && wf[0] >= '0' && wf[0] <= '4' && wf[1] == '\0') {
        pick = wf[0] - '0';
    } else {
        int roll = (int)rng.range(150);
        pick = roll < 60 ? 0 : roll < 120 ? 1 : roll < 130 ? 2 : roll < 140 ? 3 : 4;
    }

    std::string pre, suf;
    switch (pick) {
        case 0:
            pre = "(function(...)";
            suf = " end)(...)";
            break;
        case 1:
            pre = "return (function(...)";
            suf = " end)(...)";
            break;
        case 2:
        {
            std::string dkEsc = "\"";
            int dkl = 6 + (int)rng.range(7);
            for (int di = 0; di < dkl; ++di) {
                dkEsc += "\\" + std::to_string(97 + (int)rng.range(26));
            }
            dkEsc += "\"";
            pre = "return (table.unpack or unpack)({true," + dkEsc +
                  ",0x41,(function(...)";
            suf = " end)(...)})";
            break;
        }
        case 3:
            pre = "return ({[1]=function(...)";
            suf = " end})[1](...)";
            break;
        default:
            pre = "return {[1]=(function(...)";
            suf = " end)(...)}";
            break;
    }
    int dof = 2 + (int)rng.range(2);
    std::string dop, dcl;
    for (int q = 0; q < dof; ++q) {
        dop += "do ";
        dcl += " end";
    }
    if (std::getenv("EXF_DUMP_TMPL")) {
        std::ofstream td("/tmp/tmpl_dump.lua");
        td << out;
    }
    out = pre + "\n" + dop + "\n" + out + "\n" + dcl + "\n" + suf;
    double e5 = tick2();
    if (!std::getenv("EXF_NOTEX")) out = vmTexture(out, rng);
    double e6 = tick2();
    if (std::getenv("EXF_DUMP_TEX")) {
        std::ofstream td("/tmp/tex_dump.lua");
        td << out;
    }
    if (std::getenv("EXF_RAWOUT")) return out;
    std::string fin = minifyOut(out);
    double e7 = tick2();
    if (!std::getenv("EXF_NOGENESIS")) {
        {
            std::unordered_set<std::string> genSeen;
            for (const GenHole& h : genHoles) genSeen.insert(h.dec);
            auto addHole = [&](std::uint32_t v) {
                std::string dec = std::to_string(v);
                if (dec.size() < 4 || v >= 2147483647u) return;
                if (genSeen.count(dec)) return;
                genSeen.insert(dec);
                genHoles.push_back({v, dec, (int)genHoles.size() + 1});
            };
            addHole(junk);
            addHole(g_bc.ma); addHole(g_bc.mb); addHole(g_bc.mc);
            addHole(g_bc.md); addHole(g_bc.me); addHole(g_bc.m4);
            addHole(g_bc.sa); addHole(g_bc.sb); addHole(g_bc.sc);
            addHole(g_bc.sd); addHole(g_bc.pr); addHole(g_bc.ckW);
            addHole(g_bc.ckA); addHole(g_bc.cmM); addHole(g_bc.cmM2);
            addHole(g_bc.ivM2); addHole(g_bc.sfM);
            addHole(gWmLG); addHole(gWmLC); addHole(gWmCmm);
            addHole(gWmP7); addHole(gWmSeal); addHole(wpev);
            addHole(b.nsf);
        }
        fin = genesisHolePass(fin, genHoles, genHoleFn);
        double e8 = tick2();
        fin = emitGenesisFile(fin, genHoles, genHoleFn, s2EnvName, s2EnvLit,
                              ng, rng);
        double e9 = tick2();
        if (timing2)
            std::fprintf(stderr,
                         "TIME8 pre+tex=%.1f minify=%.1f hole=%.1f genfile=%.1f\n",
                         e6 - e5, e7 - e6, e8 - e7, e9 - e8);
    }
    return fin;
}

}
}
