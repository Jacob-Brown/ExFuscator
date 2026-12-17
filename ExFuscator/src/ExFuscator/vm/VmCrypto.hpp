/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"

namespace astra {
namespace vm {

constexpr std::uint32_t kMod31 = 2147483647u;
constexpr std::uint32_t kMask24 = 16777216u;
constexpr std::uint32_t kMask16 = 65536u;

inline std::uint32_t g_sigFold = 0u;


inline std::uint32_t g_envProbeFold = 0u;
inline std::uint64_t g_envSumExpected = 0u;


inline int g_splitStages = 0;

struct BuildConsts {
    std::uint32_t m4;
    std::uint32_t ma;
    std::uint32_t mb;
    std::uint32_t mc;
    std::uint32_t md;
    std::uint32_t me;
    std::uint32_t sa;
    std::uint32_t sb;
    std::uint32_t sc;
    std::uint32_t sd;
    std::uint32_t pr;
    std::uint32_t ckW;
    std::uint32_t ckA;
    std::uint32_t cmM;
    std::uint32_t ivM;
    std::uint32_t s4a;
    std::uint32_t s4b;
    std::uint32_t va;
    std::uint32_t vb2;
    std::uint32_t vc;
    std::uint32_t vd2;
    std::uint32_t cmM2;
    std::uint32_t ivM2;
    std::uint32_t sfM;
    std::uint32_t ikP;
    std::uint32_t ikV1;
    std::uint32_t ikV2;
    std::uint32_t ik4;
    std::uint32_t ik5;
    std::uint32_t ik6;
    std::uint32_t ikO;
    std::uint32_t ikB;
    std::uint32_t ikS;
    std::uint32_t bc1;
    std::uint32_t bc2;
    std::uint32_t bc3;
    std::uint32_t bc4;
    std::uint32_t bc5;
    std::uint32_t bc6;
    std::uint32_t bc7;
    std::uint32_t wm1;
    std::uint32_t wm2;


    std::uint32_t lmS;
    std::uint32_t lmOrd;
    std::uint32_t lmMode;
    std::uint32_t lmKxb;
    std::uint32_t mxTail;
    std::uint32_t mxKxb;


    std::uint32_t kcb;
    std::uint32_t kcbS;
    std::uint32_t px1;
    std::uint32_t px2;
    std::uint32_t smx;
    std::uint32_t sbx;
    std::uint32_t kfq;
    std::uint32_t kcs1;
    std::uint32_t kcsS;
    std::uint32_t kcs2;
    std::uint32_t als;
    std::uint32_t gk1;
    std::uint32_t gk2;
    std::uint32_t jmA;
    std::uint32_t jmB;
    std::uint32_t jmC;


    std::uint32_t jmF;
    std::uint32_t jmD;
    std::uint32_t jmE;


    std::uint32_t r4m1;
    std::uint32_t r4m2;
    std::uint32_t r4m3;
    std::uint32_t r4c1;
    std::uint32_t r4cS;
    std::uint32_t r4cb;
    std::uint32_t r4cbS;
    std::uint32_t r4g1;
    std::uint32_t r4gS;
    std::uint32_t r4gb;
    std::uint32_t r4gbS;
    std::uint32_t r4gc;
    std::uint32_t r4n1;
    std::uint32_t r4nS;
    std::uint32_t r4nb;
    std::uint32_t r4nbS;
    std::uint32_t r4t1;
    std::uint32_t r4tS;
    std::uint32_t r4tb;
    std::uint32_t r4tbS;
    std::uint32_t r4drop;


    std::uint32_t evm;
    std::uint32_t envA;
    std::uint32_t envB;
    std::uint32_t envC;
    std::uint32_t envXk;
    std::uint32_t envDqn;
    std::uint32_t envDqs;


    std::uint32_t ccB;
    std::uint32_t ccS;
    std::uint32_t ccM;
    std::uint32_t ccMS;
    std::uint32_t ccNS;
    std::uint32_t ccE;
};

inline BuildConsts g_bc = {
    16807u, 2654435761u, 48271u, 40503u, 40507u,
    9113823u, 911382u, 911383u, 77003u, 911u, 1000003u,
    89u, 3u, 33u, 1u, 33u, 7u, 3u, 5u, 7u, 11u,
    40503u, 7u, 40507u,
    5013u, 776u, 887u, 7173u, 9451u, 5177u, 6161u, 6263u, 9753u,
    7u, 13u, 97u, 4u, 7u, 3u, 5u, 6151u, 99991u,

    7u, 0u, 0u, 85u, 0u, 85u,

    830u, 7u, 911u, 913u, 707u, 555u, 368251u, 4711021u, 97u, 613566757u,
    404u, 2654435u, 131u, 97u, 13u, 29u,

    1047291u, 786431u, 524287u, 8191u, 6151u, 50107u, 97u,
    60311u, 131u, 70433u, 89u, 40507u,
    90211u, 173u, 80113u, 149u,
    40127u, 191u, 30109u, 107u, 768u,

    40503u, 911382u, 911383u, 77003u, 911u, 4500u, 911382u,

    911382u, 7u, 40503u, 173u, 2654435u, 40507u};

inline std::uint32_t rnd31(std::uint32_t& st, std::uint32_t lo, std::uint32_t hi) {
    st = (std::uint32_t)(((std::uint64_t)st * 1103515245ull + 12345ull) % 2147483647ull);
    if (st < 1u) st += 2147483646u;
    std::uint64_t span = (std::uint64_t)hi - lo + 1ull;
    return (std::uint32_t)(lo + (std::uint64_t)st % span);
}

inline std::uint32_t powmod31(std::uint64_t b, std::uint64_t e) {
    std::uint64_t r = 1;
    b %= kMod31;
    while (e) {
        if (e & 1ull) r = r * b % kMod31;
        b = b * b % kMod31;
        e >>= 1;
    }
    return (std::uint32_t)r;
}

inline std::uint32_t sigFold64(const std::string& seal) {
    std::uint64_t f = 0;
    for (size_t i = 0; i < 64; ++i)
        f = (f * 33ull + (std::uint64_t)(std::uint8_t)seal[i] *
             (std::uint64_t)((i + 1) % 7 + 3) + (std::uint64_t)(i + 1)) % 4294967296ull;
    f = (f * g_bc.cmM2 + g_bc.ivM2) % 4294967296ull;
    return (std::uint32_t)f;
}

inline std::uint32_t probeFoldConst() {
    const std::int64_t pv[6] = {-12, 64, -1, 119, 2, -2};
    std::uint64_t f = 0;
    for (int i = 0; i < 6; ++i)
        f = (f * 33ull + (std::uint64_t)pv[(size_t)i]) % 4294967296ull;
    f = (f * g_bc.cmM2 + g_bc.ivM2) % 4294967296ull;
    return (std::uint32_t)f;
}

inline bool isPrimeW(std::uint64_t n) {
    if (n < 2ull) return false;
    for (std::uint64_t p : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull,
                            23ull, 29ull, 31ull, 37ull}) {
        if (n % p == 0ull) return n == p;
    }
    std::uint64_t d = n - 1ull;
    int r = 0;
    while (!(d & 1ull)) { d >>= 1; ++r; }
    for (std::uint64_t a : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull,
                            23ull, 29ull, 31ull, 37ull}) {
        std::uint64_t x = 1;
        std::uint64_t base = a % n;
        std::uint64_t e = d;
        while (e) {
            if (e & 1ull) x = x * base % n;
            base = base * base % n;
            e >>= 1;
        }
        if (x == 1ull || x == n - 1ull) continue;
        bool ok = false;
        for (int i = 0; i < r - 1; ++i) {
            x = x * x % n;
            if (x == n - 1ull) { ok = true; break; }
        }
        if (!ok) return false;
    }
    return true;
}

inline void pickBuildConsts(std::uint32_t seed) {
    std::uint32_t st = seed % 2147483646u;
    if (st < 1u) st += 2147483646u;
    std::uint64_t k = rnd31(st, (1u << 24), (1u << 30));
    k |= 1ull;
    for (int g = 0; g < 64; ++g) {
        if (k % 3ull != 0ull && k % 7ull != 0ull && k % 11ull != 0ull &&
            k % 31ull != 0ull && k % 151ull != 0ull && k % 331ull != 0ull)
            break;
        k += 2ull;
        if (k >= (1ull << 30)) k = (1ull << 24) | 1ull;
    }
    g_bc.m4 = powmod31(7ull, k);
    for (int t3 = 0; t3 < 4096 && g_bc.m4 >= (1u << 22); ++t3) {
        std::uint64_t k2 = rnd31(st, (1u << 24), (1u << 30));
        k2 |= 1ull;
        for (int g2 = 0; g2 < 64; ++g2) {
            if (k2 % 3ull != 0ull && k2 % 7ull != 0ull && k2 % 11ull != 0ull &&
                k2 % 31ull != 0ull && k2 % 151ull != 0ull && k2 % 331ull != 0ull)
                break;
            k2 += 2ull;
            if (k2 >= (1ull << 30)) k2 = (1ull << 24) | 1ull;
        }
        g_bc.m4 = powmod31(7ull, k2);
    }

    if (g_bc.m4 >= (1u << 22)) g_bc.m4 = (g_bc.m4 % ((1u << 22) - 1u)) | 1u;
    if (g_bc.m4 < 65537u) g_bc.m4 = 16807u;
    g_bc.ma = rnd31(st, (1u << 25), (1u << 28) - 1u) | 1u;
    g_bc.mb = rnd31(st, (1u << 16), (1u << 21) - 1u) | 1u;
    g_bc.mc = rnd31(st, (1u << 16), (1u << 21) - 1u) | 1u;
    g_bc.md = rnd31(st, (1u << 16), (1u << 21) - 1u) | 1u;
    g_bc.me = rnd31(st, (1u << 20), (1u << 24) - 1u) | 1u;
    g_bc.sa = rnd31(st, 1u, 2147483646u);
    g_bc.sb = rnd31(st, (1u << 16), (1u << 20) - 1u) | 1u;
    g_bc.sc = rnd31(st, 1u, 2147483646u);
    g_bc.sd = rnd31(st, (1u << 16), (1u << 21) - 1u) | 1u;
    for (int t2 = 0; t2 < 4096; ++t2) {
        std::uint32_t cand = rnd31(st, 100003u, 99999991u);
        if ((cand & 1u) == 0u) ++cand;
        if (isPrimeW(cand)) { g_bc.pr = cand; break; }
        if (t2 == 4095) g_bc.pr = 1000003u;
    }
    g_bc.ckW = rnd31(st, 89u, 8191u) | 1u;
    g_bc.ckA = rnd31(st, 1u, 65535u);
    g_bc.cmM = rnd31(st, 3u, 65535u) | 1u;
    g_bc.ivM = rnd31(st, 1u, 65535u);
    g_bc.s4a = rnd31(st, 3u, 65535u) | 1u;
    g_bc.s4b = rnd31(st, 1u, 2147483645u);
    g_bc.va = rnd31(st, 3u, (1u << 20) - 1u) | 1u;
    g_bc.vb2 = rnd31(st, 1u, (1u << 21) - 1u);
    g_bc.vc = rnd31(st, 1u, 2147483646u);
    g_bc.vd2 = rnd31(st, 1u, 2147483646u);
    g_bc.cmM2 = rnd31(st, 3u, 65535u) | 1u;
    g_bc.ivM2 = rnd31(st, 1u, 65535u);
    g_bc.sfM = rnd31(st, 3u, 65535u) | 1u;
    g_bc.ikP = rnd31(st, 4096u, 65535u);
    g_bc.ikV1 = rnd31(st, 512u, 2047u);
    g_bc.ikV2 = rnd31(st, 2048u, 8191u);
    g_bc.ik4 = rnd31(st, 4096u, 65535u);
    g_bc.ik5 = rnd31(st, 4096u, 65535u);
    g_bc.ik6 = rnd31(st, 4096u, 65535u);
    g_bc.ikO = rnd31(st, 4096u, 65535u);
    g_bc.ikB = rnd31(st, 4096u, 65535u);
    g_bc.ikS = rnd31(st, 4096u, 65535u);
    g_bc.bc1 = rnd31(st, 3u, 15u);
    g_bc.bc2 = rnd31(st, 9u, 99u);
    g_bc.bc3 = rnd31(st, 61u, 199u) | 1u;
    g_bc.bc4 = rnd31(st, 2u, 9u);
    g_bc.bc5 = rnd31(st, 5u, 23u);
    g_bc.bc6 = rnd31(st, 2u, 9u);
    g_bc.bc7 = rnd31(st, 3u, 19u);
    g_bc.wm1 = rnd31(st, 4096u, (1u << 20) - 1u);
    g_bc.wm2 = rnd31(st, 4096u, (1u << 20) - 1u);

    g_bc.lmS = rnd31(st, 5u, 23u);
    g_bc.lmOrd = rnd31(st, 0u, 1u);
    g_bc.lmMode = rnd31(st, 0u, 3u);
    g_bc.lmKxb = rnd31(st, 1u, 255u);
    g_bc.mxTail = rnd31(st, 0u, 1u);
    g_bc.mxKxb = rnd31(st, 1u, 255u);
    g_bc.kcb = rnd31(st, 601u, 991u) | 1u;
    g_bc.kcbS = rnd31(st, 5u, 9u);
    g_bc.px1 = rnd31(st, 701u, 1201u) | 1u;
    g_bc.px2 = rnd31(st, 701u, 1201u) | 1u;
    if (g_bc.px2 == g_bc.px1) g_bc.px2 = g_bc.px1 + 2u;
    g_bc.smx = rnd31(st, 601u, 991u) | 1u;
    if (g_bc.smx == g_bc.kcb) g_bc.smx = g_bc.kcb + 2u;
    g_bc.sbx = rnd31(st, 401u, 701u) | 1u;
    g_bc.kfq = rnd31(st, 250001u, 450001u) | 1u;
    g_bc.kcs1 = rnd31(st, 4000001u, 6000001u) | 1u;
    g_bc.kcsS = rnd31(st, 89u, 151u) | 1u;
    g_bc.kcs2 = rnd31(st, 1u, 2147483646u);
    g_bc.als = rnd31(st, 301u, 601u) | 1u;
    g_bc.gk1 = rnd31(st, 2000001u, 3500001u) | 1u;
    g_bc.gk2 = rnd31(st, 101u, 211u) | 1u;
    g_bc.jmA = rnd31(st, 89u, 151u) | 1u;
    g_bc.jmB = rnd31(st, 11u, 31u) | 1u;
    g_bc.jmC = rnd31(st, 23u, 47u) | 1u;
    if (std::getenv("EXF_NOJMFORM")) {
        g_bc.jmF = 0;
        g_bc.jmD = 2;
        g_bc.jmE = 3;
    } else {
        g_bc.jmF = rnd31(st, 0u, 3u);
        g_bc.jmD = rnd31(st, 3u, 13u);
        g_bc.jmE = rnd31(st, 5u, 19u);
    }


    g_bc.r4m1 = rnd31(st, 700001u, 2097151u);
    g_bc.r4m2 = rnd31(st, 700001u, 2097151u);
    g_bc.r4m3 = rnd31(st, 300001u, 1048575u);
    g_bc.r4c1 = rnd31(st, 4096u, 65535u) | 1u;
    g_bc.r4cS = rnd31(st, 4096u, 131071u);
    g_bc.r4cb = rnd31(st, 500001u, 999983u) | 1u;
    g_bc.r4cbS = rnd31(st, 89u, 199u) | 1u;
    g_bc.r4g1 = rnd31(st, 20001u, 89999u) | 1u;
    g_bc.r4gS = rnd31(st, 101u, 997u);
    g_bc.r4gb = rnd31(st, 400009u, 899983u) | 1u;
    g_bc.r4gbS = rnd31(st, 79u, 181u) | 1u;
    g_bc.r4gc = rnd31(st, 4096u, 65535u) | 1u;
    g_bc.r4n1 = rnd31(st, 60001u, 199973u) | 1u;
    g_bc.r4nS = rnd31(st, 151u, 499u);
    g_bc.r4nb = rnd31(st, 300007u, 699991u) | 1u;
    g_bc.r4nbS = rnd31(st, 71u, 173u) | 1u;
    g_bc.r4t1 = rnd31(st, 70001u, 299983u) | 1u;
    g_bc.r4tS = rnd31(st, 101u, 911u);
    g_bc.r4tb = rnd31(st, 200003u, 599983u) | 1u;
    g_bc.r4tbS = rnd31(st, 61u, 167u) | 1u;
    g_bc.r4drop = 768u << rnd31(st, 0u, 2u);

    g_bc.evm = rnd31(st, 4096u, (1u << 20) - 1u);
    g_bc.envA = rnd31(st, 1u, 2147483646u);
    g_bc.envB = rnd31(st, 1u, 2147483646u);
    g_bc.envC = rnd31(st, 1u, 2147483646u);
    g_bc.envXk = rnd31(st, 1u, 2147483646u);
    g_bc.envDqn = rnd31(st, 2000u, 9000u);
    g_bc.envDqs = rnd31(st, 1u, 2147483646u);

    g_bc.ccB = rnd31(st, 1u, 2147483646u);
    g_bc.ccS = rnd31(st, 5u, 97u);
    g_bc.ccM = rnd31(st, 1u, 2147483646u);
    g_bc.ccMS = rnd31(st, 3u, 100000u);
    g_bc.ccNS = rnd31(st, 3u, 999983u);
    g_bc.ccE = rnd31(st, 4096u, (1u << 20) - 1u);
}

inline std::uint32_t xor32(std::uint32_t x, std::uint32_t y) {
    return x ^ y;
}

inline std::uint32_t mod31(std::uint64_t x) {
    std::uint32_t r = (std::uint32_t)(x & 0x7FFFFFFFull) +
                      (std::uint32_t)(x >> 31);
    while (r >= 2147483647u) r -= 2147483647u;
    return r;
}


inline std::uint32_t lehmer(std::uint32_t st) {
    std::uint32_t b;
    if (g_bc.lmOrd == 0u) {
        b = mod31((std::uint64_t)st * (std::uint64_t)g_bc.m4);
        b = xor32(b, b >> g_bc.lmS);
    } else {
        b = xor32(st, st >> g_bc.lmS);
        b = mod31((std::uint64_t)b * (std::uint64_t)g_bc.m4);
    }
    if (g_bc.lmMode == 2u)
        b = b - (b & 0xFFu) + (((b & 0xFFu) ^ (g_bc.lmKxb & 0xFFu)) & 0xFFu);
    if (g_bc.lmMode == 1u)
        b = mod31((std::uint64_t)b + (std::uint64_t)kMod31 - (std::uint64_t)g_bc.sd);
    else
        b = mod31((std::uint64_t)b + g_bc.sd);
    if (g_bc.lmMode == 3u)
        b = b - (b & 0xFFu) + (((b & 0xFFu) ^ (g_bc.lmKxb & 0xFFu)) & 0xFFu);
    if (b < 1u) b += kMod31 - 1u;
    return b;
}

inline std::uint32_t mixIdx(std::uint64_t k, std::uint64_t idx) {
    std::uint32_t a = (std::uint32_t)((k + idx * (std::uint64_t)g_bc.ma) & 0xFFFFFFFFull);
    a = xor32(a, a >> 24);
    a = xor32(a, a >> 13);
    a = mod31((std::uint64_t)a + g_bc.mb);
    if (g_bc.mxTail != 0u)
        a = a - (a & 0xFFu) + (((a & 0xFFu) ^ (g_bc.mxKxb & 0xFFu)) & 0xFFu);
    if (a < 1u) a += kMod31 - 1u;
    return a;
}

inline std::uint32_t checksum32(const std::string& s, std::uint32_t salt) {
    std::uint32_t h = salt;
    for (size_t i = 0; i < s.size(); ++i) {
        std::uint32_t i1 = (std::uint32_t)(i + 1);
        std::uint32_t w = (i1 % g_bc.ckW) + g_bc.ckA;
        h += (std::uint32_t)(std::uint8_t)s[i] * w + i1;
        if ((i1 & 15u) == 0u) h = xor32(h, (h >> 16) + i1);
    }
    h = xor32(h, h >> 15);
    h = (std::uint32_t)(((std::uint64_t)h * g_bc.cmM + g_bc.ivM) & 0xFFFFFFFFull);
    h = xor32(h, h >> 13);
    h = (std::uint32_t)(((std::uint64_t)h * g_bc.cmM2 + g_bc.ivM2) & 0xFFFFFFFFull);
    h = xor32(h, h >> 16);
    return h;
}

inline std::uint32_t strideFold(const std::string& s) {
    std::uint32_t h = 0;
    for (size_t i = 0; i < s.size(); i += 13) {
        std::uint32_t i1 = (std::uint32_t)(i + 1);
        std::uint32_t w = (std::uint32_t)(std::uint8_t)s[i] * ((i1 % 89u) + 3u) + i1;
        h = (std::uint32_t)(((std::uint64_t)h * g_bc.sfM +
                            (std::uint64_t)xor32(w, h >> 16)) & 0xFFFFFFFFull);
    }
    h = xor32(h, h >> 11);
    h = (std::uint32_t)(((std::uint64_t)h * g_bc.cmM2 + g_bc.ivM2) & 0xFFFFFFFFull);
    return h;
}

inline std::uint32_t protoKeyOf(std::uint32_t buildSeed, int protoId) {
    std::uint64_t v = ((std::uint64_t)buildSeed + (std::uint64_t)protoId * (std::uint64_t)g_bc.ma) % kMod31;
    if (v < 1) v += 2147483646ull;
    return (std::uint32_t)v;
}


inline void chachaBlockRoot(const std::uint32_t kw[8], std::uint32_t n1,
                            std::uint32_t n2, std::uint32_t n3, std::uint32_t ctr,
                            std::uint32_t outw[16]) {
    std::uint32_t x[16];
    x[0] = 1634760805u;
    x[1] = 857760878u;
    x[2] = 2036477234u;
    x[3] = 1797285236u;
    for (int i = 0; i < 8; ++i) x[4 + i] = kw[i];
    x[12] = ctr;
    x[13] = n1;
    x[14] = n2;
    x[15] = n3;
    std::uint32_t o[16];
    for (int i = 0; i < 16; ++i) o[i] = x[i];
    auto rotl = [](std::uint32_t v, int r) -> std::uint32_t {
        return (v << r) | (v >> (32 - r));
    };
    static const int diag[4][4] = {
        {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}};
    for (int rd = 0; rd < 10; ++rd) {
        for (int c = 0; c < 4; ++c) {
            int a = c, b2 = c + 4, c2 = c + 8, d = c + 12;
            x[(size_t)a] += x[(size_t)b2];
            x[(size_t)d] = rotl(x[(size_t)d] ^ x[(size_t)a], 16);
            x[(size_t)c2] += x[(size_t)d];
            x[(size_t)b2] = rotl(x[(size_t)b2] ^ x[(size_t)c2], 12);
            x[(size_t)a] += x[(size_t)b2];
            x[(size_t)d] = rotl(x[(size_t)d] ^ x[(size_t)a], 8);
            x[(size_t)c2] += x[(size_t)d];
            x[(size_t)b2] = rotl(x[(size_t)b2] ^ x[(size_t)c2], 7);
        }
        for (int c = 0; c < 4; ++c) {
            int a = diag[c][0], b2 = diag[c][1], c2 = diag[c][2], d = diag[c][3];
            x[(size_t)a] += x[(size_t)b2];
            x[(size_t)d] = rotl(x[(size_t)d] ^ x[(size_t)a], 16);
            x[(size_t)c2] += x[(size_t)d];
            x[(size_t)b2] = rotl(x[(size_t)b2] ^ x[(size_t)c2], 12);
            x[(size_t)a] += x[(size_t)b2];
            x[(size_t)d] = rotl(x[(size_t)d] ^ x[(size_t)a], 8);
            x[(size_t)c2] += x[(size_t)d];
            x[(size_t)b2] = rotl(x[(size_t)b2] ^ x[(size_t)c2], 7);
        }
    }
    for (int i = 0; i < 16; ++i) outw[i] = x[i] + o[i];
}


inline std::uint32_t protoChaWord(std::uint32_t buildSeed, int protoId) {
    std::uint32_t kw[8];
    for (int j = 0; j < 8; ++j)
        kw[j] = mixIdx(xor32(buildSeed,
                             g_bc.ccB + (std::uint32_t)j * g_bc.ccS),
                       (std::uint64_t)g_bc.ccM + (std::uint64_t)j * g_bc.ccMS);
    std::uint32_t n1 = (std::uint32_t)(((std::uint64_t)buildSeed +
        (std::uint64_t)protoId * (std::uint64_t)g_bc.ccNS) & 0xFFFFFFFFull);
    std::uint32_t cbw[16];
    chachaBlockRoot(kw, n1, 0u, 0u, 0u, cbw);
    return cbw[0] % kMod31;
}

inline std::uint32_t strKeyOf(std::uint32_t protoKey, int strIdx) {
    std::uint64_t v = ((std::uint64_t)protoKey + (std::uint64_t)strIdx * (std::uint64_t)g_bc.me) %
                      2147483646ull;
    v = lehmer((std::uint32_t)v);
    v = ((std::uint32_t)v * (std::uint64_t)g_bc.s4a + (std::uint64_t)g_bc.s4b) % 2147483646ull;
    v = lehmer((std::uint32_t)v);
    std::uint32_t r = xor32((std::uint32_t)v, (std::uint32_t)v >> 7) % 2147483646u;
    return r + 1ull;
}

inline std::uint32_t sectionSalt(std::uint32_t blobSalt, int sectionIdx) {
    return blobSalt + (std::uint32_t)sectionIdx * g_bc.mc;
}

inline std::uint32_t jumpMask(std::uint32_t protoKey, int instrIdx, int opid) {

    std::uint64_t x;
    switch (g_bc.jmF) {
        case 1:
            x = ((std::uint64_t)instrIdx * 5ull + g_bc.jmD) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmB;
            return mixIdx(protoKey, x) % kMask24;
        case 2:
            x = ((std::uint64_t)instrIdx * 4ull + 2ull) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmB;
            return mixIdx(mixIdx(protoKey, x), g_bc.jmD) % kMask24;
        case 3:
            x = ((std::uint64_t)instrIdx * 4ull + 2ull) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmB +
                (std::uint64_t)instrIdx * g_bc.jmD;
            return mixIdx(protoKey, x) % kMask24;
        default:
            return mixIdx(protoKey, ((std::uint64_t)instrIdx * 4ull + 2ull) * g_bc.jmA +
                             (std::uint64_t)opid * g_bc.jmB) % kMask24;
    }
}

inline std::uint32_t jumpDyn(std::uint32_t protoKey, int instrIdx, int opid) {
    std::uint64_t x;
    switch (g_bc.jmF) {
        case 1:
            x = ((std::uint64_t)instrIdx * 5ull + g_bc.jmE) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmC;
            return mixIdx(protoKey, x) % kMask24;
        case 2:
            x = ((std::uint64_t)instrIdx * 4ull + 3ull) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmC;
            return mixIdx(mixIdx(protoKey, x), g_bc.jmE) % kMask24;
        case 3:
            x = ((std::uint64_t)instrIdx * 4ull + 3ull) * g_bc.jmA +
                (std::uint64_t)opid * g_bc.jmC +
                (std::uint64_t)instrIdx * g_bc.jmE;
            return mixIdx(protoKey, x) % kMask24;
        default:
            return mixIdx(protoKey, ((std::uint64_t)instrIdx * 4ull + 3ull) * g_bc.jmA +
                             (std::uint64_t)opid * g_bc.jmC) % kMask24;
    }
}

inline std::uint32_t key2Of(std::uint32_t protoKey, std::uint32_t blobSalt) {
    std::uint64_t v = ((std::uint64_t)protoKey + (std::uint64_t)blobSalt * (std::uint64_t)g_bc.sb +
                       (std::uint64_t)g_bc.sc) % kMod31;
    if (v < 1) v += 2147483646ull;
    return (std::uint32_t)v;
}

struct PcMask {
    std::uint8_t a[40];
    std::uint8_t b[13];
    std::uint8_t j[3];
    bool hasB = false;
    std::uint8_t saltOp = 0;
    std::uint32_t permSeed = 0;
    std::uint32_t permSeed2 = 0;
};

inline PcMask pcMaskOf(std::uint32_t key, std::uint32_t key2, int instrIdx, bool layer2,
                       bool needJ = false, bool needPerm2 = false) {
    PcMask m;
    std::uint32_t s0 = mixIdx(key, (std::uint64_t)instrIdx);
    std::uint32_t a1 = lehmer(s0);
    std::uint32_t a2 = lehmer(a1);
    m.a[0] = (std::uint8_t)(a1 & 0xFFu);
    m.a[1] = (std::uint8_t)((a1 >> 8) & 0xFFu);
    m.a[2] = (std::uint8_t)((a1 >> 16) & 0xFFu);
    m.a[3] = (std::uint8_t)((a1 >> 24) & 0xFFu);
    m.a[4] = (std::uint8_t)(a2 & 0xFFu);
    m.a[5] = (std::uint8_t)((a2 >> 8) & 0xFFu);
    m.a[6] = (std::uint8_t)((a2 >> 16) & 0xFFu);
    m.a[7] = (std::uint8_t)((a2 >> 24) & 0xFFu);
    std::uint32_t a3 = lehmer(a2);
    m.a[8] = (std::uint8_t)(a3 & 0xFFu);
    m.a[9] = (std::uint8_t)((a3 >> 8) & 0xFFu);
    m.a[10] = (std::uint8_t)((a3 >> 16) & 0xFFu);
    m.a[11] = (std::uint8_t)((a3 >> 24) & 0xFFu);
    std::uint32_t a4 = lehmer(a3);
    m.a[12] = (std::uint8_t)(a4 & 0xFFu);
    m.a[13] = (std::uint8_t)((a4 >> 8) & 0xFFu);
    m.a[14] = (std::uint8_t)((a4 >> 16) & 0xFFu);
    m.a[15] = (std::uint8_t)((a4 >> 24) & 0xFFu);
    std::uint32_t a5 = lehmer(a4);
    m.a[16] = (std::uint8_t)(a5 & 0xFFu);
    m.a[17] = (std::uint8_t)((a5 >> 8) & 0xFFu);
    m.a[18] = (std::uint8_t)((a5 >> 16) & 0xFFu);
    m.a[19] = (std::uint8_t)((a5 >> 24) & 0xFFu);
    std::uint32_t a6 = lehmer(a5);
    m.a[20] = (std::uint8_t)(a6 & 0xFFu);
    m.a[21] = (std::uint8_t)((a6 >> 8) & 0xFFu);
    m.a[22] = (std::uint8_t)((a6 >> 16) & 0xFFu);
    m.a[23] = (std::uint8_t)((a6 >> 24) & 0xFFu);
    std::uint32_t a7 = lehmer(a6);
    m.a[24] = (std::uint8_t)(a7 & 0xFFu);
    m.a[25] = (std::uint8_t)((a7 >> 8) & 0xFFu);
    m.a[26] = (std::uint8_t)((a7 >> 16) & 0xFFu);
    m.a[27] = (std::uint8_t)((a7 >> 24) & 0xFFu);
    std::uint32_t a8 = lehmer(a7);
    m.a[28] = (std::uint8_t)(a8 & 0xFFu);
    m.a[29] = (std::uint8_t)((a8 >> 8) & 0xFFu);
    m.a[30] = (std::uint8_t)((a8 >> 16) & 0xFFu);
    m.a[31] = (std::uint8_t)((a8 >> 24) & 0xFFu);
    std::uint32_t a9 = lehmer(a8);
    m.a[32] = (std::uint8_t)(a9 & 0xFFu);
    m.a[33] = (std::uint8_t)((a9 >> 8) & 0xFFu);
    m.a[34] = (std::uint8_t)((a9 >> 16) & 0xFFu);
    m.a[35] = (std::uint8_t)((a9 >> 24) & 0xFFu);
    std::uint32_t a10 = lehmer(a9);
    m.a[36] = (std::uint8_t)(a10 & 0xFFu);
    m.a[37] = (std::uint8_t)((a10 >> 8) & 0xFFu);
    m.a[38] = (std::uint8_t)((a10 >> 16) & 0xFFu);
    m.a[39] = (std::uint8_t)((a10 >> 24) & 0xFFu);
    m.saltOp = (std::uint8_t)(a3 % 251u);
    m.permSeed = lehmer(a3);

    m.permSeed2 = needPerm2 ? lehmer(m.permSeed) : 0u;
    if (needJ) {
        std::uint32_t j0 = mixIdx(key, (std::uint64_t)instrIdx * 4ull + 3ull);
        std::uint32_t j1 = lehmer(j0);
        std::uint32_t j2 = lehmer(j1);
        std::uint32_t j3 = lehmer(j2);
        m.j[0] = (std::uint8_t)(j3 & 0xFFu);
        m.j[1] = (std::uint8_t)((j3 >> 8) & 0xFFu);
        m.j[2] = (std::uint8_t)((j3 >> 16) & 0xFFu);
    }
    if (layer2) {
        m.hasB = true;
        std::uint32_t t0 = mixIdx(key2, (std::uint64_t)instrIdx);
        std::uint32_t b1 = lehmer(t0);
        std::uint32_t b2 = lehmer(b1);
        m.b[0] = (std::uint8_t)(b1 & 0xFFu);
        m.b[1] = (std::uint8_t)((b1 >> 8) & 0xFFu);
        m.b[2] = (std::uint8_t)((b1 >> 16) & 0xFFu);
        m.b[3] = (std::uint8_t)((b1 >> 24) & 0xFFu);
        m.b[4] = (std::uint8_t)(b2 & 0xFFu);
        m.b[5] = (std::uint8_t)((b2 >> 8) & 0xFFu);
        m.b[6] = (std::uint8_t)((b2 >> 16) & 0xFFu);
        m.b[7] = (std::uint8_t)((b2 >> 24) & 0xFFu);
        std::uint32_t b3 = lehmer(b2);
        m.b[8] = (std::uint8_t)(b3 & 0xFFu);
        m.b[9] = (std::uint8_t)((b3 >> 8) & 0xFFu);
        m.b[10] = (std::uint8_t)((b3 >> 16) & 0xFFu);
        m.b[11] = (std::uint8_t)((b3 >> 24) & 0xFFu);
        std::uint32_t b4 = lehmer(b3);
        m.b[12] = (std::uint8_t)(b4 & 0xFFu);
    }
    return m;
}

inline std::uint32_t loadMask(std::uint32_t protoKey, int instrIdx) {
    return mixIdx(protoKey, (std::uint64_t)instrIdx * 4ull + 1ull) % kMask24;
}

inline std::uint32_t kMaskOf(std::uint32_t protoKey, int instrIdx) {
    return mixIdx(protoKey, (std::uint64_t)instrIdx * 4ull + 4ull) % kMask16;
}

inline std::uint32_t envFoldOf() {
    static const std::uint32_t pv[9] = {65u, 90u, 9u, 4294967295u, 3u, 3u, 232u, 471u, 250u};
    std::uint32_t h = 7u;
    for (int i = 0; i < 9; ++i)
        h = (std::uint32_t)(((std::uint64_t)h * (19ull + 8ull * (std::uint64_t)(i + 1)) +
                             (std::uint64_t)pv[(size_t)i] + 1ull) % kMod31);
    if (h < 1u) h = 1u;
    return h;
}


inline std::uint32_t g_wmFold = 0u;


inline std::uint32_t g_mathGateFold = 0u;

inline std::string wmPlainOf(const std::string& watermark) {
    std::string wm = watermark;
    if (wm.size() > 64) wm.resize(64);
    for (char& c : wm)
        if (c < 0x20 || c > 0x7E) c = '?';
    return wm;
}

inline std::uint32_t wmFoldOf(const std::string& wm) {
    std::uint64_t h = 0;
    for (size_t i = 0; i < wm.size(); ++i) {
        std::uint64_t i1 = (std::uint64_t)(i + 1);
        h = (h * (std::uint64_t)g_bc.wm1 + (std::uint64_t)(std::uint8_t)wm[i] + i1) % kMod31;
    }
    if (h < 1u) h += kMod31 - 1u;
    return (std::uint32_t)h;
}

inline std::uint32_t envFoldSig() {
    std::uint64_t v = (std::uint64_t)envFoldOf() + (std::uint64_t)g_sigFold +
                      (std::uint64_t)g_wmFold * (std::uint64_t)g_bc.wm2 +
                      (std::uint64_t)g_envProbeFold * (std::uint64_t)g_bc.evm +
                      (std::uint64_t)g_mathGateFold;
    return (std::uint32_t)(v % kMod31);
}

inline std::uint32_t vaultKeyOf(std::uint32_t blobSalt, std::uint32_t buildSeed) {
    std::uint64_t v = ((std::uint64_t)blobSalt * g_bc.va +
                       (std::uint64_t)buildSeed * g_bc.vb2 + g_bc.vc +
                       (std::uint64_t)envFoldSig()) % kMod31;
    if (v < 1) v += 2147483646ull;
    return (std::uint32_t)v;
}

inline std::uint32_t kSectKeyOf(std::uint32_t blobSalt, std::uint32_t buildSeed, int idx,
                                std::uint32_t envF) {
    std::uint64_t v = ((std::uint64_t)blobSalt + (std::uint64_t)buildSeed + (std::uint64_t)envF) %
                      kMod31;
    if (v < 1) v += 2147483646ull;
    return mixIdx(v, (std::uint64_t)idx * 2ull + 9ull);
}

struct KStream {
    std::uint8_t k[7];
    std::uint8_t k2[5];
};

inline KStream kStreamOf(std::uint32_t progKey, int pc) {
    KStream s;
    std::uint32_t s0 = mixIdx(progKey, (std::uint64_t)pc);
    std::uint32_t s1 = lehmer(s0);
    std::uint32_t s2 = lehmer(s1);
    std::uint32_t s3 = lehmer(s2);
    s.k[0] = (std::uint8_t)(s1 & 0xFFu);
    s.k[1] = (std::uint8_t)((s1 >> 8) & 0xFFu);
    s.k[2] = (std::uint8_t)((s1 >> 16) & 0xFFu);
    s.k[3] = (std::uint8_t)((s1 >> 24) & 0xFFu);
    s.k[4] = (std::uint8_t)(s2 & 0xFFu);
    s.k[5] = (std::uint8_t)((s2 >> 8) & 0xFFu);
    s.k[6] = (std::uint8_t)(s3 & 0xFFu);
    std::uint32_t v0 = mixIdx(mixIdx(progKey, g_bc.kfq), (std::uint64_t)pc);
    std::uint32_t v1 = lehmer(v0);
    std::uint32_t v2 = lehmer(v1);
    s.k2[0] = (std::uint8_t)(v1 & 0xFFu);
    s.k2[1] = (std::uint8_t)((v1 >> 8) & 0xFFu);
    s.k2[2] = (std::uint8_t)((v1 >> 16) & 0xFFu);
    s.k2[3] = (std::uint8_t)((v1 >> 24) & 0xFFu);
    s.k2[4] = (std::uint8_t)(v2 & 0xFFu);
    return s;
}

inline void protoShuffle(std::vector<int>& p2, std::uint32_t key) {
    for (int i = 1; i <= (int)p2.size() - 1; ++i) p2[i] = i;
    std::uint32_t st = key;
    for (int i = (int)p2.size() - 1; i >= 2; --i) {
        st = lehmer(st);
        int j = 1 + (int)(st % (std::uint32_t)i);
        std::swap(p2[i], p2[j]);
    }
}

inline std::uint8_t encByte(std::uint32_t& st, std::uint8_t plain) {
    st = lehmer(st);
    return (std::uint8_t)(plain ^ (st & 0xFFu));
}

inline std::uint8_t decByte(std::uint32_t& st, std::uint8_t cipher) {
    return encByte(st, cipher);
}

inline void encryptStreamInPlace(std::string& data, std::uint32_t key) {
    std::uint32_t sa = key;
    std::uint32_t sb = mixIdx(key, g_bc.smx);
    for (size_t i = 0; i < data.size(); ++i) {
        std::uint32_t st;
        if (((i + 1) & 1u) == 1u) { sa = lehmer(sa); st = sa; }
        else { sb = lehmer(sb); st = sb; }
        data[i] = (char)((std::uint8_t)data[i] ^ (std::uint8_t)(st & 0xFFu));
    }
}

inline std::string encryptStream(std::string data, std::uint32_t key) {
    encryptStreamInPlace(data, key);
    return data;
}

inline std::string decryptStream(const std::string& data, std::uint32_t key) {
    return encryptStream(data, key);
}

inline void sboxApplyInPlace(std::string& data, const std::vector<std::uint8_t>& sb) {
    for (size_t i = 0; i < data.size(); ++i)
        data[i] = (char)sb[(std::uint8_t)data[i]];
}

inline std::string sboxApply(std::string data, const std::vector<std::uint8_t>& sb) {
    sboxApplyInPlace(data, sb);
    return data;
}

inline std::string encryptStr(std::string data, std::uint32_t key) {
    std::uint32_t st = key;
    for (size_t i = 0; i < data.size(); ++i) {
        st = lehmer(st);
        data[i] = (char)((std::uint8_t)data[i] ^ (std::uint8_t)(st & 0xFFu));
    }
    return data;
}

inline std::uint32_t rotl32c(std::uint32_t x, int n) {
    return (x << n) | (x >> (32 - n));
}

inline std::uint32_t luaMixMX(std::uint32_t k, std::uint32_t i) {
    const std::uint64_t im = (std::uint64_t)(g_bc.ma % 4294967296ull);
    std::uint64_t t2 = (((std::uint64_t)(i / 65536u) * im) % 4294967296ull) * 65536ull;
    std::uint64_t t3 = (std::uint64_t)(i % 65536u) * im;
    std::uint64_t a = ((std::uint64_t)(k % 4294967296u) + t2 + t3) % 4294967296ull;
    std::uint32_t a32 = (std::uint32_t)a;
    a32 = a32 - (a32 % 256u) + (((a32 % 256u) ^ ((a32 >> 24) & 0xFFu)) & 0xFFu);
    a32 = a32 ^ (a32 >> 13);
    std::uint64_t b = ((std::uint64_t)a32 + (std::uint64_t)g_bc.mb) % 2147483647ull;
    if (g_bc.mxTail != 0u)
        b = b - (b & 0xFFull) + (((b & 0xFFull) ^ (std::uint64_t)(g_bc.mxKxb & 0xFFu)) & 0xFFull);
    if (b < 1ull) b += 2147483646ull;
    return (std::uint32_t)b;
}

inline void chachaQRc(std::uint32_t& a, std::uint32_t& b, std::uint32_t& c, std::uint32_t& d) {
    a += b; d ^= a; d = rotl32c(d, 16);
    c += d; b ^= c; b = rotl32c(b, 12);
    a += b; d ^= a; d = rotl32c(d, 8);
    c += d; b ^= c; b = rotl32c(b, 7);
}

inline void chachaBlockC(const std::uint32_t kw[8], std::uint32_t n1, std::uint32_t ctr,
                         std::uint32_t out[16]) {
    std::uint32_t x[16] = {1634760805u, 857760878u, 2036477234u, 1797285236u,
                           kw[0], kw[1], kw[2], kw[3], kw[4], kw[5], kw[6], kw[7],
                           ctr, n1, 0u, 0u};
    std::uint32_t o[16];
    for (int i = 0; i < 16; ++i) o[i] = x[i];
    for (int rd = 0; rd < 10; ++rd) {
        chachaQRc(x[0], x[4], x[8], x[12]);
        chachaQRc(x[1], x[5], x[9], x[13]);
        chachaQRc(x[2], x[6], x[10], x[14]);
        chachaQRc(x[3], x[7], x[11], x[15]);
        chachaQRc(x[0], x[5], x[10], x[15]);
        chachaQRc(x[1], x[6], x[11], x[12]);
        chachaQRc(x[2], x[7], x[8], x[13]);
        chachaQRc(x[3], x[4], x[9], x[14]);
    }
    for (int i = 0; i < 16; ++i) out[i] = x[i] + o[i];
}

inline void chachaKeystreamSingle(const std::uint32_t kw[8], std::uint32_t pid, std::uint32_t idx,
                                  std::uint32_t n, std::vector<std::uint8_t>& ks) {
    ks.assign(n == 0 ? 0 : (size_t)(((n + 63u) / 64u) * 64u), 0);
    std::uint32_t bi = 0;
    while (bi * 64u < n) {
        std::uint32_t blk[16];
        chachaBlockC(kw, pid, idx * 16u + bi, blk);
        for (int wd = 0; wd < 16; ++wd) {
            std::uint32_t q = bi * 64u + (std::uint32_t)wd * 4u;
            for (int by = 0; by < 4; ++by) {
                std::uint32_t qb = q + (std::uint32_t)by;
                if (qb < n) ks[(size_t)qb] = (std::uint8_t)((blk[wd] >> (8 * by)) & 0xFFu);
            }
        }
        ++bi;
    }
}

inline void chachaKeystreamC(const std::uint32_t kw[8], std::uint32_t pid, std::uint32_t idx,
                             std::uint32_t n, std::vector<std::uint8_t>& ks) {
    chachaKeystreamSingle(kw, pid, idx, n, ks);
    if (n == 0) return;
    std::uint32_t kwB[8];
    for (int j = 1; j <= 8; ++j)
        kwB[j - 1] = luaMixMX(kw[j - 1] ^ (g_bc.kcs1 + (std::uint32_t)j * g_bc.kcsS),
                              g_bc.kcb + (std::uint32_t)j * g_bc.kcbS);
    std::vector<std::uint8_t> ksb;
    chachaKeystreamSingle(kwB, pid ^ g_bc.kcs2, idx, n, ksb);
    for (std::uint32_t q = 0; q < n; ++q)
        ks[(size_t)q] = (std::uint8_t)(ks[(size_t)q] ^ ksb[(size_t)q]);
}

inline std::string chachaEncStr(const std::string& data, std::uint32_t base, std::uint32_t snv,
                                std::uint32_t idx) {
    std::uint32_t kw[8];
    for (int j = 1; j <= 8; ++j)
        kw[j - 1] = luaMixMX(base ^ snv, g_bc.kcb + (std::uint32_t)j * g_bc.kcbS);
    std::vector<std::uint8_t> ks;
    chachaKeystreamC(kw, snv, idx, (std::uint32_t)data.size(), ks);
    std::string out = data;
    for (size_t i = 0; i < out.size(); ++i)
        out[i] = (char)((std::uint8_t)out[i] ^ ks[i]);
    return out;
}


inline void rc4KeyWords(std::uint32_t seedA, std::uint32_t x1, std::uint32_t xS,
                        std::uint32_t mb, std::uint32_t mbS, std::uint32_t out[8]) {
    for (int j = 1; j <= 8; ++j)
        out[j - 1] = luaMixMX(xor32(seedA, x1 + (std::uint32_t)j * xS),
                              mb + (std::uint32_t)j * mbS);
}

inline void rc4ArmorInPlace(std::string& data, const std::uint32_t kw[8], std::uint32_t drop) {
    std::uint8_t S[256];
    for (int i = 0; i < 256; ++i) S[i] = (std::uint8_t)i;
    std::uint8_t kb[32];
    for (int wj = 0; wj < 8; ++wj) {
        kb[(size_t)wj * 4 + 0] = (std::uint8_t)(kw[wj] & 0xFFu);
        kb[(size_t)wj * 4 + 1] = (std::uint8_t)((kw[wj] >> 8) & 0xFFu);
        kb[(size_t)wj * 4 + 2] = (std::uint8_t)((kw[wj] >> 16) & 0xFFu);
        kb[(size_t)wj * 4 + 3] = (std::uint8_t)((kw[wj] >> 24) & 0xFFu);
    }
    std::uint32_t j = 0;
    for (int i = 0; i < 256; ++i) {
        j = (j + S[i] + kb[(size_t)(i & 31)]) & 0xFFu;
        std::uint8_t t = S[i]; S[i] = S[j]; S[j] = t;
    }
    std::uint32_t i2 = 0;
    j = 0;
    auto prga = [&]() -> std::uint8_t {
        i2 = (i2 + 1u) & 0xFFu;
        j = (j + S[i2]) & 0xFFu;
        std::uint8_t t = S[i2]; S[i2] = S[j]; S[j] = t;
        return S[(std::uint32_t)(S[i2] + S[j]) & 0xFFu];
    };
    for (std::uint32_t d = 0; d < drop; ++d) prga();
    for (size_t p = 0; p < data.size(); ++p)
        data[p] = (char)((std::uint8_t)data[p] ^ prga());
}

inline std::vector<std::uint8_t> genSbox(std::uint32_t seed) {
    std::vector<std::uint8_t> s(256);
    for (int i = 0; i < 256; ++i) s[(size_t)i] = (std::uint8_t)i;
    std::uint32_t st = seed % kMod31;
    if (st < 1u) st += 2147483646u;
    for (int i = 255; i >= 1; --i) {
        st = lehmer(st);
        int j = (int)(st % (std::uint32_t)(i + 1));
        std::swap(s[(size_t)i], s[(size_t)j]);
    }
    std::uint32_t st2 = mixIdx(seed % kMod31, g_bc.sbx);
    for (int i = 255; i >= 1; --i) {
        st2 = lehmer(st2);
        int j = (int)(st2 % (std::uint32_t)(i + 1));
        std::swap(s[(size_t)i], s[(size_t)j]);
    }
    return s;
}

}
}
