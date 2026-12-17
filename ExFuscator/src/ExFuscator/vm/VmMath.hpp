/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once


#include "astra/Random.hpp"
#include "astra/vm/VmCrypto.hpp"

#include <cstdlib>
#include <cstdint>

namespace astra {
namespace vm {

struct MathGatePlan {
    bool on = false;
    std::uint32_t p = 0;
    std::uint32_t ca = 0;
    std::uint32_t cb = 0;
    std::uint32_t gx = 0, gy = 0;
    std::uint32_t sc = 0;
    std::uint32_t rx = 0, ry = 0;
    std::uint32_t ma = 0, mb = 0;
    std::uint32_t mc = 0;
    std::uint32_t mgv = 0;
    std::uint32_t q2 = 0;
    std::uint32_t h1 = 0, h2 = 0, h3 = 0;
    std::uint32_t hx = 0;
    std::uint32_t hv = 0;
};

inline MathGatePlan g_mathGate;

inline std::uint32_t mgPow(std::uint64_t b, std::uint64_t e, std::uint32_t m) {
    std::uint64_t r = 1;
    b %= m;
    while (e > 0) {
        if (e & 1ull) r = (r * b) % m;
        b = (b * b) % m;
        e >>= 1;
    }
    return (std::uint32_t)r;
}

inline bool mgPrime(std::uint32_t n) {
    if (n < 2) return false;
    for (std::uint32_t q : {2u, 3u, 5u, 7u, 11u, 13u, 17u, 19u, 23u, 29u, 31u, 37u}) {
        if (n % q == 0) return n == q;
    }

    std::uint32_t d = n - 1u;
    int r = 0;
    while (d % 2u == 0) { d /= 2u; ++r; }
    for (std::uint32_t a : {2u, 3u, 5u, 7u}) {
        std::uint64_t x = mgPow(a, d, n);
        if (x == 1ull || x == (std::uint64_t)(n - 1u)) continue;
        bool comp = true;
        for (int i = 0; i < r - 1; ++i) {
            x = (x * x) % n;
            if (x == (std::uint64_t)(n - 1u)) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

struct MgPt {
    std::uint32_t x = 0, y = 0;
    bool inf = true;
};

inline MgPt mgAdd(const MgPt& A, const MgPt& B, std::uint32_t p, std::uint32_t a) {
    if (A.inf) return B;
    if (B.inf) return A;
    if (A.x == B.x) {
        if (((std::uint64_t)A.y + B.y) % p == 0ull) return MgPt{0, 0, true};
        std::uint64_t x2 = ((std::uint64_t)A.x * A.x) % p;
        std::uint64_t num = (3ull * x2 + (std::uint64_t)a) % p;
        std::uint64_t den = ((std::uint64_t)2 * A.y) % p;
        std::uint64_t l = num * mgPow(den, p - 2ull, p) % p;
        std::uint64_t x3 = (l * l % p + (std::uint64_t)2 * p + (std::uint64_t)2 * p - A.x - B.x) % p;
        std::uint64_t y3 = (l * ((A.x + (std::uint64_t)p - x3) % p) % p +
                            (std::uint64_t)p - A.y) % p;
        return MgPt{(std::uint32_t)x3, (std::uint32_t)y3, false};
    }
    std::uint64_t num = (B.y + (std::uint64_t)p - A.y) % p;
    std::uint64_t den = (B.x + (std::uint64_t)p - A.x) % p;
    std::uint64_t l = num * mgPow(den, p - 2ull, p) % p;
    std::uint64_t x3 = (l * l % p + (std::uint64_t)2 * p + (std::uint64_t)2 * p - A.x - B.x) % p;
    std::uint64_t y3 = (l * ((A.x + (std::uint64_t)p - x3) % p) % p +
                        (std::uint64_t)p - A.y) % p;
    return MgPt{(std::uint32_t)x3, (std::uint32_t)y3, false};
}

inline MgPt mgMul(std::uint64_t k, const MgPt& G, std::uint32_t p, std::uint32_t a) {
    MgPt r;
    MgPt q = G;
    while (k > 0) {
        if (k & 1ull) r = mgAdd(r, q, p, a);
        q = mgAdd(q, q, p, a);
        k >>= 1;
    }
    return r;
}

inline std::uint32_t mgHorner(std::uint32_t c3, std::uint32_t c2, std::uint32_t c1,
                              std::uint32_t x) {
    std::uint64_t r = ((std::uint64_t)c3 * x + c2) % kMod31;
    r = (r * x + c1) % kMod31;
    return (std::uint32_t)r;
}

inline void planMathGate(std::uint32_t seed) {
    g_mathGate = MathGatePlan();
    if (std::getenv("EXF_NOMATHGATE") != nullptr) return;
    Rng rng(((std::uint64_t)seed << 20) ^ 0x4D41544847ULL);


    for (int tries = 0; tries < 200000; ++tries) {
        std::uint32_t c = (std::uint32_t)(0x50000000ull + rng.range(0x2FFFFFFFull));
        if (c % 4u != 3u) continue;
        if (mgPrime(c)) {
            g_mathGate.p = c;
            break;
        }
    }
    if (g_mathGate.p < 16) return;
    const std::uint32_t p = g_mathGate.p;


    g_mathGate.ca = (std::uint32_t)rng.range(4);
    for (int tries = 0; tries < 1000; ++tries) {
        std::uint32_t b = 1 + (std::uint32_t)rng.range(p - 2ull);
        if (b % p != 0u) {
            g_mathGate.cb = b;
            break;
        }
    }
    if (g_mathGate.cb == 0u) return;
    const std::uint32_t a = g_mathGate.ca, b = g_mathGate.cb;


    bool got = false;
    for (int tries = 0; tries < 4000 && !got; ++tries) {
        std::uint64_t x = 1 + rng.range(p - 2ull);
        std::uint64_t rhs = ((x * x % p) * x + (std::uint64_t)a * x + b) % p;
        if (mgPow(rhs, (p - 1ull) / 2ull, p) != 1ull) continue;
        std::uint64_t y = mgPow(rhs, ((std::uint64_t)p + 1) / 4ull, p);
        if ((y * y) % p != rhs) continue;
        if (x == 0ull || y == 0ull) continue;
        g_mathGate.gx = (std::uint32_t)x;
        g_mathGate.gy = (std::uint32_t)y;
        got = true;
    }
    if (!got) return;
    const MgPt G{g_mathGate.gx, g_mathGate.gy, false};

    g_mathGate.sc = 1 + (std::uint32_t)rng.range(p - 2ull);
    MgPt R = mgMul(g_mathGate.sc, G, p, a);
    if (R.inf) return;
    g_mathGate.rx = R.x;
    g_mathGate.ry = R.y;


    for (int tries = 0; tries < 100; ++tries)
        g_mathGate.ma = 1 + (std::uint32_t)rng.range(1048575ull);
    for (int tries = 0; tries < 100; ++tries)
        g_mathGate.mb = 1 + (std::uint32_t)rng.range(1048575ull);
    g_mathGate.mc = (std::uint32_t)rng.range(kMod31);
    std::uint64_t fold =
        ((std::uint64_t)R.x * g_mathGate.ma + (std::uint64_t)R.y * g_mathGate.mb +
         g_mathGate.mc) % kMod31;
    if (fold < 1ull) fold += 2147483646ull;
    g_mathGate.mgv = (std::uint32_t)fold;


    g_mathGate.q2 = 40000 + (std::uint32_t)rng.range(6000ull);


    g_mathGate.h3 = 1 + (std::uint32_t)rng.range(32766ull);
    g_mathGate.h2 = (std::uint32_t)rng.range(32768ull);
    g_mathGate.h1 = (std::uint32_t)rng.range(32768ull);
    g_mathGate.hx = (std::uint32_t)rng.range(kMod31 - 1ull);
    g_mathGate.hv = mgHorner(g_mathGate.h3, g_mathGate.h2, g_mathGate.h1,
                             g_mathGate.hx);

    g_mathGate.on = true;
}

}
}
