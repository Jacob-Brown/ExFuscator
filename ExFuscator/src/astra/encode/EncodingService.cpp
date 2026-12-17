/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/encode/EncodingService.hpp"

#include <cstring>
#include <vector>

namespace astra {
namespace enc {

namespace {

const size_t kHashSlots = 1u << 16;
const size_t kHashMask = kHashSlots - 1;

const size_t kMinMatch = 3;
const size_t kMaxMatch = 18;
const size_t kMaxDist = 4096;

struct EncCtx {
    std::vector<int> head;
    std::vector<int> prev;
    EncCtx() : head(kHashSlots, -1), prev(0) {}
};

inline unsigned hash3(const unsigned char* p, size_t i) {
    return (unsigned)(((unsigned)p[i] * 2654435761u ^
                       ((unsigned)p[i + 1] << 8) * 40503u ^
                       ((unsigned)p[i + 2] << 16) * 2246822519u) &
                      kHashMask);
}

void putLe32(std::string& s, std::uint32_t v) {
    s.push_back((char)(v & 0xFFu));
    s.push_back((char)((v >> 8) & 0xFFu));
    s.push_back((char)((v >> 16) & 0xFFu));
    s.push_back((char)((v >> 24) & 0xFFu));
}

size_t matchLen(const unsigned char* p, size_t n, size_t i, size_t j,
                size_t cap) {
    size_t l = 0;
    while (l + 8 <= cap && i + l + 8 <= n &&
           std::memcmp(p + j + l, p + i + l, 8) == 0)
        l += 8;
    while (l < cap && j + l < i && p[j + l] == p[i + l]) ++l;
    return l;
}

int encChainFor(Level lv) {
    if (lv == Level::High) return 96;
    return 14;
}

bool encLazyFor(Level lv) {
    return lv == Level::High;
}

}

std::string compress(const std::string& raw, Level lv) {
    std::string out;
    const unsigned char* p = (const unsigned char*)raw.data();
    const size_t n = raw.size();

    if (lv == Level::Off || n < 64) {
        out.push_back('\0');
        putLe32(out, (std::uint32_t)n);
        out += raw;
        return out;
    }

    static EncCtx cx;
    if (cx.prev.size() < n) cx.prev.resize(n);
    for (size_t k = 0; k < kHashSlots; ++k) cx.head[k] = -1;

    const int chain = encChainFor(lv);
    const bool lazy = encLazyFor(lv);

    out.reserve(n + n / 8);
    out.push_back('\1');
    putLe32(out, (std::uint32_t)n);

    size_t flagPos = 0;
    unsigned flagBits = 0;
    unsigned flagCount = 0;
    auto beginGroup = [&]() {
        flagPos = out.size();
        out.push_back('\0');
        flagBits = 0;
        flagCount = 0;
    };
    beginGroup();

    auto insertPos = [&](size_t q) {
        if (q + kMinMatch <= n) {
            unsigned h = hash3(p, q);
            cx.prev[q] = cx.head[h];
            cx.head[h] = (int)q;
        }
    };

    size_t i = 0;
    while (i < n) {
        size_t bestLen = 0;
        size_t bestDist = 0;
        if (i + kMinMatch <= n) {
            unsigned h = hash3(p, i);
            int c = cx.head[h];
            int depth = chain;
            size_t cap = n - i;
            if (cap > kMaxMatch) cap = kMaxMatch;
            while (c >= 0 && depth > 0) {
                size_t j = (size_t)c;
                size_t dist = i - j;
                if (dist == 0 || dist > kMaxDist) break;
                if (p[j] == p[i] && p[j + 1] == p[i + 1] &&
                    p[j + 2] == p[i + 2]) {
                    size_t l = matchLen(p, n, i, j, cap);
                    if (l > bestLen) {
                        bestLen = l;
                        bestDist = dist;
                        if (l == cap) break;
                    }
                }
                c = cx.prev[j];
                --depth;
            }
        }

        if (lazy && bestLen >= kMinMatch && bestLen < 10 && i + 1 + kMinMatch <= n) {
            unsigned h = hash3(p, i + 1);
            int c = cx.head[h];
            int depth = chain;
            size_t cap2 = n - i - 1;
            if (cap2 > kMaxMatch) cap2 = kMaxMatch;
            size_t len2 = 0;
            while (c >= 0 && depth > 0) {
                size_t j = (size_t)c;
                size_t dist = i + 1 - j;
                if (dist == 0 || dist > kMaxDist) break;
                if (p[j] == p[i + 1] && p[j + 1] == p[i + 2] &&
                    p[j + 2] == p[i + 3]) {
                    size_t l = matchLen(p, n, i + 1, j, cap2);
                    if (l > len2) {
                        len2 = l;
                        if (l == cap2) break;
                    }
                }
                c = cx.prev[j];
                --depth;
            }
            if (len2 > bestLen) {
                bestLen = 0;
                bestDist = 0;
            }
        }

        if (bestLen >= kMinMatch) {
            for (size_t q = i; q < i + bestLen; ++q) insertPos(q);
            i += bestLen;
            unsigned d = (unsigned)(bestDist - 1);
            unsigned m = (unsigned)(bestLen - kMinMatch);
            out.push_back((char)(unsigned char)((m << 4) | (d >> 8)));
            out.push_back((char)(unsigned char)(d & 0xFFu));
        } else {
            flagBits |= (1u << flagCount);
            out.push_back((char)p[i]);
            insertPos(i);
            ++i;
        }
        ++flagCount;
        if (flagCount == 8) {
            out[flagPos] = (char)(unsigned char)(flagBits & 0xFFu);
            if (i < n) beginGroup();
        }
    }
    out[flagPos] = (char)(unsigned char)(flagBits & 0xFFu);

    if (out.size() >= n + 6) {
        out.clear();
        out.push_back('\0');
        putLe32(out, (std::uint32_t)n);
        out += raw;
    }
    return out;
}

std::string decompress(const std::string& packed) {
    if (packed.size() < 5) return std::string();
    const unsigned char* p = (const unsigned char*)packed.data();
    unsigned flag = p[0];
    if (flag == 0) {
        return std::string((const char*)p + 5, (size_t)(packed.size() - 5));
    }
    std::uint32_t orig = (std::uint32_t)p[1] | ((std::uint32_t)p[2] << 8) |
                         ((std::uint32_t)p[3] << 16) |
                         ((std::uint32_t)p[4] << 24);
    std::string out;
    out.reserve(orig);
    size_t i = 5;
    const size_t n = packed.size();
    while (i < n && out.size() < orig) {
        unsigned bits = p[i++];
        for (int b = 0; b < 8 && i < n && out.size() < orig; ++b) {
            if (bits & (1u << b)) {
                out.push_back((char)p[i++]);
            } else {
                unsigned char a = p[i++];
                unsigned char c = p[i++];
                size_t len = (size_t)(a >> 4) + kMinMatch;
                size_t dist = (size_t)((a & 0xFu) << 8) + (size_t)c + 1;
                size_t start = out.size() - dist;
                for (size_t q = 0; q < len && out.size() < orig; ++q)
                    out.push_back(out[start + q]);
            }
        }
    }
    return out;
}

bool levelFromName(const std::string& s, Level& out) {
    if (s == "off" || s == "none" || s == "0") {
        out = Level::Off;
        return true;
    }
    if (s == "medium" || s == "med" || s == "1") {
        out = Level::Medium;
        return true;
    }
    if (s == "high" || s == "max" || s == "2") {
        out = Level::High;
        return true;
    }
    return false;
}

Level autoLevelForLines(size_t lines) {
    if (lines <= 10000) return Level::Medium;
    return Level::High;
}

const char* levelName(Level lv) {
    switch (lv) {
        case Level::Off:
            return "off";
        case Level::Medium:
            return "medium";
        case Level::High:
            return "high";
    }
    return "off";
}

size_t countLines(const std::string& source) {
    size_t lines = 1;
    for (char c : source)
        if (c == '\n') ++lines;
    return lines;
}

}
}
