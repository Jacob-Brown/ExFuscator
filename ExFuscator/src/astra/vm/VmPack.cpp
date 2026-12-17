/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/vm/VmPack.hpp"

#include "astra/vm/VmCrypto.hpp"

#include <algorithm>
#include <cstring>
#include <vector>

namespace astra {
namespace vm {

namespace {

void pushU4(std::string& s, std::uint32_t v) {
    s.push_back((char)((v >> 24) & 0xFFu));
    s.push_back((char)((v >> 16) & 0xFFu));
    s.push_back((char)((v >> 8) & 0xFFu));
    s.push_back((char)(v & 0xFFu));
}

const size_t kHashSlots = 1u << 17;
const size_t kHashMask = kHashSlots - 1;

const int kMaxChain = 128;

struct PackCtx {
    std::vector<int> head;
    std::vector<unsigned> stamp;
    std::vector<int> prev;
    unsigned gen = 0;
    PackCtx() : head(kHashSlots, -1), stamp(kHashSlots, 0) {}
};

inline size_t hash4(const unsigned char* p, size_t pos) {
    std::uint32_t v = ((std::uint32_t)p[pos] << 20) ^
                      ((std::uint32_t)p[pos + 1] << 12) ^
                      ((std::uint32_t)p[pos + 2] << 4) ^
                      (std::uint32_t)p[pos + 3];
    return (size_t)(v & kHashMask);
}

size_t findMatch(PackCtx& cx, const unsigned char* p, size_t n, size_t i,
                 size_t& bestOff) {
    size_t bestLen = 0;
    bestOff = 0;
    if (i + 4 > n) return 0;
    size_t h = hash4(p, i);
    if (cx.stamp[h] != cx.gen) return 0;
    int c = cx.head[h];
    int depth = kMaxChain;

    size_t maxLen = n - i;
    if (maxLen > 4096) maxLen = 4096;
    while (c >= 0 && depth > 0) {
        size_t pos = (size_t)c;
        size_t dist = i - pos;
        if (dist == 0 || dist > 65535) break;
        if (p[pos] != p[i] || p[pos + bestLen] != p[i + bestLen] ||
            p[pos + 1] != p[i + 1]) {
            c = cx.prev[pos];
            --depth;
            continue;
        }
        size_t l = 2;
        while (l + 8 <= maxLen && pos + l + 8 <= n &&
               std::memcmp(p + pos + l, p + i + l, 8) == 0)
            l += 8;
        while (l < maxLen && pos + l < n && p[pos + l] == p[i + l]) ++l;
        if (l > bestLen) {
            bestLen = l;
            bestOff = dist;
            if (l == maxLen) break;
        }
        c = cx.prev[pos];
        --depth;
    }
    if (bestLen < 4) return 0;
    return bestLen;
}

void insertPos(PackCtx& cx, const unsigned char* p, size_t n, size_t i) {
    if (i + 4 > n) return;
    size_t h = hash4(p, i);
    cx.prev[i] = (cx.stamp[h] == cx.gen) ? cx.head[h] : -1;
    cx.head[h] = (int)i;
    cx.stamp[h] = cx.gen;
}

void flushPend(std::string& body, std::string& pend) {
    if (pend.empty()) return;

    size_t h = body.size();
    body.push_back('\0');
    unsigned ll = (unsigned)pend.size();
    if (ll >= 15) {
        unsigned rem = ll - 15;
        while (rem >= 255) { body.push_back((char)255); rem -= 255; }
        body.push_back((char)rem);
    }
    body += pend;
    body[h] = (char)((unsigned char)(ll < 15 ? ll : 15) << 4);
    pend.clear();
}

}

std::string azPack(const std::string& raw) {
    std::string head;
    head.push_back('\0');
    pushU4(head, (std::uint32_t)raw.size());
    if (raw.size() < 24) {
        head += raw;
        return head;
    }

    static thread_local PackCtx cx;
    ++cx.gen;
    if (cx.gen == 0) {
        std::fill(cx.stamp.begin(), cx.stamp.end(), 0u);
        cx.gen = 1;
    }

    const unsigned char* p = (const unsigned char*)raw.data();
    const size_t n = raw.size();
    if (cx.prev.size() < n) cx.prev.resize(n);

    std::string body;
    std::string pend;
    body.reserve(n);
    size_t i = 0;
    while (i < n) {
        size_t off1 = 0;
        size_t len1 = findMatch(cx, p, n, i, off1);


        if (len1 >= 4 && len1 < 10 && i + 1 < n) {
            size_t off2 = 0;
            size_t len2 = findMatch(cx, p, n, i + 1, off2);
            if (len2 > len1 + 1) {
                pend.push_back((char)p[i]);
                insertPos(cx, p, n, i);
                ++i;
                continue;
            }
        }
        if (len1 >= 4) {

            size_t ll = pend.size(), ml = len1 - 3;
            size_t h = body.size();
            body.push_back('\0');
            if (ll >= 15) {
                unsigned rem = (unsigned)(ll - 15);
                while (rem >= 255) { body.push_back((char)255); rem -= 255; }
                body.push_back((char)rem);
            }
            body += pend;
            pend.clear();
            body.push_back((char)(off1 & 0xFFu));
            body.push_back((char)((off1 >> 8) & 0xFFu));
            body[h] = (char)(((unsigned char)(ll < 15 ? ll : 15) << 4) |
                             (unsigned char)(ml < 15 ? ml : 15));
            if (ml >= 15) {
                unsigned rem = (unsigned)(ml - 15);
                while (rem >= 255) { body.push_back((char)255); rem -= 255; }
                body.push_back((char)rem);
            }
            for (size_t q = i; q < i + len1; ++q) insertPos(cx, p, n, q);
            i += len1;
        } else {
            pend.push_back((char)p[i]);
            insertPos(cx, p, n, i);
            ++i;
        }
    }
    flushPend(body, pend);

    if (body.size() + 5 >= raw.size()) {
        head += raw;
        return head;
    }
    head[0] = (char)1;
    pushU4(head, (std::uint32_t)body.size());
    head += body;
    return head;
}

std::string azUnpack(const std::string& packed) {
    const auto rd = [&packed](size_t off) -> std::uint32_t {
        return ((std::uint32_t)(std::uint8_t)packed[off] << 24) |
               ((std::uint32_t)(std::uint8_t)packed[off + 1] << 16) |
               ((std::uint32_t)(std::uint8_t)packed[off + 2] << 8) |
               (std::uint32_t)(std::uint8_t)packed[off + 3];
    };
    const unsigned char md = (unsigned char)packed[0];
    const size_t dn = packed.size();
    if (md == 0) {
        const std::uint32_t rl = rd(1);
        if (5 + rl != dn) return std::string();
        return packed.substr(5, rl);
    }
    const std::uint32_t rl = rd(1);
    const std::uint32_t cl = rd(5);
    if (9 + cl != dn) return std::string();
    if (rl > 256 * dn + 4096) return std::string();
    std::string t;
    t.reserve(rl);
    const unsigned char* s = (const unsigned char*)packed.data() + 9;
    size_t i = 0;
    size_t o = 0;
    while (i < cl) {
        unsigned tkn = s[i]; ++i;
        unsigned ll = tkn >> 4;
        if (ll == 15) {
            if (i >= cl) return std::string();
            unsigned e;
            do { e = s[i]; ++i; ll += e; } while (e == 255 && i < cl);
            if (e == 255 && i >= cl) return std::string();
        }
        if (i + ll > cl || o + ll > rl) return std::string();
        t.append((const char*)s + i, ll);
        i += ll;
        o += ll;
        unsigned ml = tkn & 15;
        if (ml > 0) {
            if (i + 2 > cl) return std::string();
            unsigned off = s[i] + s[i + 1] * 256;
            i += 2;
            if (ml == 15) {
                if (i >= cl) return std::string();
                unsigned e;
                do { e = s[i]; ++i; ml += e; } while (e == 255 && i < cl);
                if (e == 255 && i >= cl) return std::string();
            }
            if (o < off || o == 0) return std::string();
            const size_t src = o - off;
            if (o + ml + 3 > rl) return std::string();
            for (unsigned j = 0; j < ml + 3; ++j) {
                t.push_back(t[src + j]);
                ++o;
            }
        }
    }
    if (o != rl) return std::string();
    return t;
}

std::string b85Alphabet(std::uint32_t buildSeed) {
    std::vector<char> pool;
    for (int c = 33; c <= 126; ++c) {
        if (c == 34 || c == 92 || c == 64) continue;
        pool.push_back((char)c);
    }
    std::uint32_t st = mixIdx(buildSeed, g_bc.als);
    for (int i = 90; i >= 1; --i) {
        st = lehmer(st);
        int j = (int)(st % (std::uint32_t)(i + 1));
        std::swap(pool[(size_t)i], pool[(size_t)j]);
    }
    return std::string(pool.begin(), pool.end());
}

std::string b85Encode(const std::string& in, const std::string& alpha) {
    std::string out;
    out.reserve(((in.size() + 3) / 4) * 5);
    size_t i = 0;
    while (i + 4 <= in.size()) {
        std::uint32_t v = (std::uint32_t)(unsigned char)in[i] |
                          ((std::uint32_t)(unsigned char)in[i + 1] << 8) |
                          ((std::uint32_t)(unsigned char)in[i + 2] << 16) |
                          ((std::uint32_t)(unsigned char)in[i + 3] << 24);
        char d[5];
        for (int j = 0; j < 5; ++j) { d[j] = alpha[v % 91u]; v /= 91u; }
        out.append(d, 5);
        i += 4;
    }
    size_t rem = in.size() - i;
    if (rem > 0) {
        std::uint32_t v = 0;
        for (size_t j = 0; j < rem; ++j)
            v |= (std::uint32_t)(unsigned char)in[i + j] << (8 * j);
        char d[5];
        for (int j = 0; j < 5; ++j) { d[j] = alpha[v % 91u]; v /= 91u; }
        out.append(d, rem + 1);
    }
    return out;
}

namespace {


constexpr int kHuffMaxLen = 15;

struct HuffTable {
    std::uint8_t lens[256];
    std::uint32_t codes[256];
    std::uint32_t maxLen = 0;
};

void huffLengths(const std::uint64_t* freq, HuffTable& t) {
    for (int s = 0; s < 256; ++s) t.lens[s] = 0;
    int n = 0;
    for (int s = 0; s < 256; ++s)
        if (freq[s] > 0) ++n;
    if (n == 0) return;
    if (n == 1) {
        for (int s = 0; s < 256; ++s)
            if (freq[s] > 0) t.lens[s] = 1;
        return;
    }

    struct Item {
        std::uint64_t w;
        std::vector<std::pair<int, int>> counts;
    };
    std::vector<Item> items;
    items.reserve((size_t)n);
    for (int s = 0; s < 256; ++s)
        if (freq[s] > 0) items.push_back({freq[s], {{s, 1}}});
    std::sort(items.begin(), items.end(), [](const Item& a, const Item& b) {
        if (a.w != b.w) return a.w < b.w;
        return a.counts.front().first < b.counts.front().first;
    });

    std::vector<Item> cur = items;
    for (int level = 1; level < kHuffMaxLen; ++level) {
        std::vector<Item> pkgs;
        pkgs.reserve(cur.size() / 2 + 1);
        for (size_t i = 0; i + 1 < cur.size(); i += 2) {
            Item p;
            p.w = cur[i].w + cur[i + 1].w;
            p.counts = cur[i].counts;
            for (const auto& c : cur[i + 1].counts) {
                auto it = std::lower_bound(
                    p.counts.begin(), p.counts.end(), c.first,
                    [](const std::pair<int, int>& a, int s) { return a.first < s; });
                if (it != p.counts.end() && it->first == c.first)
                    it->second += c.second;
                else
                    p.counts.insert(it, c);
            }
            pkgs.push_back(std::move(p));
        }
        std::vector<Item> merged;
        merged.reserve(pkgs.size() + items.size());
        std::merge(pkgs.begin(), pkgs.end(), items.begin(), items.end(),
                   std::back_inserter(merged),
                   [](const Item& a, const Item& b) { return a.w < b.w; });
        cur = std::move(merged);
    }

    const size_t take = (size_t)(2 * (n - 1));
    for (size_t i = 0; i < take && i < cur.size(); ++i)
        for (const auto& c : cur[i].counts)
            t.lens[(size_t)c.first] += (std::uint8_t)c.second;
}

void huffAssign(HuffTable& t) {
    std::uint32_t bl[kHuffMaxLen + 1] = {0};
    t.maxLen = 0;
    for (int s = 0; s < 256; ++s) {
        if (t.lens[s] > kHuffMaxLen) t.lens[s] = kHuffMaxLen;
        if (t.lens[s] > 0) {
            ++bl[t.lens[s]];
            if (t.lens[s] > t.maxLen) t.maxLen = t.lens[s];
        }
    }
    std::uint32_t next[kHuffMaxLen + 1] = {0};
    std::uint32_t code = 0;
    for (int l = 1; l <= kHuffMaxLen; ++l) {
        next[l] = code;
        code = (code + bl[l]) << 1;
    }
    for (int s = 0; s < 256; ++s)
        if (t.lens[s] > 0) t.codes[s] = next[t.lens[s]]++;
}

struct BitW {
    std::string out;
    std::uint32_t acc = 0;
    int bc = 0;


    void put(std::uint32_t code, int len) {
        acc = (acc << len) | (code & ((1u << len) - 1u));
        bc += len;
        while (bc >= 8) {
            bc -= 8;
            out.push_back((char)(std::uint8_t)((acc >> bc) & 0xFFu));
        }
        acc &= (1u << bc) - 1u;
    }
    void flush() {
        if (bc > 0) {
            out.push_back((char)(std::uint8_t)(acc << (8 - bc)));
            acc = 0;
            bc = 0;
        }
    }
};

}

std::string huffPack(const std::string& raw, std::uint32_t blockSize,
                     std::uint32_t frame) {


    if (blockSize < 64) blockSize = 4096;
    if (blockSize > 32766) blockSize = 32766;


    if (frame > 1) frame = 1;
    const size_t n = raw.size();
    const unsigned char* p = (const unsigned char*)raw.data();

    std::uint64_t freq[256] = {0};
    for (size_t i = 0; i < n; ++i) ++freq[p[i]];
    HuffTable t;
    huffLengths(freq, t);
    huffAssign(t);


    std::uint64_t bitsAll = 0;
    for (int s = 0; s < 256; ++s) bitsAll += freq[s] * t.lens[s];
    const std::uint64_t blocksAll =
        (n + (std::uint64_t)blockSize - 1) / (std::uint64_t)blockSize;
    const std::uint64_t huffCost =
        (bitsAll + 7) / 8 + 137ull + 2ull * blocksAll + 32ull;
    const bool useHuff = n > 0 && huffCost < (std::uint64_t)n;


    if (!useHuff) frame = 0;

    std::string out;
    auto u1 = [&](std::uint32_t v) { out.push_back((char)(std::uint8_t)(v & 0xFFu)); };
    auto u2 = [&](std::uint32_t v) {
        out.push_back((char)(std::uint8_t)((v >> 8) & 0xFFu));
        out.push_back((char)(std::uint8_t)(v & 0xFFu));
    };
    auto u4 = [&](std::uint64_t v) {
        u1((std::uint32_t)((v >> 24) & 0xFFu));
        u1((std::uint32_t)((v >> 16) & 0xFFu));
        u1((std::uint32_t)((v >> 8) & 0xFFu));
        u1((std::uint32_t)(v & 0xFFu));
    };

    u4(n);
    u1(useHuff ? (((frame & 1u) << 4) | t.maxLen) : 0u);
    u2((std::uint32_t)blocksAll);
    u2(blockSize);
    if (useHuff) {
        for (int i = 0; i < 128; ++i) {
            unsigned hi = (unsigned)t.lens[i * 2];
            unsigned lo = (unsigned)t.lens[i * 2 + 1];
            u1((hi << 4) | lo);
        }
    }

    struct Blk {
        std::uint32_t hdr;
        std::string data;
    };
    std::vector<Blk> blks;
    blks.reserve((size_t)blocksAll);
    for (std::uint32_t b = 0; b < blocksAll; ++b) {
        const size_t b0 = (size_t)b * blockSize;
        const size_t b1 = (b0 + blockSize <= n) ? b0 + blockSize : n;
        const size_t bn = b1 - b0;
        if (!useHuff) {
            blks.push_back({(std::uint32_t)bn, raw.substr(b0, bn)});
            continue;
        }
        std::uint64_t bits = 0;
        for (size_t i = b0; i < b1; ++i) bits += t.lens[p[i]];
        const size_t encLen = (size_t)((bits + 7) / 8);
        if (encLen < bn) {
            BitW bw;
            bw.out.reserve(encLen + 1);
            for (size_t i = b0; i < b1; ++i)
                bw.put(t.codes[p[i]], (int)t.lens[p[i]]);
            bw.flush();
            blks.push_back({0x8000u | (std::uint32_t)bw.out.size(),
                            std::move(bw.out)});
        } else {
            blks.push_back({(std::uint32_t)bn, raw.substr(b0, bn)});
        }
    }


    if (frame == 0) {
        for (const auto& bl : blks) {
            u2(bl.hdr);
            out += bl.data;
        }
    } else {
        for (const auto& bl : blks) u2(bl.hdr);
        for (const auto& bl : blks) out += bl.data;
    }
    return out;
}

std::string huffUnpack(const std::string& packed) {
    const unsigned char* d = (const unsigned char*)packed.data();
    const size_t dn = packed.size();
    if (dn < (size_t)9) return std::string();
    const size_t L = ((size_t)d[0] << 24) | ((size_t)d[1] << 16) |
                     ((size_t)d[2] << 8) | (size_t)d[3];
    const unsigned mbyte = d[4];
    const unsigned frame = (mbyte >> 4) & 15u;
    const unsigned maxLen = mbyte & 15u;
    const size_t blocks = ((size_t)d[5] << 8) | (size_t)d[6];
    const size_t blkSz = ((size_t)d[7] << 8) | (size_t)d[8];
    if (frame > 1u || maxLen > (unsigned)kHuffMaxLen || blkSz < 1)
        return std::string();

    HuffTable t;
    for (int s = 0; s < 256; ++s) t.lens[s] = 0;
    if (maxLen > 0) {
        if (dn < (size_t)9 + 128) return std::string();
        for (int i = 0; i < 128; ++i) {
            unsigned b = d[9 + i];
            unsigned hi = b >> 4, lo = b & 15u;
            if (hi > (unsigned)kHuffMaxLen || lo > (unsigned)kHuffMaxLen)
                return std::string();
            if (hi > 0) t.lens[i * 2] = (std::uint8_t)hi;
            if (lo > 0) t.lens[i * 2 + 1] = (std::uint8_t)lo;
        }
    }


    std::uint32_t bl[kHuffMaxLen + 1] = {0};
    for (int s = 0; s < 256; ++s)
        if (t.lens[s] > 0) ++bl[t.lens[s]];
    std::uint32_t fst[kHuffMaxLen + 1] = {0};
    {
        std::uint32_t cc = 0;
        for (int l = 1; l <= kHuffMaxLen; ++l) {
            fst[l] = cc;
            cc = (cc + bl[l]) << 1;
        }
    }
    std::vector<std::vector<int>> rows(kHuffMaxLen + 1);
    for (int s = 0; s < 256; ++s)
        if (t.lens[s] > 0) rows[t.lens[s]].push_back(s);

    size_t pos = maxLen > 0 ? (size_t)9 + 128 : (size_t)9;
    std::string out;
    out.reserve(L);
    size_t rem = L;

    std::vector<std::uint32_t> hdrv;
    if (frame == 1) {
        if (blocks > (dn - pos) / 2) return std::string();
        hdrv.resize(blocks);
        for (size_t b = 0; b < blocks; ++b)
            hdrv[b] = ((std::uint32_t)d[pos + 2 * b] << 8) |
                      (std::uint32_t)d[pos + 2 * b + 1];
        pos += 2 * blocks;
    }
    for (size_t b = 0; b < blocks; ++b) {
        unsigned hdr;
        if (frame == 1) {
            hdr = hdrv[b];
        } else {
            if (pos + 2 > dn) return std::string();
            hdr = ((unsigned)d[pos] << 8) | (unsigned)d[pos + 1];
            pos += 2;
        }
        const bool isHuff = (hdr & 0x8000u) != 0;
        const size_t el = hdr & 0x7FFFu;
        const size_t take = blkSz < rem ? blkSz : rem;
        if (pos + el > dn) return std::string();
        if (!isHuff) {
            if (el != take) return std::string();
            out.append(packed, pos, el);
            pos += el;
        } else {
            std::uint32_t acc = 0;
            int bc = 0;
            size_t bp = pos;
            const size_t bend = pos + el;
            for (size_t i = 0; i < take; ++i) {
                std::uint32_t code = 0;
                int ln = 0;
                bool hit = false;
                while (ln < (int)maxLen) {
                    if (bc == 0) {
                        if (bp >= bend) return std::string();
                        acc = d[bp++];
                        bc = 8;
                    }
                    --bc;
                    code = (code << 1) | ((acc >> bc) & 1u);
                    ++ln;
                    const std::uint32_t c0 = bl[ln];
                    if (c0 > 0 && code - fst[ln] < c0) {
                        const std::uint32_t j = code - fst[ln];
                        out.push_back((char)rows[ln][(size_t)j]);
                        hit = true;
                        break;
                    }
                }
                if (!hit) return std::string();
            }
            pos = bend;
        }
        rem -= take;
    }
    if (rem != 0 || pos != dn) return std::string();
    return out;
}

}
}
