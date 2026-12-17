/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/vm/VmCodegen.hpp"

#include <cmath>
#include <cstdio>
#include <iostream>
#include <cstdlib>
#include <unordered_set>

namespace astra {
namespace vm {

namespace {

int swapCompareOp(int op) {
    switch (op) {
        case VOP_IFLT: return VOP_IFGT;
        case VOP_IFLE: return VOP_IFGE;
        case VOP_IFGT: return VOP_IFLT;
        case VOP_IFGE: return VOP_IFLE;
        default: return op;
    }
}

int complementOp(int op) {
    switch (op) {
        case VOP_IFEQ: return VOP_IFNE;
        case VOP_IFNE: return VOP_IFEQ;
        case VOP_IFLT: return VOP_IFGE;
        case VOP_IFLE: return VOP_IFGT;
        case VOP_IFGT: return VOP_IFLE;
        case VOP_IFGE: return VOP_IFLT;
        case VOP_JIFF: return VOP_JIFT;
        case VOP_JIFT: return VOP_JIFF;
        case VOP_IFEK: return VOP_IFNK;
        case VOP_IFNK: return VOP_IFEK;
        case VOP_IFLTK: return VOP_IFGEK;
        case VOP_IFLEK: return VOP_IFGTK;
        case VOP_IFGTK: return VOP_IFLEK;
        case VOP_IFGEK: return VOP_IFLTK;
        case VOP_IFKLT: return VOP_IFKGE;
        case VOP_IFKLE: return VOP_IFKGT;
        case VOP_IFKGT: return VOP_IFKLE;
        case VOP_IFKGE: return VOP_IFKLT;
        case VOP_FLEQ: return VOP_FLNE;
        case VOP_FLNE: return VOP_FLEQ;
        case VOP_FLLT: return VOP_FLGE;
        case VOP_FLLE: return VOP_FLGT;
        case VOP_FLGT: return VOP_FLLE;
        case VOP_FLGE: return VOP_FLLT;
        case VOP_GKFT: return VOP_NGKF;
        case VOP_NGKF: return VOP_GKFT;
        default: return op;
    }
}

bool onlyAReg(int op) {
    switch (op) {
        case VOP_LOADK: case VOP_GETGLOBAL: case VOP_SETGLOBAL: case VOP_CLOSURE:
        case VOP_RETK: case VOP_LOADINT: case VOP_LOADNIL: case VOP_LOADTRUE:
        case VOP_LOADFALSE: case VOP_NEWTABLE: case VOP_DISPATCH: case VOP_VARARG:
        case VOP_VARARG1: case VOP_GETUPVAL: case VOP_SETUPVAL: case VOP_JIFF:
        case VOP_JIFT: case VOP_JMP: case VOP_CALL: case VOP_CALLM: case VOP_TAILCALL:
        case VOP_SPILL: case VOP_SETLIST: case VOP_FORPREP: case VOP_FORLOOP:
        case VOP_TFOR: case VOP_RET: case VOP_RETM: case VOP_CLOSE: case VOP_GETGF:
        case VOP_GCALL: case VOP_GTAIL: case VOP_TSETK:
        case VOP_RET0: case VOP_FORPREP1: case VOP_FORLOOP1: case VOP_LOAD2K:
            return true;
        default:
            return false;
    }
}

bool isCountB(int op) {
    switch (op) {
        case VOP_RET: case VOP_RETM: case VOP_TAILCALL: case VOP_CALL:
        case VOP_CALLM: case VOP_SPILL: case VOP_VARARG: case VOP_SETLIST:
        case VOP_CRET: case VOP_CRTM: case VOP_CALL1: case VOP_CALL2:
        case VOP_CALL3: case VOP_CALL4: case VOP_NEWTAB_LIST:
            return true;
        default:
            return false;
    }
}

bool exitsBlock(int op, bool jump) {
    if (jump) return true;
    return op == VOP_RET || op == VOP_RETM || op == VOP_TAILCALL ||
           op == VOP_MTAIL || op == VOP_GTAIL || op == VOP_KRET ||
           op == VOP_CRET || op == VOP_SCT || op == VOP_CRTM ||
           op == VOP_RET0 || op == VOP_RET1;
}

bool hardExit(int op, bool jump) {
    if (!jump) return op == VOP_RET || op == VOP_RETM || op == VOP_TAILCALL ||
                      op == VOP_MTAIL || op == VOP_GTAIL || op == VOP_KRET ||
                      op == VOP_CRET || op == VOP_SCT || op == VOP_CRTM ||
                      op == VOP_RET0 || op == VOP_RET1;
    return op == VOP_JMP || op == VOP_FORPREP;
}

struct BlockInfo {
    int origStart = -1;
    int start = 0;
    int end = 0;
    int fall = -1;
    int fallBlk = -1;
    int newStart = -1;
    bool term = false;
};

std::vector<BlockInfo> blockify(const VProto& p) {
    std::vector<BlockInfo> list;
    int n = (int)p.code.size();
    if (n == 0) return list;
    std::vector<char> leader(n, 0);
    leader[0] = 1;
    for (const VInstr& in : p.code)
        if (in.jump && in.target >= 0 && in.target < n) leader[in.target] = 1;
    for (int i = 0; i < n; ++i)
        if (exitsBlock(p.code[i].op, p.code[i].jump) && i + 1 < n) leader[i + 1] = 1;
    for (int i = 0; i < n; ++i) {
        if (leader[i]) {
            BlockInfo b;
            b.origStart = i;
            b.start = i;
            list.push_back(b);
        }
    }
    for (size_t bi = 0; bi < list.size(); ++bi) {
        int bend = (bi + 1 < list.size()) ? list[bi + 1].start - 1 : n - 1;
        list[bi].end = bend;
        const VInstr& in = p.code[bend];
        if (hardExit(in.op, in.jump)) {
            list[bi].term = true;
        } else {
            list[bi].fall = bend + 1;
            list[bi].term = true;
        }
    }
    for (size_t bi = 0; bi < list.size(); ++bi) {
        if (list[bi].fall < 0) continue;
        for (size_t bj = 0; bj < list.size(); ++bj)
            if (list[bj].origStart == list[bi].fall) {
                list[bi].fallBlk = (int)bj;
                break;
            }
    }
    return list;
}

void normalizeFallthroughs(VProto& p, std::vector<BlockInfo>& blocks,
                           std::vector<int>& tmap) {
    std::vector<VInstr> out;
    tmap.assign((size_t)p.code.size(), -1);
    for (BlockInfo& b : blocks) {
        int bstart = (int)out.size();
        for (int i = b.start; i <= b.end; ++i) {
            tmap[i] = (int)out.size();
            out.push_back(p.code[i]);
        }
        if (b.fall >= 0) {
            VInstr jm;
            jm.op = VOP_JMP;
            jm.jump = true;
            jm.target = b.fall;
            out.push_back(jm);
        }
        b.start = bstart;
        b.end = (int)out.size() - 1;
    }
    for (auto& in : out)
        if (in.jump && in.target >= 0 && in.target < (int)tmap.size())
            in.target = tmap[in.target];
    p.code = std::move(out);
}

std::vector<char> hotRanges(const VProto& p);

bool regIsFreshInt(const std::vector<char>& leader, const VProto& p, size_t i, int reg) {
    (void)p;
    if (reg <= 0) return false;
    int j = (int)i - 1;
    while (j >= 0) {
        const VInstr& q = p.code[(size_t)j];
        if (leader[(size_t)j] || q.jump) return false;
        switch (q.op) {
            case VOP_LOADINT:
                if (q.a == reg) return true;
                break;
            case VOP_CALL: case VOP_CALLM: case VOP_TAILCALL:
            case VOP_VARARG: case VOP_VARARG1: case VOP_SPILL:
            case VOP_SETLIST: case VOP_TFOR: case VOP_FORPREP:
            case VOP_FORLOOP: case VOP_FORPREP1: case VOP_FORLOOP1:
            case VOP_NEWTAB_LIST:
                if (reg >= q.a) return false;
                break;
            default:
                if (q.a == reg) return false;
                break;
        }
        --j;
    }
    return false;
}

bool opWritesSingleA(int op) {
    switch (op) {
        case VOP_MOVE: case VOP_LOADNIL: case VOP_LOADTRUE: case VOP_LOADFALSE:
        case VOP_LOADINT: case VOP_LOADK: case VOP_GETGLOBAL: case VOP_GETUPVAL:
        case VOP_NEWTABLE: case VOP_GETT: case VOP_GETT_K:
        case VOP_ADD: case VOP_SUB: case VOP_MUL: case VOP_DIV: case VOP_MOD:
        case VOP_POW: case VOP_ADDK: case VOP_SUBK: case VOP_MULK: case VOP_DIVK:
        case VOP_MODK: case VOP_POWK: case VOP_UNM: case VOP_NOT: case VOP_LEN:
        case VOP_ADDI: case VOP_SUBI: case VOP_MULI: case VOP_RSUBK:
        case VOP_RDIVK: case VOP_RPOWK: case VOP_KARITH: case VOP_TGET2:
        case VOP_TGETC: case VOP_TADDK: case VOP_GETT_I: case VOP_CONCATK:
        case VOP_CONCAT2: case VOP_GETTK: case VOP_GETTRK: case VOP_GETGF:
        case VOP_VARARG1: case VOP_SELF:
            return true;
        default:
            return false;
    }
}

bool opReadsFieldsOnly(int op) {
    switch (op) {
        case VOP_SETGLOBAL: case VOP_SETUPVAL: case VOP_SETT: case VOP_SETT_K:
        case VOP_SETT_I: case VOP_SETTRK: case VOP_TSETK: case VOP_MVSETK:
        case VOP_KRET: case VOP_RETK: case VOP_RET0: case VOP_RET1:
        case VOP_DISPATCH: case VOP_STATEJMP:
            return true;
        default:
            return false;
    }
}

bool regDeadAfter(const VProto& p, size_t start, int reg) {
    if (reg <= 0) return false;
    const size_t n = p.code.size();
    size_t cap = start + 512;
    if (cap > n) cap = n;
    for (size_t j = start; j < cap; ++j) {
        const VInstr& q = p.code[j];
        const int a = q.a, b = q.b, c = q.c;
        if (q.jump) return false;
        if (isWindowCanon(q.op)) return false;
        if (opWritesSingleA(q.op)) {
            if (b == reg || c == reg) return false;
            if (a == reg) return true;
            continue;
        }
        if (opReadsFieldsOnly(q.op)) {
            if (a == reg || b == reg || c == reg) return false;
            continue;
        }
        if (q.op >= VOP_DECOY0 && q.op <= VOP_DECOY11) {

            if (b == reg || c == reg) return false;
            if (a == reg) return true;
            continue;
        }
        switch (q.op) {
            case VOP_CLOSURE: case VOP_CLOSE:
                return false;
            case VOP_CALL: case VOP_CALLM:

                if (reg >= a && reg <= a + b + 1) return false;
                continue;
            case VOP_CALL1: case VOP_CALL2: case VOP_CALL3: case VOP_CALL4:
                if (reg >= a && reg <= a + (q.op == VOP_CALL1 ? 1
                          : q.op == VOP_CALL2 ? 2 : q.op == VOP_CALL3 ? 3 : 4)) return false;
                continue;
            case VOP_MCALL: case VOP_GCALL:

                if (a == reg) return true;
                if (reg >= a + 1 && reg <= a + b) return false;
                continue;
            case VOP_SCALL:
                if (a == reg) return true;
                if (reg >= a + 1 && reg <= a + b) return false;
                continue;
            case VOP_MTAIL: case VOP_GTAIL:
                if (a == reg) return true;
                if (reg >= a + 1 && reg <= a + b) return false;
                continue;
            case VOP_TAILCALL: case VOP_RET:
                if (reg >= a && reg <= a + b) return false;
                continue;
            case VOP_RETM:
                if (reg >= a && reg <= a + c + 1) return false;
                continue;
            case VOP_CRTM:
                if (reg >= a && reg <= a + c + 1) return false;
                continue;
            case VOP_CRET:
                if (reg >= a && reg <= a + c + 1) return false;
                continue;
            case VOP_SPILL:
                if (a == reg) return false;
                if (reg >= a + 1 && reg <= a + c) return true;
                continue;
            case VOP_VARARG:
                if (c == 0) {
                    if (a == reg) return true;
                } else if (reg >= a && reg <= a + c - 2) return true;
                continue;
            case VOP_SETLIST:

                if (reg >= a && reg <= a + b) return false;
                continue;
            case VOP_CONCAT:

                if (reg >= b && reg <= c) return false;
                if (a == reg) return true;
                continue;
            case VOP_CONCAT3:
                if (b == reg || c + 1 == reg || c + 2 == reg) return false;
                if (a == reg) return true;
                continue;
            case VOP_LOAD2K: case VOP_MOVE2:
                if (a == reg) return true;
                if (q.op == VOP_MOVE2 && c + 1 == reg) return false;
                continue;
            case VOP_NEWTAB_LIST:
                if (a == reg) return true;
                if (reg >= a + 1 && reg <= a + c + 1) return false;
                continue;
            case VOP_TFOR:
                if (reg >= a && reg <= a + 2 + c + 1) return false;
                continue;
            default:
                return false;
        }
    }
    if (cap < n) return false;
    return true;
}

void passArithProto(VProto& p, Rng& rng, double chance) {
    std::vector<VInstr> out;
    std::vector<int> map(p.code.size(), -1);

    std::vector<char> leader(p.code.size(), 0);
    for (const VInstr& q : p.code)
        if (q.jump && q.target >= 0 && q.target < (int)p.code.size())
            leader[(size_t)q.target] = 1;
    int treg = p.nregs + 1;
    bool usedT = false;
    for (size_t i = 0; i < p.code.size(); ++i) {
        const VInstr& in = p.code[i];
        map[i] = (int)out.size();
        int src = -1;
        if ((in.op == VOP_ADD || in.op == VOP_SUB) && rng.chance(chance)) {
            if (regIsFreshInt(leader, p, i, in.c)) src = 0;
            else if (in.op == VOP_ADD && regIsFreshInt(leader, p, i, in.b)) src = 1;
        }
        if (src >= 0 && src <= 1) {
            VInstr un;
            un.op = VOP_UNM;
            un.a = treg;
            un.b = src == 0 ? in.c : in.b;
            out.push_back(un);
            VInstr nx = in;
            nx.op = (in.op == VOP_ADD) ? VOP_SUB : VOP_ADD;
            if (src == 0) {
                nx.c = treg;
            } else {
                nx.b = in.c;
                nx.c = treg;
            }
            out.push_back(nx);
            usedT = true;
            continue;
        }
        out.push_back(in);
    }
    if (usedT) p.nregs += 1;
    for (auto& in : out)
        if (in.jump && in.target >= 0 && in.target < (int)map.size() && map[in.target] >= 0)
            in.target = map[in.target];
    p.code = std::move(out);
}

void passBranchXformProto(VProto& p, Rng& rng, double chance) {
    std::vector<char> hot = hotRanges(p);
    std::vector<VInstr> out;
    std::vector<int> map(p.code.size(), -1);
    std::vector<std::pair<int, int>> patch;
    for (size_t i = 0; i < p.code.size(); ++i) {
        VInstr in = p.code[i];
        map[i] = (int)out.size();
        if (in.jump && in.target >= 0 && !hot[(size_t)i] && rng.chance(chance)) {
            int op = in.op;
            if (op == VOP_JMP || op == VOP_FORPREP || op == VOP_FORLOOP ||
                op == VOP_TFOR || op == VOP_FORPREP1 || op == VOP_FORLOOP1) {
                patch.push_back({(int)out.size(), in.target});
                out.push_back(in);
                continue;
            }
            bool swapped = false;
            int swappedOp = op;
            if (op >= VOP_IFEQ && op <= VOP_IFGE && rng.chance(0.5)) {
                swapped = true;
                swappedOp = swapCompareOp(op);
            }
            bool invert = rng.chance(0.5);
            int finalOp = invert ? complementOp(swappedOp) : swappedOp;
            int ia = in.a, ib = in.b;
            if (swapped) std::swap(ia, ib);
            VInstr c1;
            c1.op = finalOp;
            c1.a = ia;
            c1.b = ib;
            c1.c = in.c;
            c1.k = in.k;
            c1.jump = true;
            if (invert) {
                c1.target = (int)out.size() + 2;
                out.push_back(c1);
                VInstr jm;
                jm.op = VOP_JMP;
                jm.jump = true;
                jm.target = in.target;
                patch.push_back({(int)out.size(), in.target});
                out.push_back(jm);
            } else {
                c1.target = in.target;
                patch.push_back({(int)out.size(), in.target});
                out.push_back(c1);
            }
            continue;
        }
        if (in.jump && in.target >= 0) {
            patch.push_back({(int)out.size(), in.target});
        }
        out.push_back(in);
    }
    for (const auto& pp : patch) {
        int pos = pp.first;
        int oldT = pp.second;
        if (oldT >= 0 && oldT < (int)map.size() && map[oldT] >= 0) {
            out[(size_t)pos].target = map[oldT];
        }
    }
    p.code = std::move(out);
}

void passFuseProto(VProto& p, Rng& rng, double chance) {

    static const bool noLive = std::getenv("EXF_NO_LIVE") != nullptr;
    static const bool noTgetc = std::getenv("EXF_NO_TGETC") != nullptr;
    static const bool noTaddk = std::getenv("EXF_NO_TADDK") != nullptr;
    std::vector<char> hot = hotRanges(p);
    std::vector<VInstr>& c = p.code;
    std::vector<VInstr> out;
    std::vector<int> map(c.size(), -1);
    std::vector<char> leader(c.size(), 0);
    for (const VInstr& q : c)
        if (q.jump && q.target >= 0 && q.target < (int)c.size())
            leader[(size_t)q.target] = 1;
    size_t i = 0;
    while (i < c.size()) {
        const VInstr& in = c[i];
        bool fused = false;
        if (i + 1 < c.size() && rng.chance(chance) && !leader[(size_t)(i + 1)]) {
            const VInstr& nx = c[i + 1];
            if (in.op == VOP_GETT_K && nx.op == VOP_CALL && nx.a == in.a) {
                VInstr f;
                f.op = VOP_MCALL;
                f.a = in.a;
                f.b = in.b;
                f.k = in.k;
                f.c = nx.c;
                f.s = nx.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_GETT_K && nx.op == VOP_TAILCALL &&
                       nx.a == in.a && nx.b >= 1) {
                VInstr f;
                f.op = VOP_MTAIL;
                f.a = in.a;
                f.b = in.b;
                f.k = in.k;
                f.s = nx.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_GETT_K &&
                       (nx.op == VOP_CALL1 || nx.op == VOP_CALL2 ||
                        nx.op == VOP_CALL3 || nx.op == VOP_CALL4) && nx.a == in.a) {
                VInstr f;
                f.op = VOP_MCALL;
                f.a = in.a;
                f.b = in.b;
                f.k = in.k;
                f.c = nx.b;
                f.s = nx.op == VOP_CALL1 ? 2 : nx.op == VOP_CALL2 ? 3
                    : nx.op == VOP_CALL3 ? 4 : 5;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_GETT_K && nx.op == VOP_RET &&
                       nx.a == in.a && nx.b == 2) {
                VInstr f;
                f.op = VOP_KRET;
                f.a = in.a;
                f.b = in.b;
                f.k = in.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_CALLM && nx.op == VOP_RET &&
                       nx.a == in.a && in.c == 0 && nx.b == 0) {
                VInstr f;
                f.op = VOP_CRTM;
                f.a = in.a;
                f.b = in.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_CALL && nx.op == VOP_RET &&
                       nx.a == in.a && in.c == 0 && nx.b == 0) {
                VInstr f;
                f.op = VOP_CRET;
                f.a = in.a;
                f.b = in.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_GETGLOBAL && nx.op == VOP_GETT_K &&
                       nx.b == in.a) {
                bool three = false;
                if (i + 2 < c.size() && !leader[(size_t)(i + 2)]) {
                    const VInstr& n2 = c[i + 2];
                    if (n2.op == VOP_CALL && n2.a == nx.a) {
                        VInstr f;
                        f.op = VOP_GCALL;
                        f.a = nx.a;
                        f.b = nx.k;
                        f.k = in.k;
                        f.c = n2.c;
                        f.s = n2.b;
                        out.push_back(f);
                        map[i] = (int)out.size() - 1;
                        map[i + 1] = (int)out.size() - 1;
                        map[i + 2] = (int)out.size() - 1;
                        i += 3;
                        fused = true;
                        three = true;
                    } else if (n2.op == VOP_TAILCALL && n2.a == nx.a &&
                               n2.b >= 1) {
                        VInstr f;
                        f.op = VOP_GTAIL;
                        f.a = nx.a;
                        f.b = nx.k;
                        f.k = in.k;
                        f.s = n2.b;
                        out.push_back(f);
                        map[i] = (int)out.size() - 1;
                        map[i + 1] = (int)out.size() - 1;
                        map[i + 2] = (int)out.size() - 1;
                        i += 3;
                        fused = true;
                        three = true;
                    }
                }
                if (!three) {
                    VInstr f;
                    f.op = VOP_GETGF;
                    f.a = nx.a;
                    f.b = nx.k;
                    f.k = in.k;
                    out.push_back(f);
                    map[i] = (int)out.size() - 1;
                    map[i + 1] = (int)out.size() - 1;
                    i += 2;
                    fused = true;
                }
            } else if (in.op == VOP_SELF && nx.op == VOP_CALL &&
                       nx.a == in.a && nx.b >= 1) {
                VInstr f;
                f.op = VOP_SCALL;
                f.a = in.a;
                f.b = in.b;
                f.k = in.k;
                f.c = nx.c;
                f.s = nx.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_MOVE && nx.op == VOP_RET &&
                       nx.a == in.a && nx.b == 1) {
                VInstr f;
                f.op = VOP_RET;
                f.a = in.b;
                f.b = 1;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_MOVE && nx.op == VOP_MOVE &&
                       nx.a == in.a + 1 && nx.b == in.b + 1) {
                VInstr f;
                f.op = VOP_MOVE2;
                f.a = in.a;
                f.b = in.b;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_LOADK && nx.op == VOP_RET &&
                       nx.a == in.a && nx.b == 1) {
                VInstr f;
                f.op = VOP_RETK;
                f.a = in.a;
                f.k = in.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_LOADK && nx.op == VOP_SETT_K &&
                       nx.a == in.a) {
                VInstr f;
                f.op = VOP_TSETK;
                f.a = nx.b;
                f.b = in.k;
                f.k = nx.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_MOVE && nx.op == VOP_SETT_K &&
                       nx.a == in.a) {
                VInstr f;
                f.op = VOP_MVSETK;
                f.a = nx.b;
                f.b = in.b;
                f.k = nx.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op == VOP_GETT_K && nx.op == VOP_GETT_K &&
                       nx.a == in.a + 1 && nx.b == in.b && in.b != in.a) {
                VInstr f;
                f.op = VOP_TGET2;
                f.a = in.a;
                f.b = in.k;
                f.c = in.b;
                f.k = nx.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (in.op >= VOP_ADDK && in.op <= VOP_POWK &&
                       nx.op >= VOP_ADDK && nx.op <= VOP_POWK &&
                       nx.b == in.a &&
                       (noLive || in.a == nx.a || regDeadAfter(p, i + 2, in.a))) {

                auto kop6 = [](int op) -> int {
                    switch (op) {
                        case VOP_ADDK: return 0;
                        case VOP_SUBK: return 1;
                        case VOP_MULK: return 2;
                        case VOP_DIVK: return 3;
                        case VOP_MODK: return 4;
                        default: return 5;
                    }
                };
                int o1 = kop6(in.op);
                int o2 = kop6(nx.op);
                VInstr f;
                f.op = VOP_KARITH;
                f.a = nx.a;
                f.b = in.k;
                f.c = in.b;
                f.k = nx.k;
                f.s = o1 * 6 + o2 + 1;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (!noTgetc &&
                       in.op == VOP_GETT_K && nx.op == VOP_GETT_K &&
                       nx.b == in.a &&
                       (nx.a == in.a || regDeadAfter(p, i + 2, in.a))) {

                VInstr f;
                f.op = VOP_TGETC;
                f.a = nx.a;
                f.b = in.k;
                f.c = in.b;
                f.k = nx.k;
                out.push_back(f);
                map[i] = (int)out.size() - 1;
                map[i + 1] = (int)out.size() - 1;
                i += 2;
                fused = true;
            } else if (!noTaddk &&
                       in.op == VOP_GETT_K &&
                       ((nx.op >= VOP_ADDK && nx.op <= VOP_POWK) ||
                        nx.op == VOP_RSUBK || nx.op == VOP_RDIVK ||
                        nx.op == VOP_RPOWK || nx.op == VOP_ADDI ||
                        nx.op == VOP_SUBI || nx.op == VOP_MULI ||
                        nx.op == VOP_DIVI) &&
                       nx.b == in.a &&
                       (nx.a == in.a || regDeadAfter(p, i + 2, in.a))) {

                int sel = 0;
                VConst kc;
                switch (nx.op) {
                    case VOP_ADDK: sel = 1; break;
                    case VOP_SUBK: sel = 2; break;
                    case VOP_MULK: sel = 3; break;
                    case VOP_DIVK: sel = 4; break;
                    case VOP_MODK: sel = 5; break;
                    case VOP_POWK: sel = 6; break;
                    case VOP_RSUBK: sel = 7; break;
                    case VOP_RDIVK: sel = 8; break;
                    case VOP_RPOWK: sel = 9; break;
                    case VOP_ADDI: case VOP_MULI:
                    case VOP_SUBI: case VOP_DIVI: {
                        sel = nx.op == VOP_ADDI ? 1 : nx.op == VOP_SUBI ? 2
                            : nx.op == VOP_MULI ? 3 : 4;
                        kc.t = VConst::NUM;
                        kc.n = (double)nx.s;
                        break;
                    }
                    default:
                        sel = 0;
                        break;
                }
                if (sel == 0) {
                    out.push_back(in);
                    map[i] = (int)out.size() - 1;
                    i += 1;
                    fused = true;
                } else {
                    if (kc.t == VConst::NUM) {
                        p.ks.push_back(kc);
                    }
                    VInstr f;
                    f.op = VOP_TADDK;
                    f.a = nx.a;
                    f.b = in.k;
                    f.c = in.b;
                    f.k = nx.k;
                    f.s = sel;
                    if (kc.t == VConst::NUM) f.k = (int)p.ks.size();
                    out.push_back(f);
                    map[i] = (int)out.size() - 1;
                    map[i + 1] = (int)out.size() - 1;
                    i += 2;
                    fused = true;
                }
            }
        }
        if (!fused) {
            out.push_back(in);
            map[i] = (int)out.size() - 1;
            i += 1;
        }
    }
    for (auto& in : out) {
        if (in.jump && in.target >= 0 && in.target < (int)map.size() && map[in.target] >= 0) {
            in.target = map[in.target];
        }
    }
    p.code = std::move(out);
}

std::vector<char> hotRanges(const VProto& p) {
    std::vector<char> hot(p.code.size(), 0);
    for (size_t i = 0; i < p.code.size(); ++i) {
        const VInstr& in = p.code[i];
        if (in.jump && in.target >= 0 && in.target <= (int)i) {
            for (int t = in.target; t <= (int)i; ++t) hot[t] = 1;
        }
    }
    return hot;
}

void passOpaqueProto(VProto& p, Rng& rng, double chance) {
    std::vector<char> hot = hotRanges(p);
    std::vector<VInstr> out;
    std::vector<int> map(p.code.size(), -1);

    std::vector<std::pair<int, int>> probeFix;
    int jbase = (int)rng.range(3);
    int s1 = p.nregs + 1 + jbase;
    int s2 = s1 + 1;
    int s3 = s1 + 2;
    p.nregs += 3 + jbase;
    for (size_t i = 0; i < p.code.size(); ++i) {
        if (rng.chance(chance) && !hot[i]) {
            int k = 2 + (int)rng.range(999);

            int variant = (int)rng.range(16);
            if (std::getenv("EXF_NO_V67")) variant %= 6;
            if (variant >= 10) {
                VInstr l1;
                l1.op = VOP_LOADINT;
                l1.a = s1;
                l1.s = k;
                out.push_back(l1);
                VInstr l2b;
                l2b.op = VOP_LOADINT;
                l2b.a = s2;
                l2b.s = k;
                out.push_back(l2b);
                VInstr l3;
                l3.op = VOP_LOADTRUE;
                l3.a = s3;
                out.push_back(l3);
                int prIdxF = (int)out.size();
                VInstr prF;
                prF.op = variant == 10 ? VOP_JIFT : VOP_JIFF;
                prF.a = s3;
                prF.jump = true;
                out.push_back(prF);
                int nj = 3 + (int)rng.range(6);
                for (int j = 0; j < nj; ++j) {
                    VInstr jn;
                    int sel = (int)rng.range(8);
                    if (sel == 0) {
                        jn.op = VOP_ADD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 1) {
                        jn.op = VOP_SUB;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 2) {
                        jn.op = (int)(VOP_DECOY0 + rng.range(60));
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 3) {
                        jn.op = VOP_MOVE;
                        jn.a = s2;
                        jn.b = s1;
                    } else if (sel == 4) {
                        jn.op = VOP_MUL;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 5) {
                        jn.op = VOP_DIV;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 6) {
                        jn.op = VOP_MOD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else {
                        jn.op = VOP_CONCAT2;
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    }
                    out.push_back(jn);
                }
                int contIdF = (int)out.size();
                out.push_back(p.code[i]);
                map[i] = contIdF;
                out[(size_t)prIdxF].target = contIdF;
                out[(size_t)prIdxF].jump = true;
                probeFix.push_back({prIdxF, contIdF});
                continue;
            }
            if (variant >= 12) {
                VInstr l1;
                l1.op = VOP_LOADINT;
                l1.a = s1;
                l1.s = k;
                out.push_back(l1);
                if (variant == 12) {
                    VInstr mu;
                    mu.op = VOP_MUL;
                    mu.a = s2;
                    mu.b = s1;
                    mu.c = s1;
                    out.push_back(mu);
                    VInstr md;
                    md.op = VOP_MOD;
                    md.a = s2;
                    md.b = s2;
                    md.c = s1;
                    out.push_back(md);
                } else if (variant == 13) {
                    VInstr n1;
                    n1.op = VOP_UNM;
                    n1.a = s2;
                    n1.b = s1;
                    out.push_back(n1);
                    VInstr n2;
                    n2.op = VOP_UNM;
                    n2.a = s2;
                    n2.b = s2;
                    out.push_back(n2);
                } else if (variant == 14) {
                    int j = k + 1 + (int)rng.range(999);
                    VInstr li;
                    li.op = VOP_LOADINT;
                    li.a = s2;
                    li.s = j;
                    out.push_back(li);
                    VInstr ad;
                    ad.op = VOP_ADD;
                    ad.a = s2;
                    ad.b = s2;
                    ad.c = s1;
                    out.push_back(ad);
                    VInstr sb;
                    sb.op = VOP_SUB;
                    sb.a = s2;
                    sb.b = s2;
                    sb.c = s1;
                    out.push_back(sb);
                } else {
                    VInstr ad;
                    ad.op = VOP_ADD;
                    ad.a = s2;
                    ad.b = s1;
                    ad.c = s1;
                    out.push_back(ad);
                    VInstr dv;
                    dv.op = VOP_DIV;
                    dv.a = s2;
                    dv.b = s2;
                    dv.c = s1;
                    out.push_back(dv);
                    VInstr mu;
                    mu.op = VOP_MUL;
                    mu.a = s2;
                    mu.b = s2;
                    mu.c = s1;
                    out.push_back(mu);
                }
                VInstr zl;
                zl.op = VOP_LOADINT;
                zl.a = s3;
                zl.s = 0;
                out.push_back(zl);
                int expect = 0;
                if (variant == 12) expect = 0;
                else if (variant == 13) expect = k;
                else if (variant == 14) expect = k;
                else expect = 2 * k;
                VConst kc12;
                kc12.t = VConst::NUM;
                kc12.n = (double)expect;
                p.ks.push_back(kc12);
                int prIdx12 = (int)out.size();
                VInstr pr12;
                pr12.op = (variant == 12 || variant == 13) ? VOP_IFNK : VOP_IFEK;
                pr12.a = s2;
                pr12.b = 0;
                pr12.k = (int)p.ks.size();
                pr12.jump = true;
                out.push_back(pr12);
                int nj = 3 + (int)rng.range(6);
                for (int j = 0; j < nj; ++j) {
                    VInstr jn;
                    int sel = (int)rng.range(8);
                    if (sel == 0) {
                        jn.op = VOP_ADD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 1) {
                        jn.op = VOP_SUB;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 2) {
                        jn.op = (int)(VOP_DECOY0 + rng.range(60));
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 3) {
                        jn.op = VOP_MOVE;
                        jn.a = s2;
                        jn.b = s1;
                    } else if (sel == 4) {
                        jn.op = VOP_MUL;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 5) {
                        jn.op = VOP_DIV;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 6) {
                        jn.op = VOP_MOD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else {
                        jn.op = VOP_CONCAT2;
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    }
                    out.push_back(jn);
                }
                int contId12 = (int)out.size();
                out.push_back(p.code[i]);
                map[i] = contId12;
                out[(size_t)prIdx12].target = contId12;
                out[(size_t)prIdx12].jump = true;
                probeFix.push_back({prIdx12, contId12});
                continue;
            }
            if (variant >= 6) {
                VInstr l1;
                l1.op = VOP_LOADINT;
                l1.a = s1;
                l1.s = k;
                out.push_back(l1);

                VInstr l2b;
                l2b.op = VOP_LOADINT;
                l2b.a = s2;
                l2b.s = k;
                out.push_back(l2b);
                VInstr l3b;
                l3b.op = VOP_LOADINT;
                l3b.a = s3;
                l3b.s = 0;
                out.push_back(l3b);
                VConst kc;
                kc.t = VConst::NUM;
                kc.n = (double)k;
                p.ks.push_back(kc);
                int prIdx6 = (int)out.size();
                VInstr pr6;
                pr6.op = variant == 6 ? VOP_IFEK
                       : variant == 7 ? VOP_IFNK
                       : variant == 8 ? VOP_IFLEK
                                      : VOP_IFLTK;
                pr6.a = s1;
                pr6.b = 0;
                pr6.k = (int)p.ks.size();
                pr6.jump = true;
                out.push_back(pr6);
                int nj = 3 + (int)rng.range(6);
                for (int j = 0; j < nj; ++j) {
                    VInstr jn;

                    int sel = (int)rng.range(8);
                    if (sel == 0) {
                        jn.op = VOP_ADD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 1) {
                        jn.op = VOP_SUB;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 2) {
                        jn.op = (int)(VOP_DECOY0 + rng.range(60));
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 3) {
                        jn.op = VOP_MOVE;
                        jn.a = s2;
                        jn.b = s1;
                    } else if (sel == 4) {
                        jn.op = VOP_MUL;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 5) {
                        jn.op = VOP_DIV;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else if (sel == 6) {
                        jn.op = VOP_MOD;
                        jn.a = s2;
                        jn.b = s2;
                        jn.c = s1;
                    } else {
                        jn.op = VOP_CONCAT2;
                        jn.a = s3;
                        jn.b = s2;
                        jn.c = s1;
                    }
                    out.push_back(jn);
                }
                int contId6 = (int)out.size();
                out.push_back(p.code[i]);
                map[i] = contId6;
                out[(size_t)prIdx6].target = contId6;
                out[(size_t)prIdx6].jump = true;
                probeFix.push_back({prIdx6, contId6});
                continue;
            }
            VInstr l1;
            l1.op = VOP_LOADINT;
            l1.a = s1;
            l1.s = k;
            out.push_back(l1);
            VInstr l2;
            l2.op = VOP_LOADINT;
            l2.a = s2;
            l2.s = k;
            out.push_back(l2);
            VInstr mu;
            mu.op = variant == 1 ? VOP_SUB
                    : variant == 2 ? VOP_ADD
                    : variant == 3 ? VOP_UNM
                    : variant == 4 ? VOP_DIV
                    : variant == 5 ? VOP_MOD
                                   : VOP_MUL;
            mu.a = s2;
            mu.b = s2;
            mu.c = s1;
            out.push_back(mu);
            VInstr l3;
            l3.op = VOP_LOADINT;
            l3.a = s3;
            l3.s = 0;
            out.push_back(l3);
            int prIdx = (int)out.size();
            VInstr pr;
            pr.op = (variant == 1 || variant == 5) ? VOP_IFEQ
                    : (variant == 2 || variant == 4) ? VOP_IFGT
                                                     : VOP_IFLT;
            pr.a = variant == 2 ? s1 : s2;
            pr.b = variant == 2 ? s2 : (variant == 5 ? s3 : s1);
            pr.jump = true;
            out.push_back(pr);
            int nj = 3 + (int)rng.range(6);
            for (int j = 0; j < nj; ++j) {
                VInstr jn;
                int sel = (int)rng.range(8);
                if (sel == 0) {
                    jn.op = VOP_ADD;
                    jn.a = s2;
                    jn.b = s2;
                    jn.c = s1;
                } else if (sel == 1) {
                    jn.op = VOP_SUB;
                    jn.a = s2;
                    jn.b = s2;
                    jn.c = s1;
                } else if (sel == 2) {
                    jn.op = (int)(VOP_DECOY0 + rng.range(60));
                    jn.a = s3;
                    jn.b = s2;
                    jn.c = s1;
                } else if (sel == 3) {
                    jn.op = VOP_MOVE;
                    jn.a = s2;
                    jn.b = s1;
                } else if (sel == 4) {
                    jn.op = VOP_MUL;
                    jn.a = s2;
                    jn.b = s2;
                    jn.c = s1;
                } else if (sel == 5) {
                    jn.op = VOP_DIV;
                    jn.a = s2;
                    jn.b = s2;
                    jn.c = s1;
                } else if (sel == 6) {
                    jn.op = VOP_MOD;
                    jn.a = s2;
                    jn.b = s2;
                    jn.c = s1;
                } else {
                    jn.op = VOP_CONCAT2;
                    jn.a = s3;
                    jn.b = s2;
                    jn.c = s1;
                }
                out.push_back(jn);
            }
            int contId = (int)out.size();
            out.push_back(p.code[i]);
            map[i] = contId;
            out[prIdx].target = contId;
            out[prIdx].jump = true;
            probeFix.push_back({prIdx, contId});
            continue;
        }
        map[i] = (int)out.size();
        out.push_back(p.code[i]);
    }
    for (auto& in : out)
        if (in.jump && in.target >= 0 && in.target < (int)map.size() && map[in.target] >= 0)
            in.target = map[in.target];
    for (const auto& pf : probeFix)
        out[(size_t)pf.first].target = pf.second;
    p.code = std::move(out);
}

void passDecoyProto(VProto& p, Rng& rng, double chance, std::uint64_t lseed) {
    std::vector<char> hot = hotRanges(p);
    std::vector<VInstr> out;
    std::vector<int> map(p.code.size(), -1);
    int dbase = (int)rng.range(3);
    int s1 = p.nregs + 1 + dbase;
    int s2 = s1 + 1;
    p.nregs += 2 + dbase;
    for (size_t i = 0; i < p.code.size(); ++i) {
        map[i] = (int)out.size();
        out.push_back(p.code[i]);
        if (rng.chance(chance) && !hot[i]) {
            int opDraw = (int)rng.range(100);
            bool companion = rng.chance(0.5);
            Rng lrng(lseed + (std::uint64_t)i * 31ull);
            if (lrng.chance(0.4)) {
                VInstr d;
                d.op = (int)(VOP_DECOY0 + 16 + lrng.range(44));
                d.a = 1 + (int)lrng.range((std::uint64_t)p.nregs);
                d.b = 1 + (int)lrng.range((std::uint64_t)p.nregs);
                d.c = 1 + (int)lrng.range((std::uint64_t)p.nregs);
                out.push_back(d);
            } else {
                VInstr d;
                d.op = (int)(VOP_DECOY0 + opDraw % 16);
                d.a = s1;
                d.b = s2;
                d.c = s1;
                out.push_back(d);
                if (companion) {
                    VInstr d2;
                    d2.op = VOP_MOVE;
                    d2.a = s2;
                    d2.b = s1;
                    out.push_back(d2);
                }
            }
        }
    }
    for (auto& in : out)
        if (in.jump && in.target >= 0 && in.target < (int)map.size() && map[in.target] >= 0)
            in.target = map[in.target];
    p.code = std::move(out);
}

void passGhostProto(VProto& p, Rng& rng, double chance) {
    if (p.code.empty() || chance <= 0) return;
    int gbase = p.nregs + 1;
    int gn = 2 + (int)rng.range(4);
    p.nregs += gn;
    std::vector<VInstr> init;
    for (int gi = 0; gi < gn; ++gi) {
        VInstr li;
        li.op = VOP_LOADINT;
        li.a = gbase + gi;
        li.s = (std::int64_t)rng.irange(-999999, 999999);
        init.push_back(li);
    }
    std::vector<VInstr> out = std::move(init);
    std::vector<int> map(p.code.size(), -1);
    for (size_t i = 0; i < p.code.size(); ++i) {
        map[i] = (int)out.size();
        out.push_back(p.code[i]);
        if (rng.chance(chance)) {
            int g1 = gbase + (int)rng.range(gn);
            int g2 = gbase + (int)rng.range(gn);
            VInstr d;
            int form = (int)rng.range(5);
            if (form == 0) {
                d.op = VOP_MOVE;
                d.a = g1;
                d.b = g2;
            } else if (form == 1) {
                d.op = VOP_ADD;
                d.a = g1;
                d.b = g1;
                d.c = g2;
            } else if (form == 2) {
                d.op = VOP_SUB;
                d.a = g1;
                d.b = g1;
                d.c = g2;
            } else if (form == 3) {
                d.op = VOP_UNM;
                d.a = g1;
                d.b = g2;
            } else {
                d.op = VOP_LOADINT;
                d.a = g1;
                d.s = (std::int64_t)rng.irange(-999999, 999999);
            }
            out.push_back(d);
            if (rng.chance(0.3)) {
                VInstr d2;
                d2.op = VOP_MOVE;
                d2.a = g2;
                d2.b = g1;
                out.push_back(d2);
            }
        }
    }
    for (auto& in : out)
        if (in.jump && in.target >= 0 && in.target < (int)map.size() &&
            map[in.target] >= 0)
            in.target = map[in.target];
    p.code = std::move(out);
}

void passRegRandProto(VProto& p, Rng& rng, int regBaseMax) {
    int base = regBaseMax > 0 ? 1 + (int)rng.range((std::uint64_t)regBaseMax) : 0;
    int pad = (int)rng.range(5);
    for (auto& in : p.code) {
        in.a += base;
        if (in.op == VOP_SCALL || in.op == VOP_MCALL || in.op == VOP_MTAIL ||
            in.op == VOP_SCT) {
            in.b += base;
            continue;
        }

        if (in.op == VOP_TGET2 || in.op == VOP_KARITH ||
            in.op == VOP_TGETC || in.op == VOP_TADDK) {
            in.c += base;
            continue;
        }
        if (onlyAReg(in.op)) continue;
        if (isCountB(in.op)) continue;
        in.b += base;
        if (in.op == VOP_TFOR) continue;
        in.c += base;
        if ((in.op == VOP_ADD || in.op == VOP_MUL) && rng.chance(0.5)) {
            std::swap(in.b, in.c);
        } else if ((in.op == VOP_IFEQ || in.op == VOP_IFNE) && rng.chance(0.5)) {
            std::swap(in.a, in.b);
        }
    }
    p.nregs += base + pad;
    p.regBase = base;
}

void passThreadProto(VProto& p) {
    for (size_t i = 0; i < p.code.size(); ++i) {
        VInstr& in = p.code[i];
        if (!in.jump || in.target < 0 || in.op == VOP_FORPREP ||
            in.op == VOP_FORLOOP || in.op == VOP_TFOR ||
            in.op == VOP_FORPREP1 || in.op == VOP_FORLOOP1) continue;
        int t = in.target;
        int guard = 0;
        while (t >= 0 && t < (int)p.code.size() && guard < 64) {
            const VInstr& tj = p.code[(size_t)t];
            if (tj.op != VOP_JMP || !tj.jump || tj.target < 0 || tj.target == t) break;
            t = tj.target;
            ++guard;
        }
        if (t != in.target) in.target = t;
    }
}

void passShuffleProto(VProto& p, Rng& rng) {
    std::vector<BlockInfo> blocks = blockify(p);
    if (blocks.size() < 2) return;
    std::vector<int> tmap;
    normalizeFallthroughs(p, blocks, tmap);
    size_t nb = blocks.size();
    std::vector<size_t> order;
    for (size_t i = 0; i < nb; ++i) order.push_back(i);
    for (size_t i = nb - 1; i > 0; --i) {
        size_t j = (size_t)rng.range(i + 1);
        std::swap(order[i], order[j]);
    }
    size_t entryPos = 0;
    for (size_t i = 0; i < nb; ++i) {
        if (order[i] == 0) {
            entryPos = i;
            break;
        }
    }
    std::swap(order[0], order[entryPos]);
    std::vector<VInstr> out;
    std::vector<int> finalMap((size_t)p.code.size(), -1);
    for (size_t oi : order) {
        BlockInfo& b = blocks[oi];
        b.newStart = (int)out.size();
        for (int i = b.start; i <= b.end; ++i) {
            finalMap[i] = (int)out.size();
            out.push_back(p.code[i]);
        }
    }
    for (auto& in : out) {
        if (in.jump && in.target >= 0 && in.target < (int)finalMap.size() &&
            finalMap[in.target] >= 0) {
            in.target = finalMap[in.target];
        }
    }
    p.code = std::move(out);
}

bool passFlattenProto(VProto& p, Rng& rng) {
    std::vector<BlockInfo> blocks = blockify(p);
    if (blocks.size() < 3) return false;
    size_t nb = blocks.size();
    std::vector<int> tmap;
    normalizeFallthroughs(p, blocks, tmap);
    auto blkOf = [&](int normPos) -> int {
        for (size_t bi = 0; bi < nb; ++bi)
            if (blocks[bi].start == normPos) return (int)bi;
        return -1;
    };
    std::vector<char> hot = hotRanges(p);
    std::vector<char> nat(nb, 0);
    size_t nDisp = 0;
    for (size_t bi = 0; bi < nb; ++bi) {
        for (int i = blocks[bi].start; i <= blocks[bi].end; ++i)
            if (hot[(size_t)i]) nat[bi] = 1;
        if (!nat[bi]) ++nDisp;
    }
    if (nDisp < 2) return false;
    std::vector<int> symKind((size_t)p.code.size(), 0);
    std::vector<int> symT((size_t)p.code.size(), -1);
    std::vector<int> symF((size_t)p.code.size(), -1);
    for (size_t bi = 0; bi < nb; ++bi) {
        if (nat[bi]) {
            for (int i = blocks[bi].start; i <= blocks[bi].end; ++i)
                if (p.code[(size_t)i].jump) symKind[(size_t)i] = 3;
            continue;
        }
        int lastPos = blocks[bi].end;
        int firstPos = blocks[bi].start;
        VInstr& in = p.code[(size_t)lastPos];
        if (lastPos - 1 >= firstPos) {
            VInstr& prev = p.code[(size_t)(lastPos - 1)];
            if (in.op == VOP_JMP && prev.jump &&
                prev.op != VOP_JMP && prev.op != VOP_FORPREP &&
                prev.op != VOP_FORLOOP && prev.op != VOP_TFOR &&
                prev.op != VOP_FORPREP1 && prev.op != VOP_FORLOOP1) {
                int tp = blkOf(prev.target);
                if (tp >= 0) {
                    int fb = blocks[bi].fallBlk;

                    int jp = blkOf(in.target);
                    symKind[(size_t)(lastPos - 1)] = 2;
                    symT[(size_t)(lastPos - 1)] = tp;
                    symF[(size_t)(lastPos - 1)] = fb >= 0 ? fb : jp;
                    symKind[lastPos] = 1;
                    symT[lastPos] = fb >= 0 ? fb : jp;
                    continue;
                }
            }
        }
        if (!in.jump) continue;
        if (in.op == VOP_FORPREP || in.op == VOP_FORLOOP || in.op == VOP_TFOR ||
            in.op == VOP_FORPREP1 || in.op == VOP_FORLOOP1) continue;
        int tb = blkOf(in.target);
        if (tb < 0) {
            symKind[lastPos] = 3;
            continue;
        }
        if (in.op == VOP_JMP) {
            symKind[lastPos] = 1;
            symT[lastPos] = tb;
        } else {
            symKind[lastPos] = 2;
            symT[lastPos] = tb;
            symF[lastPos] = blocks[bi].fallBlk;
        }
    }
    int nEdges = 0;
    std::vector<char> isTgt(nb, 0);
    for (size_t i = 0; i < p.code.size(); ++i) {
        if (symKind[i] == 1 && symT[i] >= 0) {
            isTgt[(size_t)symT[i]] = 1;
            ++nEdges;
        } else if (symKind[i] == 2) {
            if (symT[i] >= 0) {
                isTgt[(size_t)symT[i]] = 1;
                ++nEdges;
            }
            if (symF[i] >= 0) {
                isTgt[(size_t)symF[i]] = 1;
                ++nEdges;
            }
        }
    }
    if (nEdges == 0) return false;
    std::vector<int> cand;
    for (size_t bi = 0; bi < nb; ++bi)
        if (isTgt[bi]) cand.push_back((int)bi);
    for (size_t i = cand.size() - 1; i > 0; --i) {
        size_t j = (size_t)rng.range(i + 1);
        std::swap(cand[i], cand[j]);
    }
    size_t ndec = 2 + (size_t)rng.range(8);
    size_t nhop = 0;
    if (cand.size() >= 3 && nEdges >= 4) nhop = 2 + (size_t)rng.range(7);
    if (nhop > cand.size()) nhop = cand.size();
    std::vector<int> hopOf(nb, -1);
    std::vector<int> hopTarget((size_t)nhop, -1);
    {
        size_t hu = 0;
        for (size_t j = 0; j < cand.size() && hu < nhop; ++j) {
            int tb = cand[j];
            if (blocks[(size_t)tb].start < (int)hot.size() &&
                hot[(size_t)blocks[(size_t)tb].start])
                continue;
            hopOf[(size_t)tb] = (int)hu;
            hopTarget[hu] = tb;
            ++hu;
        }
        for (size_t j = 0; j < cand.size() && hu < nhop; ++j) {
            int tb = cand[j];
            if (hopOf[(size_t)tb] >= 0) continue;
            hopOf[(size_t)tb] = (int)hu;
            hopTarget[hu] = tb;
            ++hu;
        }
    }
    size_t total = nb + nhop + ndec;
    std::uint64_t MA = 23 + 2 * (std::uint64_t)rng.range(478);
    std::uint64_t MB = 1 + (std::uint64_t)rng.range(4093);
    if ((std::uint64_t)total * MA + MB > 8388600ULL) {
        MA = (8388600ULL - MB) / (std::uint64_t)total;
        if (MA % 2 == 0) MA -= 1;
        if (MA < 3 || (std::uint64_t)total * MA + MB > 8388600ULL) MA = 0;
    }
    std::unordered_set<int> usedTok;
    std::unordered_map<std::uint64_t, int> tokMemo;
    auto tok = [&](std::uint64_t id) -> int {
        auto it = tokMemo.find(id);
        if (it != tokMemo.end()) return it->second;
        std::uint64_t base = id * (std::uint64_t)MA + (std::uint64_t)MB;
        std::uint32_t mk = mixIdx(1400003ull + base * 3ull, id * 2ull + 1ull);
        mk = lehmer(mk);
        mk = lehmer(mk);
        mk = lehmer(mk);
        int val = 100000 + (int)(mk % 8000000ull);
        while (usedTok.count(val)) {
            mk = lehmer(mk);
            val = 100000 + (int)(mk % 8000000ull);
        }
        usedTok.insert(val);
        tokMemo.emplace(id, val);
        return val;
    };
    std::vector<int> ids(total);
    for (size_t i = 0; i < total; ++i) ids[i] = (int)i + 1;
    for (size_t i = total - 1; i > 0; --i) {
        size_t j = (size_t)rng.range(i + 1);
        std::swap(ids[i], ids[j]);
    }
    std::vector<size_t> order;
    for (size_t i = 0; i < nb; ++i) order.push_back(i);
    for (size_t i = nb - 1; i > 0; --i) {
        size_t j = (size_t)rng.range(i + 1);
        std::swap(order[i], order[j]);
    }
    size_t entryPos = 0;
    for (size_t i = 0; i < nb; ++i) {
        if (order[i] == 0) {
            entryPos = i;
            break;
        }
    }
    std::swap(order[0], order[entryPos]);
    int Rs = p.nregs + 1;
    p.nregs += 2;
    std::vector<int> state(nb, 0);
    std::vector<int> hopState(nhop, 0);
    std::vector<int> decState(ndec, 0);
    for (size_t bi = 0; bi < nb; ++bi) state[bi] = ids[bi];
    for (size_t j = 0; j < nhop; ++j) hopState[j] = ids[nb + j];
    for (size_t di = 0; di < ndec; ++di) decState[di] = ids[nb + nhop + di];
    std::vector<VInstr> out;
    std::vector<int> finalMap((size_t)p.code.size(), -1);
    std::vector<int> emittedOld;
    std::vector<int> c1Positions;
    auto emitInstr = [&](int normPos, const VInstr& in) {
        finalMap[normPos] = (int)out.size();
        emittedOld.push_back(normPos);
        out.push_back(in);
    };
    auto emitLD = [&](int tv) -> int {
        int pos = (int)out.size();
        VInstr sj;
        sj.op = VOP_STATEJMP;
        sj.a = Rs;
        sj.s = tv;
        out.push_back(sj);
        emittedOld.push_back(-1);
        return pos;
    };
    auto edgeTok = [&](int t) -> int {
        if (t < 0 || t >= (int)nb) return tok((std::uint64_t)state[0]);
        int h = hopOf[(size_t)t];
        return tok(h >= 0 ? (std::uint64_t)hopState[(size_t)h]
                          : (std::uint64_t)state[(size_t)t]);
    };
    std::vector<char> emittedBlk(nb, 0);
    std::vector<size_t> emitSeq;
    emitSeq.reserve(nb);
    for (size_t k = 0; k < nb; ++k) {
        size_t bi = order[k];
        if (emittedBlk[bi]) continue;
        size_t cur = bi;
        while (true) {
            emittedBlk[cur] = 1;
            emitSeq.push_back(cur);
            size_t nx = cur + 1;
            if (nx >= nb || emittedBlk[nx]) break;
            if (blocks[cur].fallBlk != (int)nx) break;
            cur = nx;
        }
    }
    for (size_t k = 0; k < emitSeq.size(); ++k) {
        size_t bi = emitSeq[k];
        BlockInfo& b = blocks[bi];
        bool chainNext = (k + 1 < emitSeq.size()) &&
            (emitSeq[k + 1] == bi + 1) && blocks[bi].fallBlk == (int)(bi + 1);
        b.newStart = (int)out.size();
        for (int i = b.start; i <= b.end; ++i) {
            if (chainNext && i == b.end && p.code[(size_t)i].op == VOP_JMP &&
                p.code[(size_t)i].target == blocks[(size_t)(bi + 1)].start) {
                finalMap[i] = -1;
                continue;
            }
            int sk = symKind[i];
            if (sk == 0 || sk == 3) {
                emitInstr(i, p.code[i]);
            } else if (sk == 1) {
                finalMap[i] = emitLD(edgeTok(symT[i]));
            } else {
                int cur = (int)out.size();
                VInstr c1 = p.code[i];
                c1.jump = true;
                c1.target = cur + 2;
                c1Positions.push_back(cur);
                emitInstr(i, c1);
                int fb = symF[i];
                emitLD(edgeTok(fb >= 0 ? fb : symT[i]));
                emitLD(edgeTok(symT[i]));
            }
        }
        p.flat.push_back({tok((std::uint64_t)state[bi]), blocks[bi].newStart});
    }
    VInstr pro1;
    pro1.op = VOP_STATEJMP;
    pro1.a = Rs;
    pro1.s = tok((std::uint64_t)state[0]);
    out.insert(out.begin(), pro1);
    emittedOld.insert(emittedOld.begin(), -1);
    for (int cp : c1Positions) out[(size_t)(cp + 1)].target += 1;
    for (auto& fm : finalMap)
        if (fm >= 0) fm += 1;
    for (size_t bi = 0; bi < nb; ++bi) blocks[bi].newStart += 1;
    for (auto& f : p.flat) f.second += 1;
    for (size_t k = 0; k < out.size(); ++k) {
        VInstr& in = out[k];
        if (!in.jump || in.target < 0) continue;
        int oldPos = k < emittedOld.size() ? emittedOld[k] : -1;
        bool keepSym = oldPos >= 0 && symKind[oldPos] == 2;
        if (keepSym) continue;
        if (in.op == VOP_FORPREP || in.op == VOP_FORLOOP || in.op == VOP_TFOR ||
            in.op == VOP_FORPREP1 || in.op == VOP_FORLOOP1 ||
            (oldPos >= 0 && symKind[oldPos] == 3)) {
            if (in.target < (int)finalMap.size() && finalMap[in.target] >= 0) {
                in.target = finalMap[in.target];
            }
        }
    }
    for (size_t j = 0; j < nhop; ++j) {
        int hStart = (int)out.size();
        VInstr sj2;
        sj2.op = VOP_STATEJMP;
        sj2.a = Rs;
        sj2.s = tok((std::uint64_t)state[(size_t)hopTarget[(size_t)j]]);
        out.push_back(sj2);
        p.flat.push_back({tok((std::uint64_t)hopState[j]), hStart});
    }
    for (size_t di = 0; di < ndec; ++di) {
        int dStart = (int)out.size();
        VInstr l1;
        l1.op = VOP_LOADINT;
        l1.a = Rs;
        l1.s = (int)rng.range(1000);
        out.push_back(l1);
        VInstr dd;
        dd.op = (int)(VOP_DECOY0 + rng.range(60));
        dd.a = Rs;
        out.push_back(dd);
        VInstr rt;
        rt.op = VOP_RET;
        rt.a = 0;
        rt.b = 1;
        out.push_back(rt);
        p.flat.push_back({tok((std::uint64_t)decState[di]), dStart});
    }
    p.code = std::move(out);
    p.flattened = true;
    return true;
}

}


namespace {

bool pairAOp(int op) {
    switch (op) {
        case VOP_MOVE: case VOP_ADD: case VOP_SUB: case VOP_MUL: case VOP_DIV:
        case VOP_MOD: case VOP_GETT: case VOP_SETT: case VOP_NOT: case VOP_UNM:
        case VOP_LEN:
            return true;
    }
    return false;
}

bool pairBKop(int op) {
    switch (op) {
        case VOP_ADDK: case VOP_SUBK: case VOP_MULK: case VOP_GETT_K:
        case VOP_LOADK:
            return true;
    }
    return false;
}

int hexaSlotType(int op) {
    if (op == VOP_LOADK) return 1;
    switch (op) {
        case VOP_ADDK: case VOP_SUBK: case VOP_MULK: case VOP_DIVK:
        case VOP_MODK: case VOP_POWK: case VOP_GETT_K: case VOP_RSUBK:
        case VOP_RDIVK: case VOP_RPOWK:
        case VOP_ADDI: case VOP_SUBI: case VOP_MULI: case VOP_DIVI:
            return 2;
    }
    if (pairAOp(op)) return 0;
    return -1;
}

inline int immKIdx(std::vector<VConst>& ks, double v) {
    for (size_t z = 0; z < ks.size(); ++z)
        if (ks[z].t == VConst::NUM && ks[z].n == v) return (int)z + 1;
    VConst c2;
    c2.t = VConst::NUM;
    c2.n = v;
    ks.push_back(c2);
    return (int)ks.size();
}

long long packHexaKey(const VInstr* const* ms, int desc) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 6; ++mp)
        key = key * 128ull + (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return (long long)((key << 12) | (std::uint64_t)(std::uint32_t)desc);
}

long long packQuadKey(const VInstr* const* ms, int desc) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 4; ++mp)
        key = key * 128ull + (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return (long long)((key << 8) | (std::uint64_t)(std::uint32_t)desc);
}

long long packPentaKey(const VInstr* const* ms, int desc) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 5; ++mp)
        key = key * 128ull + (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return (long long)((key << 10) | (std::uint64_t)(std::uint32_t)desc);
}

long long packSeptaKey(const VInstr* const* ms, int desc) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 7; ++mp)
        key = key * 128ull + (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return (long long)((key << 14) | (std::uint64_t)(std::uint32_t)desc);
}

std::uint64_t packOctaKey(const VInstr* const* ms) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 8; ++mp)
        key = (key << 7) | (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return key;
}

std::uint64_t packNonaKey(const VInstr* const* ms) {
    std::uint64_t key = (std::uint64_t)(std::uint32_t)ms[0]->op;
    for (int mp = 1; mp < 9; ++mp)
        key = (key << 7) | (std::uint64_t)(std::uint32_t)ms[mp]->op;
    return key;
}

inline int descCountRK(int desc, int n) {
    int c = 0;
    for (int mp = 0; mp < n; ++mp)
        if (((desc >> (2 * mp)) & 3) == 2) ++c;
    return c;
}

inline bool quadDescOK(int desc) {
    const int nk = descCountRK(desc, 4);
    return nk == 0 || nk == 3;
}

inline bool pentaDescOK(int desc) {
    const int nk = descCountRK(desc, 5);
    return nk == 0 || nk >= 3;
}

inline bool septaDescOK(int desc) {
    return descCountRK(desc, 7) <= 2;
}

inline bool octaDescOK(int desc) {
    return descCountRK(desc, 8) <= 3;
}

inline bool nonaDescOK(int desc) {
    return descCountRK(desc, 9) <= 3;
}

void collectPairLeaders(const VProto& p, std::vector<char>& leader) {
    const int n = (int)p.code.size();
    leader.assign((size_t)n, 0);
    for (const VInstr& in : p.code)
        if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < n)
            leader[(size_t)in.target] = 1;
    for (const auto& fe : p.flat)
        if (fe.second >= 0 && fe.second < n) leader[(size_t)fe.second] = 1;
}

}

static void collectBigrams(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& bigram) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 2) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 1 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            const VInstr& in = p.code[(size_t)pc];
            const VInstr& nx = p.code[(size_t)pc + 1];
            if (leader[(size_t)(pc + 1)]) continue;
            if (!pairAOp(in.op)) continue;
            int shape = -1;
            if (pairAOp(nx.op)) shape = 0;
            else if (pairBKop(nx.op)) shape = 1;
            if (shape < 0) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            std::uint64_t key = ((std::uint64_t)(std::uint32_t)in.op << 32) |
                                (std::uint64_t)(std::uint32_t)nx.op;
            bigram[key] += w;
        }
    }
}

static void collectTrigrams(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& trigram) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 3) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 2 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            const VInstr& in = p.code[(size_t)pc];
            const VInstr& nx = p.code[(size_t)pc + 1];
            const VInstr& nx2 = p.code[(size_t)pc + 2];
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)]) continue;
            const bool fk = pairBKop(in.op);
            if (!fk && !pairAOp(in.op)) continue;
            if (!pairAOp(nx.op)) continue;
            const bool tk = pairBKop(nx2.op);
            if (!tk && !pairAOp(nx2.op)) continue;
            if (fk && in.op != VOP_LOADK) continue;
            if (tk && nx2.op != VOP_LOADK) continue;
            int shape = fk ? (tk ? 3 : 2) : (tk ? 1 : 0);
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            std::uint64_t key = ((std::uint64_t)(std::uint32_t)in.op << 40) |
                                ((std::uint64_t)(std::uint32_t)nx.op << 32) |
                                ((std::uint64_t)(std::uint32_t)shape << 24) |
                                (std::uint64_t)(std::uint32_t)nx2.op;
            trigram[key] += w;
        }
    }
}

static void collectQuads(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& quad) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 4) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 3 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            const VInstr& in = p.code[(size_t)pc];
            const VInstr& n1 = p.code[(size_t)pc + 1];
            const VInstr& n2 = p.code[(size_t)pc + 2];
            const VInstr& n3 = p.code[(size_t)pc + 3];
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] || leader[(size_t)(pc + 3)])
                continue;
            const VInstr* ms[4] = {&in, &n1, &n2, &n3};
            int desc = 0;
            int nRK = 0;
            bool ok = true;
            for (int mp = 0; mp < 4; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                if (t == 2) ++nRK;
                desc |= (t << (2 * mp));
            }
            if (!ok || !quadDescOK(desc)) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            quad[packQuadKey(ms, desc)] += w;
        }
    }
}

struct FusePoolEntry {
    std::uint64_t key;
    long long weight;
};

static void collectPentas(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& penta) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 5) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 4 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] ||
                leader[(size_t)(pc + 3)] || leader[(size_t)(pc + 4)])
                continue;
            const VInstr* ms[5] = {&p.code[(size_t)pc], &p.code[(size_t)pc + 1],
                                   &p.code[(size_t)pc + 2], &p.code[(size_t)pc + 3],
                                   &p.code[(size_t)pc + 4]};
            int desc = 0;
            bool ok = true;
            for (int mp = 0; mp < 5; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                desc |= (t << (2 * mp));
            }
            if (!ok || !pentaDescOK(desc)) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            penta[packPentaKey(ms, desc)] += w;
        }
    }
}

static void collectHexas(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& hexa) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 6) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 5 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] ||
                leader[(size_t)(pc + 3)] || leader[(size_t)(pc + 4)] ||
                leader[(size_t)(pc + 5)])
                continue;
            const VInstr* ms[6] = {&p.code[(size_t)pc], &p.code[(size_t)pc + 1],
                                   &p.code[(size_t)pc + 2], &p.code[(size_t)pc + 3],
                                   &p.code[(size_t)pc + 4], &p.code[(size_t)pc + 5]};
            int desc = 0;
            int nK = 0;
            bool ok = true;
            for (int mp = 0; mp < 6; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                if (t == 2) ++nK;
                desc |= (t << (2 * mp));
            }
            if (!ok || nK >= 6) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            hexa[packHexaKey(ms, desc)] += w;
        }
    }
}

static void collectSeptas(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& septa) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 7) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 6 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] ||
                leader[(size_t)(pc + 3)] || leader[(size_t)(pc + 4)] ||
                leader[(size_t)(pc + 5)] || leader[(size_t)(pc + 6)])
                continue;
            const VInstr* ms[7] = {&p.code[(size_t)pc], &p.code[(size_t)pc + 1],
                                   &p.code[(size_t)pc + 2], &p.code[(size_t)pc + 3],
                                   &p.code[(size_t)pc + 4], &p.code[(size_t)pc + 5],
                                   &p.code[(size_t)pc + 6]};
            int desc = 0;
            bool ok = true;
            for (int mp = 0; mp < 7; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                desc |= (t << (2 * mp));
            }
            if (!ok || !septaDescOK(desc)) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            septa[packSeptaKey(ms, desc)] += w;
        }
    }
}

static void collectOctas(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& octa) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 8) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 7 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] ||
                leader[(size_t)(pc + 3)] || leader[(size_t)(pc + 4)] ||
                leader[(size_t)(pc + 5)] || leader[(size_t)(pc + 6)] ||
                leader[(size_t)(pc + 7)])
                continue;
            const VInstr* ms[8] = {&p.code[(size_t)pc], &p.code[(size_t)pc + 1],
                                   &p.code[(size_t)pc + 2], &p.code[(size_t)pc + 3],
                                   &p.code[(size_t)pc + 4], &p.code[(size_t)pc + 5],
                                   &p.code[(size_t)pc + 6], &p.code[(size_t)pc + 7]};
            int desc = 0;
            bool ok = true;
            for (int mp = 0; mp < 8; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                desc |= (t << (2 * mp));
            }
            if (!ok || !octaDescOK(desc)) continue;
            const long long w = (long long)pw * (long long)(1 + 7 * dep);
            octa[packOctaKey(ms)] += w;
        }
    }
}

static void collectNonas(const VmIR& ir, std::unordered_map<std::uint64_t, long long>& nona) {
    std::vector<int> callW(ir.protos.size(), 0);
    for (const VProto& p : ir.protos)
        for (int c : p.children)
            if (c >= 1 && c <= (int)callW.size()) callW[(size_t)(c - 1)] += 1;
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        const int n = (int)p.code.size();
        if (n < 9) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<int> diff((size_t)n + 1, 0);
        for (int pc = 0; pc < n; ++pc) {
            const VInstr& in = p.code[(size_t)pc];
            if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < pc) {
                diff[(size_t)in.target] += 1;
                diff[(size_t)pc + 1] -= 1;
            }
        }
        const int pw = 1 + (callW[pi] > 5 ? 5 : callW[pi]);
        int run = 0;
        for (int pc = 0; pc + 8 < n; ++pc) {
            run += diff[(size_t)pc];
            const int dep = run > 4 ? 4 : run;
            if (leader[(size_t)(pc + 1)] || leader[(size_t)(pc + 2)] ||
                leader[(size_t)(pc + 3)] || leader[(size_t)(pc + 4)] ||
                leader[(size_t)(pc + 5)] || leader[(size_t)(pc + 6)] ||
                leader[(size_t)(pc + 7)] || leader[(size_t)(pc + 8)])
                continue;
            const VInstr* ms[9] = {&p.code[(size_t)pc], &p.code[(size_t)pc + 1],
                                   &p.code[(size_t)pc + 2], &p.code[(size_t)pc + 3],
                                   &p.code[(size_t)pc + 4], &p.code[(size_t)pc + 5],
                                   &p.code[(size_t)pc + 6], &p.code[(size_t)pc + 7],
                                   &p.code[(size_t)pc + 8]};
            int desc = 0;
            bool ok = true;
            for (int mp = 0; mp < 9; ++mp) {
                const int t = hexaSlotType(ms[mp]->op);
                if (t < 0) {
                    ok = false;
                    break;
                }
                desc |= (t << (2 * mp));
            }
            if (!ok || !nonaDescOK(desc)) continue;
            const long long w = (long long)pw * (long long)(1 + 8 * dep);
            nona[packNonaKey(ms)] += w;
        }
    }
}
static void simFuseUsage(const VmIR& ir,
                         const std::vector<FusePoolEntry>& pairPool,
                         const std::vector<FusePoolEntry>& tripPool,
                         const std::vector<FusePoolEntry>& quadPool,
                         const std::vector<FusePoolEntry>& pentaPool,
                         const std::vector<FusePoolEntry>& hexaPool,
                         const std::vector<FusePoolEntry>& septaPool,
                         const std::vector<FusePoolEntry>& octaPool,
                         const std::vector<FusePoolEntry>& nonaPool,
                         std::unordered_map<std::uint64_t, long long>& usage) {
    for (const VProto& p : ir.protos) {
        const int n = (int)p.code.size();
        if (n < 2) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        int i = 0;
        while (i < n) {
            bool hit = false;
            if (!nonaPool.empty() && i + 8 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)] &&
                !leader[(size_t)(i + 4)] && !leader[(size_t)(i + 5)] &&
                !leader[(size_t)(i + 6)] && !leader[(size_t)(i + 7)] &&
                !leader[(size_t)(i + 8)]) {
                const VInstr* ns[9] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3],
                                       &p.code[(size_t)i + 4], &p.code[(size_t)i + 5],
                                       &p.code[(size_t)i + 6], &p.code[(size_t)i + 7],
                                       &p.code[(size_t)i + 8]};
                int km = 0;
                bool ok = true;
                for (int mp = 0; mp < 9; ++mp) {
                    const int t = hexaSlotType(ns[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    km |= (t << (2 * mp));
                }
                if (ok && nonaDescOK(km)) {
                    const std::uint64_t key = packNonaKey(ns);
                    for (const FusePoolEntry& e : nonaPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 9;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !octaPool.empty() && i + 7 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)] &&
                !leader[(size_t)(i + 4)] && !leader[(size_t)(i + 5)] &&
                !leader[(size_t)(i + 6)] && !leader[(size_t)(i + 7)]) {
                const VInstr* ms[8] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3],
                                       &p.code[(size_t)i + 4], &p.code[(size_t)i + 5],
                                       &p.code[(size_t)i + 6], &p.code[(size_t)i + 7]};
                int km = 0;
                bool ok = true;
                for (int mp = 0; mp < 8; ++mp) {
                    const int t = hexaSlotType(ms[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    km |= (t << (2 * mp));
                }
                if (ok && octaDescOK(km)) {
                    const std::uint64_t key = packOctaKey(ms);
                    for (const FusePoolEntry& e : octaPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 8;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !septaPool.empty() && i + 6 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)] &&
                !leader[(size_t)(i + 4)] && !leader[(size_t)(i + 5)] &&
                !leader[(size_t)(i + 6)]) {
                const VInstr* ms[7] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3],
                                       &p.code[(size_t)i + 4], &p.code[(size_t)i + 5],
                                       &p.code[(size_t)i + 6]};
                int km = 0;
                bool ok = true;
                for (int mp = 0; mp < 7; ++mp) {
                    const int t = hexaSlotType(ms[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    km |= (t << (2 * mp));
                }
                if (ok && septaDescOK(km)) {
                    const std::uint64_t key = (std::uint64_t)packSeptaKey(ms, km);
                    for (const FusePoolEntry& e : septaPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 7;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !hexaPool.empty() && i + 5 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)] &&
                !leader[(size_t)(i + 4)] && !leader[(size_t)(i + 5)]) {
                const VInstr* ms[6] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3],
                                       &p.code[(size_t)i + 4], &p.code[(size_t)i + 5]};
                int km = 0;
                int nK = 0;
                bool ok = true;
                for (int mp = 0; mp < 6; ++mp) {
                    const int t = hexaSlotType(ms[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    if (t == 2) ++nK;
                    km |= (t << (2 * mp));
                }
                if (ok && nK < 6) {
                    const std::uint64_t key = (std::uint64_t)packHexaKey(ms, km);
                    for (const FusePoolEntry& e : hexaPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 6;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !pentaPool.empty() && i + 4 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)] &&
                !leader[(size_t)(i + 4)]) {
                const VInstr* ms[5] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3],
                                       &p.code[(size_t)i + 4]};
                int km = 0;
                bool ok = true;
                for (int mp = 0; mp < 5; ++mp) {
                    const int t = hexaSlotType(ms[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    km |= (t << (2 * mp));
                }
                if (ok && pentaDescOK(km)) {
                    const std::uint64_t key = (std::uint64_t)packPentaKey(ms, km);
                    for (const FusePoolEntry& e : pentaPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 5;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !quadPool.empty() && i + 3 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)] && !leader[(size_t)(i + 3)]) {
                const VInstr* ms[4] = {&p.code[(size_t)i], &p.code[(size_t)i + 1],
                                       &p.code[(size_t)i + 2], &p.code[(size_t)i + 3]};
                int km = 0;
                bool ok = true;
                for (int mp = 0; mp < 4; ++mp) {
                    const int t = hexaSlotType(ms[mp]->op);
                    if (t < 0) {
                        ok = false;
                        break;
                    }
                    km |= (t << (2 * mp));
                }
                if (ok && quadDescOK(km)) {
                    const std::uint64_t key = (std::uint64_t)packQuadKey(ms, km);
                    for (const FusePoolEntry& e : quadPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 4;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit && !tripPool.empty() && i + 2 < n && !leader[(size_t)(i + 1)] &&
                !leader[(size_t)(i + 2)]) {
                const VInstr& in = p.code[(size_t)i];
                const VInstr& nx = p.code[(size_t)i + 1];
                const VInstr& nx2 = p.code[(size_t)i + 2];
                const bool fk = pairBKop(in.op);
                const bool fkOK = fk ? (in.op == VOP_LOADK) : pairAOp(in.op);
                if (fkOK && pairAOp(nx.op)) {
                    const bool tk = pairBKop(nx2.op);
                    const bool tkOK = tk ? (nx2.op == VOP_LOADK) : pairAOp(nx2.op);
                    if (tkOK) {
                        const int shape = fk ? (tk ? 3 : 2) : (tk ? 1 : 0);
                        const std::uint64_t key =
                            ((std::uint64_t)(std::uint32_t)in.op << 40) |
                            ((std::uint64_t)(std::uint32_t)nx.op << 32) |
                            ((std::uint64_t)(std::uint32_t)shape << 24) |
                            (std::uint64_t)(std::uint32_t)nx2.op;
                        for (const FusePoolEntry& e : tripPool) {
                            if (e.key != key) continue;
                            usage[key] += 1;
                            i += 3;
                            hit = true;
                            break;
                        }
                    }
                }
            }
            if (!hit && !pairPool.empty() && i + 1 < n && !leader[(size_t)(i + 1)]) {
                const VInstr& in = p.code[(size_t)i];
                const VInstr& nx = p.code[(size_t)i + 1];
                if (pairAOp(in.op)) {
                    const std::uint64_t key = ((std::uint64_t)(std::uint32_t)in.op << 32) |
                                              (std::uint64_t)(std::uint32_t)nx.op;
                    for (const FusePoolEntry& e : pairPool) {
                        if (e.key != key) continue;
                        usage[key] += 1;
                        i += 2;
                        hit = true;
                        break;
                    }
                }
            }
            if (!hit) i += 1;
        }
    }
}

void passSuperops(VmIR& ir, Rng& rng, double chance) {
    if (chance <= 0) return;
    static const bool noPair = std::getenv("EXF_NO_PAIR") != nullptr;
    static const bool noTrip = std::getenv("EXF_NO_TRIP") != nullptr;
    if (noPair) return;
    if (!rng.chance(chance)) return;
    const bool tripsOK = !noTrip;

    std::unordered_map<std::uint64_t, long long> bigram;
    collectBigrams(ir, bigram);
    auto poolSort = [](std::vector<std::pair<std::uint64_t, long long>>& v) {
        std::sort(v.begin(), v.end(),
                  [](const std::pair<std::uint64_t, long long>& a,
                     const std::pair<std::uint64_t, long long>& b) {
                      if (a.second != b.second) return a.second > b.second;
                      return a.first < b.first;
                  });
    };
    auto capPool = [](std::vector<std::pair<std::uint64_t, long long>>& cand, size_t cap,
                      long long minW) {
        std::vector<FusePoolEntry> pool;
        for (const auto& c : cand) {
            if (pool.size() >= cap) break;
            if (c.second < minW) break;
            pool.push_back({c.first, c.second});
        }
        return pool;
    };
    auto capPoolU = [](std::vector<std::pair<std::uint64_t, long long>>& cand, size_t cap,
                       long long minW) {
        std::vector<FusePoolEntry> pool;
        for (const auto& c : cand) {
            if (pool.size() >= cap) break;
            if (c.second < minW) break;
            pool.push_back({c.first, c.second});
        }
        return pool;
    };
    std::vector<std::pair<std::uint64_t, long long>> pcand(bigram.begin(), bigram.end());
    poolSort(pcand);
    std::vector<FusePoolEntry> pairPool = capPool(pcand, 12, 2);
    std::vector<FusePoolEntry> tripPool;
    std::vector<FusePoolEntry> quadPool;
    std::vector<FusePoolEntry> pentaPool;
    std::vector<FusePoolEntry> hexaPool;
    std::vector<FusePoolEntry> septaPool;
    std::vector<FusePoolEntry> octaPool;
    std::vector<FusePoolEntry> nonaPool;
    if (tripsOK) {
        std::unordered_map<std::uint64_t, long long> trigram;
        collectTrigrams(ir, trigram);
        std::vector<std::pair<std::uint64_t, long long>> tcand(trigram.begin(), trigram.end());
        poolSort(tcand);
        tripPool = capPool(tcand, 8, 2);
        std::unordered_map<std::uint64_t, long long> quadh;
        collectQuads(ir, quadh);
        std::vector<std::pair<std::uint64_t, long long>> qcand(quadh.begin(), quadh.end());
        poolSort(qcand);
        quadPool = capPool(qcand, 8, 3);
        std::unordered_map<std::uint64_t, long long> pentah;
        collectPentas(ir, pentah);
        std::vector<std::pair<std::uint64_t, long long>> pentacand(pentah.begin(), pentah.end());
        poolSort(pentacand);
        pentaPool = capPool(pentacand, 8, 4);
        static const bool noHexa = std::getenv("EXF_NO_HEXA") != nullptr;
        if (!noHexa) {
        std::unordered_map<std::uint64_t, long long> hexah;
        collectHexas(ir, hexah);
        std::vector<std::pair<std::uint64_t, long long>> hexacand(hexah.begin(), hexah.end());
        poolSort(hexacand);
        hexaPool = capPool(hexacand, 8, 4);
        }
        static const bool noSepta = std::getenv("EXF_NO_SEPTA") != nullptr;
        if (!noSepta) {
        std::unordered_map<std::uint64_t, long long> septah;
        collectSeptas(ir, septah);
        std::vector<std::pair<std::uint64_t, long long>> septacand(septah.begin(), septah.end());
        poolSort(septacand);
        septaPool = capPool(septacand, 8, 5);
        }
        static const bool noOcta = std::getenv("EXF_NO_OCTA") != nullptr;
        if (!noOcta) {
        std::unordered_map<std::uint64_t, long long> octah;
        collectOctas(ir, octah);
        std::vector<std::pair<std::uint64_t, long long>> octacand(octah.begin(), octah.end());
        poolSort(octacand);
        octaPool = capPoolU(octacand, 6, 6);
        }
        static const bool noNona = std::getenv("EXF_NO_NONA") != nullptr;
        if (!noNona) {
        std::unordered_map<std::uint64_t, long long> nonah;
        collectNonas(ir, nonah);
        std::vector<std::pair<std::uint64_t, long long>> nonacand(nonah.begin(), nonah.end());
        poolSort(nonacand);
        nonaPool = capPoolU(nonacand, 6, 5);
        }
    }

    std::unordered_map<std::uint64_t, long long> usage;
    if (!pairPool.empty() || !tripPool.empty() || !quadPool.empty() ||
        !pentaPool.empty() || !hexaPool.empty() || !septaPool.empty() || !octaPool.empty() ||
        !nonaPool.empty())
        simFuseUsage(ir, pairPool, tripPool, quadPool, pentaPool, hexaPool, septaPool,
                     octaPool, nonaPool, usage);
    auto pickTop = [](std::vector<FusePoolEntry>& pool,
                      const std::unordered_map<std::uint64_t, long long>& usage,
                      long long perOp, int limit) {
        std::vector<std::pair<long long, std::uint64_t>> scored;
        scored.reserve(pool.size());
        for (const FusePoolEntry& e : pool) {
            auto it = usage.find(e.key);
            const long long u = it == usage.end() ? 0 : it->second;
            const long long sc = u * perOp;
            if (sc > 0) scored.push_back({sc, e.key});
        }
        std::sort(scored.begin(), scored.end(),
                  [](const std::pair<long long, std::uint64_t>& a,
                     const std::pair<long long, std::uint64_t>& b) {
                      if (a.first != b.first) return a.first > b.first;
                      return a.second < b.second;
                  });
        pool.clear();
        for (int i = 0; i < (int)scored.size() && i < limit; ++i)
            pool.push_back({scored[(size_t)i].second, scored[(size_t)i].first});
    };
    if (std::getenv("EXF_RAWSEL")) {
        auto rawKeep = [](std::vector<FusePoolEntry>& pool, int limit, long long minW) {
            std::vector<FusePoolEntry> keep;
            for (const auto& e : pool) {
                if ((int)keep.size() >= limit) break;
                if (e.weight < minW) break;
                keep.push_back(e);
            }
            pool = keep;
        };
        rawKeep(pairPool, 12, 2);
        if (tripsOK) {
            rawKeep(tripPool, 8, 2);
            rawKeep(quadPool, 8, 3);
            rawKeep(pentaPool, 8, 4);
            rawKeep(hexaPool, 8, 4);
            rawKeep(septaPool, 8, 5);
            rawKeep(octaPool, 6, 6);
            rawKeep(nonaPool, 6, 5);
        }
    } else {
    pickTop(pairPool, usage, 1, 12);
    if (tripsOK) {
        pickTop(tripPool, usage, 2, 8);
        pickTop(quadPool, usage, 3, 8);
        pickTop(pentaPool, usage, 4, 8);
        pickTop(hexaPool, usage, 5, 8);
        pickTop(septaPool, usage, 6, 6);
        pickTop(octaPool, usage, 7, 6);
        pickTop(nonaPool, usage, 8, 6);
    }
    }
    if (std::getenv("EXF_FUSEDBG")) {
        auto nm = [](int op) -> std::string {
            if (op == VOP_LOADK) return "LOADK";
            static const char* rn[] = {"MOVE","GETT","SETT","NOT","UNM","LEN","ADD","SUB","MUL","DIV","MOD"};
            static const int rv[] = {VOP_MOVE,VOP_GETT,VOP_SETT,VOP_NOT,VOP_UNM,VOP_LEN,VOP_ADD,VOP_SUB,VOP_MUL,VOP_DIV,VOP_MOD};
            for (int i = 0; i < 11; ++i) if (op == rv[i]) return rn[i];
            static const char* kn[] = {"ADDK","SUBK","MULK","GETT_K"};
            static const int kv2[] = {VOP_ADDK,VOP_SUBK,VOP_MULK,VOP_GETT_K};
            for (int i = 0; i < 4; ++i) if (op == kv2[i]) return kn[i];
            return "op" + std::to_string(op);
        };
        std::fprintf(stderr, "FUSE pairs:");
        for (auto& e : pairPool) std::fprintf(stderr, " %s+%s(w%lld)", nm((int)(e.key >> 32)).c_str(), nm((int)(e.key & 0xFFFFFFFFull)).c_str(), e.weight);
        std::fprintf(stderr, "\nFUSE trips:");
        for (auto& e : tripPool) std::fprintf(stderr, " %s+%s+%s(sh%lld,w%lld)", nm((int)((e.key >> 40) & 0xFFFFFFFFull)).c_str(), nm((int)((e.key >> 32) & 0xFFull)).c_str(), nm((int)(e.key & 0xFFFFFFull)).c_str(), (e.key >> 24) & 0xFFull, e.weight);
        std::fprintf(stderr, "\nFUSE quads:");
        for (auto& e : quadPool) {
            std::uint64_t k = e.key;
            const int qdh = (int)(k & 0xFFull);
            k >>= 8;
            int opsQ[4];
            for (int mp = 3; mp >= 0; --mp) { opsQ[mp] = (int)(k % 128ull); k /= 128ull; }
            std::fprintf(stderr, " %s+%s+%s+%s(w%lld,d%x)", nm(opsQ[0]).c_str(), nm(opsQ[1]).c_str(), nm(opsQ[2]).c_str(), nm(opsQ[3]).c_str(), e.weight, qdh);
        }
        std::fprintf(stderr, "\nFUSE pentas:");
        for (auto& e : pentaPool) {
            std::uint64_t k = e.key;
            const int pdh = (int)(k & 0x3FFull);
            k >>= 10;
            int opsP[5];
            for (int mp = 4; mp >= 0; --mp) { opsP[mp] = (int)(k % 128ull); k /= 128ull; }
            std::fprintf(stderr, " %s+%s+%s+%s+%s(w%lld,d%x)", nm(opsP[0]).c_str(), nm(opsP[1]).c_str(), nm(opsP[2]).c_str(), nm(opsP[3]).c_str(), nm(opsP[4]).c_str(), e.weight, pdh);
        }
        std::fprintf(stderr, "\nFUSE septas:");
        for (auto& e : septaPool) {
            std::uint64_t k = e.key;
            const int sdh = (int)(k & 0x3FFFull);
            k >>= 14;
            int opsS[7];
            for (int mp = 6; mp >= 0; --mp) { opsS[mp] = (int)(k % 128ull); k /= 128ull; }
            std::fprintf(stderr, " %s+%s+%s+%s+%s+%s+%s(w%lld,d%x)", nm(opsS[0]).c_str(), nm(opsS[1]).c_str(), nm(opsS[2]).c_str(), nm(opsS[3]).c_str(), nm(opsS[4]).c_str(), nm(opsS[5]).c_str(), nm(opsS[6]).c_str(), e.weight, sdh);
        }
        std::fprintf(stderr, "\nFUSE octas:");
        for (auto& e : octaPool) {
            std::uint64_t k = e.key;
            int opsO[8];
            for (int mp = 7; mp >= 0; --mp) { opsO[mp] = (int)(k & 127ull); k >>= 7; }
            int odh = 0;
            for (int mp = 0; mp < 8; ++mp) odh |= (hexaSlotType(opsO[mp]) << (2 * mp));
            std::fprintf(stderr, " %s+%s+%s+%s+%s+%s+%s+%s(w%lld,d%x)", nm(opsO[0]).c_str(), nm(opsO[1]).c_str(), nm(opsO[2]).c_str(), nm(opsO[3]).c_str(), nm(opsO[4]).c_str(), nm(opsO[5]).c_str(), nm(opsO[6]).c_str(), nm(opsO[7]).c_str(), e.weight, odh);
        }
        std::fprintf(stderr, "\nFUSE nonas:");
        for (auto& e : nonaPool) {
            std::uint64_t k = e.key;
            int opsN[9];
            for (int mp = 8; mp >= 0; --mp) { opsN[mp] = (int)(k & 127ull); k >>= 7; }
            std::fprintf(stderr, " %s+%s+%s+%s+%s+%s+%s+%s+%s(w%lld)", nm(opsN[0]).c_str(), nm(opsN[1]).c_str(), nm(opsN[2]).c_str(), nm(opsN[3]).c_str(), nm(opsN[4]).c_str(), nm(opsN[5]).c_str(), nm(opsN[6]).c_str(), nm(opsN[7]).c_str(), nm(opsN[8]).c_str(), e.weight);
        }
        std::fprintf(stderr, "\nFUSE hexas:");
        for (auto& e : hexaPool) {
            std::uint64_t k = e.key;
            const int kmh = (int)(k % 4096ull);
            k /= 4096ull;
            int opsH[6];
            for (int mp = 5; mp >= 0; --mp) { opsH[mp] = (int)(k % 128ull); k /= 128ull; }
            std::fprintf(stderr, " %s+%s+%s+%s+%s+%s(w%lld,d%x)", nm(opsH[0]).c_str(), nm(opsH[1]).c_str(), nm(opsH[2]).c_str(), nm(opsH[3]).c_str(), nm(opsH[4]).c_str(), nm(opsH[5]).c_str(), e.weight, kmh);
        }
        std::fprintf(stderr, "\n");
    }

    for (const auto& c : pairPool) {
        const int opA = (int)(c.key >> 32);
        const int opB = (int)(c.key & 0xFFFFFFFFull);
        ir.pairOps.push_back(opA);
        ir.pairOps.push_back(opB);
        ir.pairShapes.push_back(pairAOp(opB) ? 0 : 1);
    }
    if (tripsOK) {
        for (const auto& c : tripPool) {
            ir.tripOps.push_back((int)((c.key >> 40) & 0xFFFFFFFFull));
            ir.tripOps.push_back((int)((c.key >> 32) & 0xFFull));
            ir.tripOps.push_back((int)(c.key & 0xFFFFFFull));
            ir.tripShapes.push_back((int)((c.key >> 24) & 0xFFull));
        }
        for (const auto& c : quadPool) {
            std::uint64_t k = c.key;
            const int qd = (int)(k & 0xFFull);
            k >>= 8;
            int opsQ[4];
            for (int mp = 3; mp >= 0; --mp) {
                opsQ[mp] = (int)(k % 128ull);
                k /= 128ull;
            }
            for (int mp = 0; mp < 4; ++mp) ir.quadOps.push_back(opsQ[mp]);
            ir.quadK.push_back(qd);
        }
        for (const auto& c : pentaPool) {
            std::uint64_t k = c.key;
            const int pd = (int)(k & 0x3FFull);
            k >>= 10;
            int opsP[5];
            for (int mp = 4; mp >= 0; --mp) {
                opsP[mp] = (int)(k % 128ull);
                k /= 128ull;
            }
            for (int mp = 0; mp < 5; ++mp) ir.pentaOps.push_back(opsP[mp]);
            ir.pentaK.push_back(pd);
        }
        for (const auto& c : hexaPool) {
            std::uint64_t k = c.key;
            const int km = (int)(k % 4096ull);
            k /= 4096ull;
            int ops[6];
            for (int mp = 5; mp >= 0; --mp) {
                ops[mp] = (int)(k % 128ull);
                k /= 128ull;
            }
            for (int mp = 0; mp < 6; ++mp) ir.hexaOps.push_back(ops[mp]);
            ir.hexaK.push_back(km);
        }
        for (const auto& c : septaPool) {
            std::uint64_t k = c.key;
            const int sd = (int)(k & 0x3FFFull);
            k >>= 14;
            int opsS[7];
            for (int mp = 6; mp >= 0; --mp) {
                opsS[mp] = (int)(k % 128ull);
                k /= 128ull;
            }
            for (int mp = 0; mp < 7; ++mp) ir.septaOps.push_back(opsS[mp]);
            ir.septaK.push_back(sd);
        }
        for (const auto& c : octaPool) {
            std::uint64_t k = c.key;
            int opsO[8];
            for (int mp = 7; mp >= 0; --mp) {
                opsO[mp] = (int)(k & 127ull);
                k >>= 7;
            }
            int od = 0;
            for (int mp = 0; mp < 8; ++mp) od |= (hexaSlotType(opsO[mp]) << (2 * mp));
            for (int mp = 0; mp < 8; ++mp) ir.octaOps.push_back(opsO[mp]);
            ir.octaK.push_back(od);
        }
        for (const auto& c : nonaPool) {
            std::uint64_t k = c.key;
            int opsN[9];
            for (int mp = 8; mp >= 0; --mp) {
                opsN[mp] = (int)(k & 127ull);
                k >>= 7;
            }
            int nd = 0;
            for (int mp = 0; mp < 9; ++mp) nd |= (hexaSlotType(opsN[mp]) << (2 * mp));
            for (int mp = 0; mp < 9; ++mp) ir.nonaOps.push_back(opsN[mp]);
            ir.nonaK.push_back(nd);
        }
    }
    if (ir.pairOps.empty() && ir.tripOps.empty() && ir.quadOps.empty() &&
        ir.pentaOps.empty() && ir.hexaOps.empty() && ir.septaOps.empty() &&
        ir.octaOps.empty() && ir.nonaOps.empty())
        return;


    int total = 0;
    int piApp = 0;
    static const int maxFuse = std::getenv("EXF_MAXFUSE") ? std::atoi(std::getenv("EXF_MAXFUSE")) : -1;
    int fuseCnt = 0;
    for (auto& p : ir.protos) {
        const int pi = piApp++;
        std::vector<VInstr>& c = p.code;
        if (c.size() < 2) continue;
        std::vector<char> leader;
        collectPairLeaders(p, leader);
        std::vector<VInstr> out;
        out.reserve(c.size());
        std::vector<int> map(c.size(), -1);
        auto kForSlot = [&](const VInstr* src) -> int {
            if (src->op == VOP_ADDI || src->op == VOP_SUBI ||
                src->op == VOP_MULI || src->op == VOP_DIVI)
                return immKIdx(p.ks, (double)src->s);
            return src->k;
        };
        size_t i = 0;
        bool changed = false;
        while (i < c.size()) {
            bool fused = false;
            if (i + 8 < c.size() && (maxFuse < 0 || fuseCnt < maxFuse) && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)] && !leader[(size_t)(i + 4)] &&
                !leader[(size_t)(i + 5)] && !leader[(size_t)(i + 6)] &&
                !leader[(size_t)(i + 7)] && !leader[(size_t)(i + 8)]) {
                const VInstr* nm[9] = {&c[i], &c[i + 1], &c[i + 2], &c[i + 3],
                                       &c[i + 4], &c[i + 5], &c[i + 6], &c[i + 7],
                                       &c[i + 8]};
                int nkm = 0;
                bool nok = true;
                for (int mp = 0; mp < 9; ++mp) {
                    const int t = hexaSlotType(nm[mp]->op);
                    if (t < 0) { nok = false; break; }
                    nkm |= (t << (2 * mp));
                }
                if (nok && nonaDescOK(nkm)) {
                    for (int ni9 = 0; ni9 < (int)ir.nonaK.size(); ++ni9) {
                        bool match = ir.nonaK[(size_t)ni9] == nkm;
                        for (int mp = 0; match && mp < 9; ++mp)
                            if (ir.nonaOps[(size_t)(9 * ni9 + mp)] != nm[mp]->op) match = false;
                        if (!match) continue;
                        VInstr f;
                        f.op = VOP_NONAN + ni9;
                        f.a = nm[0]->a; f.b = nm[0]->b; f.c = nm[0]->c;
                        f.k = ((nkm & 3) ? kForSlot(nm[0]) : -1);
                        f.a2 = nm[1]->a; f.b2 = nm[1]->b; f.c2 = nm[1]->c;
                        f.k2 = (((nkm >> 2) & 3) ? kForSlot(nm[1]) : -1);
                        f.a3 = nm[2]->a; f.b3 = nm[2]->b; f.c3 = nm[2]->c;
                        f.k3 = (((nkm >> 4) & 3) ? kForSlot(nm[2]) : -1);
                        f.a4 = nm[3]->a; f.b4 = nm[3]->b; f.c4 = nm[3]->c;
                        f.k4 = (((nkm >> 6) & 3) ? kForSlot(nm[3]) : -1);
                        f.a5 = nm[4]->a; f.b5 = nm[4]->b; f.c5 = nm[4]->c;
                        f.k5 = (((nkm >> 8) & 3) ? kForSlot(nm[4]) : -1);
                        f.a6 = nm[5]->a; f.b6 = nm[5]->b; f.c6 = nm[5]->c;
                        f.k6 = (((nkm >> 10) & 3) ? kForSlot(nm[5]) : -1);
                        f.a7 = nm[6]->a; f.b7 = nm[6]->b; f.c7 = nm[6]->c;
                        f.k7 = (((nkm >> 12) & 3) ? kForSlot(nm[6]) : -1);
                        f.a8 = nm[7]->a; f.b8 = nm[7]->b; f.c8 = nm[7]->c;
                        f.k8 = (((nkm >> 14) & 3) ? kForSlot(nm[7]) : -1);
                        f.a9 = nm[8]->a; f.b9 = nm[8]->b; f.c9 = nm[8]->c;
                        f.k9 = (((nkm >> 16) & 3) ? kForSlot(nm[8]) : -1);
                        out.push_back(f);
                        for (int mp = 0; mp < 9; ++mp)
                            map[i + mp] = (int)out.size() - 1;
                        i += 9;
                        fused = true;
                        changed = true;
                        ++total;
                        ++fuseCnt;
                        break;
                    }
                }
            }
            if (!fused && i + 7 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)] && !leader[(size_t)(i + 4)] &&
                !leader[(size_t)(i + 5)] && !leader[(size_t)(i + 6)] &&
                !leader[(size_t)(i + 7)]) {
                const VInstr* om[8] = {&c[i], &c[i + 1], &c[i + 2], &c[i + 3],
                                       &c[i + 4], &c[i + 5], &c[i + 6], &c[i + 7]};
                int okm = 0;
                bool ook = true;
                for (int mp = 0; mp < 8; ++mp) {
                    const int t = hexaSlotType(om[mp]->op);
                    if (t < 0) { ook = false; break; }
                    okm |= (t << (2 * mp));
                }
                if (ook && octaDescOK(okm)) {
                    for (int oi8 = 0; oi8 < (int)ir.octaK.size(); ++oi8) {
                        bool match = ir.octaK[(size_t)oi8] == okm;
                        for (int mp = 0; match && mp < 8; ++mp)
                            if (ir.octaOps[(size_t)(8 * oi8 + mp)] != om[mp]->op) match = false;
                        if (!match) continue;
                        VInstr f;
                        f.op = VOP_OCTAN + oi8;
                        f.a = om[0]->a; f.b = om[0]->b; f.c = om[0]->c;
                        f.k = ((okm & 3) ? kForSlot(om[0]) : -1);
                        f.a2 = om[1]->a; f.b2 = om[1]->b; f.c2 = om[1]->c;
                        f.k2 = (((okm >> 2) & 3) ? kForSlot(om[1]) : -1);
                        f.a3 = om[2]->a; f.b3 = om[2]->b; f.c3 = om[2]->c;
                        f.k3 = (((okm >> 4) & 3) ? kForSlot(om[2]) : -1);
                        f.a4 = om[3]->a; f.b4 = om[3]->b; f.c4 = om[3]->c;
                        f.k4 = (((okm >> 6) & 3) ? kForSlot(om[3]) : -1);
                        f.a5 = om[4]->a; f.b5 = om[4]->b; f.c5 = om[4]->c;
                        f.k5 = (((okm >> 8) & 3) ? kForSlot(om[4]) : -1);
                        f.a6 = om[5]->a; f.b6 = om[5]->b; f.c6 = om[5]->c;
                        f.k6 = (((okm >> 10) & 3) ? kForSlot(om[5]) : -1);
                        f.a7 = om[6]->a; f.b7 = om[6]->b; f.c7 = om[6]->c;
                        f.k7 = (((okm >> 12) & 3) ? kForSlot(om[6]) : -1);
                        f.a8 = om[7]->a; f.b8 = om[7]->b; f.c8 = om[7]->c;
                        f.k8 = (((okm >> 14) & 3) ? kForSlot(om[7]) : -1);
                        out.push_back(f);
                        for (int mp = 0; mp < 8; ++mp)
                            map[i + mp] = (int)out.size() - 1;
                        i += 8;
                        fused = true;
                        changed = true;
                        ++total;
                        break;
                    }
                }
            }
            if (!fused && i + 6 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)] && !leader[(size_t)(i + 4)] &&
                !leader[(size_t)(i + 5)] && !leader[(size_t)(i + 6)]) {
                const VInstr* sm[7] = {&c[i], &c[i + 1], &c[i + 2], &c[i + 3],
                                       &c[i + 4], &c[i + 5], &c[i + 6]};
                int skm = 0;
                bool sok = true;
                for (int mp = 0; mp < 7; ++mp) {
                    const int t = hexaSlotType(sm[mp]->op);
                    if (t < 0) { sok = false; break; }
                    skm |= (t << (2 * mp));
                }
                if (sok && septaDescOK(skm)) {
                    for (int si7 = 0; si7 < (int)ir.septaK.size(); ++si7) {
                        if (ir.septaK[(size_t)si7] != skm ||
                            ir.septaOps[(size_t)(7 * si7)] != sm[0]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 1)] != sm[1]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 2)] != sm[2]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 3)] != sm[3]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 4)] != sm[4]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 5)] != sm[5]->op ||
                            ir.septaOps[(size_t)(7 * si7 + 6)] != sm[6]->op)
                            continue;
                        VInstr f;
                        f.op = VOP_SEPTAN + si7;
                        f.a = sm[0]->a; f.b = sm[0]->b; f.c = sm[0]->c;
                        f.k = ((skm & 3) ? kForSlot(sm[0]) : -1);
                        f.a2 = sm[1]->a; f.b2 = sm[1]->b; f.c2 = sm[1]->c;
                        f.k2 = (((skm >> 2) & 3) ? kForSlot(sm[1]) : -1);
                        f.a3 = sm[2]->a; f.b3 = sm[2]->b; f.c3 = sm[2]->c;
                        f.k3 = (((skm >> 4) & 3) ? kForSlot(sm[2]) : -1);
                        f.a4 = sm[3]->a; f.b4 = sm[3]->b; f.c4 = sm[3]->c;
                        f.k4 = (((skm >> 6) & 3) ? kForSlot(sm[3]) : -1);
                        f.a5 = sm[4]->a; f.b5 = sm[4]->b; f.c5 = sm[4]->c;
                        f.k5 = (((skm >> 8) & 3) ? kForSlot(sm[4]) : -1);
                        f.a6 = sm[5]->a; f.b6 = sm[5]->b; f.c6 = sm[5]->c;
                        f.k6 = (((skm >> 10) & 3) ? kForSlot(sm[5]) : -1);
                        f.a7 = sm[6]->a; f.b7 = sm[6]->b; f.c7 = sm[6]->c;
                        f.k7 = (((skm >> 12) & 3) ? kForSlot(sm[6]) : -1);
                        out.push_back(f);
                        for (int mp = 0; mp < 7; ++mp)
                            map[i + mp] = (int)out.size() - 1;
                        i += 7;
                        fused = true;
                        changed = true;
                        ++total;
                        break;
                    }
                }
            }
            if (!fused && i + 5 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)] && !leader[(size_t)(i + 4)] && !leader[(size_t)(i + 5)]) {
                const VInstr& p0 = c[i];
                const VInstr& p1 = c[i + 1];
                const VInstr& p2 = c[i + 2];
                const VInstr& p3 = c[i + 3];
                const VInstr& p4 = c[i + 4];
                const VInstr& p5 = c[i + 5];
                const VInstr* pm[6] = {&p0, &p1, &p2, &p3, &p4, &p5};
                int hkm = 0;
                int hnK = 0;
                bool hok = true;
                for (int mp = 0; mp < 6; ++mp) {
                    const int t = hexaSlotType(pm[mp]->op);
                    if (t < 0) { hok = false; break; }
                    if (t == 2) ++hnK;
                    hkm |= (t << (2 * mp));
                }
                if (hok && hnK <= 5) {
                    for (int hi6 = 0; hi6 < (int)ir.hexaK.size(); ++hi6) {
                        if (ir.hexaK[(size_t)hi6] != hkm ||
                            ir.hexaOps[(size_t)(6 * hi6)] != p0.op ||
                            ir.hexaOps[(size_t)(6 * hi6 + 1)] != p1.op ||
                            ir.hexaOps[(size_t)(6 * hi6 + 2)] != p2.op ||
                            ir.hexaOps[(size_t)(6 * hi6 + 3)] != p3.op ||
                            ir.hexaOps[(size_t)(6 * hi6 + 4)] != p4.op ||
                            ir.hexaOps[(size_t)(6 * hi6 + 5)] != p5.op)
                            continue;
                        VInstr f;
                        f.op = VOP_HEXAN + hi6;
                        f.a = p0.a; f.b = p0.b; f.c = p0.c;
                        f.k = (hkm & 3) ? kForSlot(&p0) : -1;
                        f.a2 = p1.a; f.b2 = p1.b; f.c2 = p1.c;
                        f.k2 = ((hkm >> 2) & 3) ? kForSlot(&p1) : -1;
                        f.a3 = p2.a; f.b3 = p2.b; f.c3 = p2.c;
                        f.k3 = ((hkm >> 4) & 3) ? kForSlot(&p2) : -1;
                        f.a4 = p3.a; f.b4 = p3.b; f.c4 = p3.c;
                        f.k4 = ((hkm >> 6) & 3) ? kForSlot(&p3) : -1;
                        f.a5 = p4.a; f.b5 = p4.b; f.c5 = p4.c;
                        f.k5 = ((hkm >> 8) & 3) ? kForSlot(&p4) : -1;
                        f.a6 = p5.a; f.b6 = p5.b; f.c6 = p5.c;
                        f.k6 = ((hkm >> 10) & 3) ? kForSlot(&p5) : -1;
                        out.push_back(f);
                        for (int mp = 0; mp < 6; ++mp)
                            map[i + mp] = (int)out.size() - 1;
                        i += 6;
                        fused = true;
                        changed = true;
                        ++total;
                        break;
                    }
                }
            }
            if (!fused && i + 4 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)] && !leader[(size_t)(i + 4)]) {
                const VInstr& p0 = c[i];
                const VInstr& p1 = c[i + 1];
                const VInstr& p2 = c[i + 2];
                const VInstr& p3 = c[i + 3];
                const VInstr& p4 = c[i + 4];
                const VInstr* pm[5] = {&p0, &p1, &p2, &p3, &p4};
                int pkm = 0;
                bool pok = true;
                for (int mp = 0; mp < 5; ++mp) {
                    const int t = hexaSlotType(pm[mp]->op);
                    if (t < 0) { pok = false; break; }
                    pkm |= (t << (2 * mp));
                }
                if (pok) {
                    for (int pi5 = 0; pi5 < (int)ir.pentaK.size(); ++pi5) {
                        if (ir.pentaK[(size_t)pi5] != pkm ||
                            ir.pentaOps[(size_t)(5 * pi5)] != p0.op ||
                            ir.pentaOps[(size_t)(5 * pi5 + 1)] != p1.op ||
                            ir.pentaOps[(size_t)(5 * pi5 + 2)] != p2.op ||
                            ir.pentaOps[(size_t)(5 * pi5 + 3)] != p3.op ||
                            ir.pentaOps[(size_t)(5 * pi5 + 4)] != p4.op)
                            continue;
                        VInstr f;
                        f.op = VOP_PENTA0 + pi5;
                        f.a = p0.a; f.b = p0.b; f.c = p0.c;
                        f.k = ((pkm & 3) ? kForSlot(&p0) : -1);
                        f.a2 = p1.a; f.b2 = p1.b; f.c2 = p1.c;
                        f.k2 = (((pkm >> 2) & 3) ? kForSlot(&p1) : -1);
                        f.a3 = p2.a; f.b3 = p2.b; f.c3 = p2.c;
                        f.k3 = (((pkm >> 4) & 3) ? kForSlot(&p2) : -1);
                        f.a4 = p3.a; f.b4 = p3.b; f.c4 = p3.c;
                        f.k4 = (((pkm >> 6) & 3) ? kForSlot(&p3) : -1);
                        f.a5 = p4.a; f.b5 = p4.b; f.c5 = p4.c;
                        f.k5 = (((pkm >> 8) & 3) ? kForSlot(&p4) : -1);
                        out.push_back(f);
                        map[i] = (int)out.size() - 1;
                        map[i + 1] = (int)out.size() - 1;
                        map[i + 2] = (int)out.size() - 1;
                        map[i + 3] = (int)out.size() - 1;
                        map[i + 4] = (int)out.size() - 1;
                        i += 5;
                        fused = true;
                        changed = true;
                        ++total;
                        break;
                    }
                }
            }
            if (!fused && i + 3 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)] &&
                !leader[(size_t)(i + 3)]) {
                const VInstr& q0 = c[i];
                const VInstr& q1 = c[i + 1];
                const VInstr& q2 = c[i + 2];
                const VInstr& q3 = c[i + 3];
                const VInstr* qm[4] = {&q0, &q1, &q2, &q3};
                int qkm = 0;
                bool qok = true;
                for (int mp = 0; mp < 4; ++mp) {
                    const int t = hexaSlotType(qm[mp]->op);
                    if (t < 0) { qok = false; break; }
                    qkm |= (t << (2 * mp));
                }
                if (qok && quadDescOK(qkm)) {
                    for (int qi = 0; qi < (int)ir.quadK.size(); ++qi) {
                        if (ir.quadK[(size_t)qi] != qkm ||
                            ir.quadOps[(size_t)(4 * qi)] != q0.op ||
                            ir.quadOps[(size_t)(4 * qi + 1)] != q1.op ||
                            ir.quadOps[(size_t)(4 * qi + 2)] != q2.op ||
                            ir.quadOps[(size_t)(4 * qi + 3)] != q3.op)
                            continue;
                        VInstr f;
                        f.op = VOP_QUAD0 + qi;
                        f.a = q0.a; f.b = q0.b; f.c = q0.c;
                        f.k = ((qkm & 3) ? kForSlot(&q0) : -1);
                        f.a2 = q1.a; f.b2 = q1.b; f.c2 = q1.c;
                        f.k2 = (((qkm >> 2) & 3) ? kForSlot(&q1) : -1);
                        f.a3 = q2.a; f.b3 = q2.b; f.c3 = q2.c;
                        f.k3 = (((qkm >> 4) & 3) ? kForSlot(&q2) : -1);
                        f.a4 = q3.a; f.b4 = q3.b; f.c4 = q3.c;
                        f.k4 = (((qkm >> 6) & 3) ? kForSlot(&q3) : -1);
                        out.push_back(f);
                        map[i] = (int)out.size() - 1;
                        map[i + 1] = (int)out.size() - 1;
                        map[i + 2] = (int)out.size() - 1;
                        map[i + 3] = (int)out.size() - 1;
                        i += 4;
                        fused = true;
                        changed = true;
                        ++total;
                        break;
                    }
                }
            }
            if (!fused && i + 2 < c.size() && !leader[(size_t)(i + 1)] && !leader[(size_t)(i + 2)]) {
                const VInstr& in = c[i];
                const VInstr& nx = c[i + 1];
                const VInstr& nx2 = c[i + 2];
                const bool fk = pairBKop(in.op);
                const bool fkOK = fk ? (in.op == VOP_LOADK) : pairAOp(in.op);
                if (fkOK && pairAOp(nx.op)) {
                    const bool tk = pairBKop(nx2.op);
                    const bool tkOK = tk ? (nx2.op == VOP_LOADK) : pairAOp(nx2.op);
                    if (tkOK) {
                        int shape = fk ? (tk ? 3 : 2) : (tk ? 1 : 0);
                        for (int tk2 = 0; tk2 < (int)ir.tripShapes.size(); ++tk2) {
                            if (ir.tripShapes[(size_t)tk2] != shape ||
                                ir.tripOps[(size_t)(3 * tk2)] != in.op ||
                                ir.tripOps[(size_t)(3 * tk2 + 1)] != nx.op ||
                                ir.tripOps[(size_t)(3 * tk2 + 2)] != nx2.op)
                                continue;
                            VInstr f;
                            f.op = VOP_TRIP0 + tk2;
                            f.a = in.a;
                            f.b = in.b;
                            f.c = in.c;
                            f.k = fk ? in.k : -1;
                            f.a2 = nx.a;
                            f.b2 = nx.b;
                            f.c2 = nx.c;
                            f.k2 = -1;
                            f.a3 = nx2.a;
                            f.b3 = nx2.b;
                            f.c3 = nx2.c;
                            f.k3 = tk ? nx2.k : -1;
                            out.push_back(f);
                            map[i] = (int)out.size() - 1;
                            map[i + 1] = (int)out.size() - 1;
                            map[i + 2] = (int)out.size() - 1;
                            i += 3;
                            fused = true;
                            changed = true;
                            ++total;
                            break;
                        }
                    }
                }
            }
            if (!fused) {
                if (i + 1 < c.size() && !leader[(size_t)(i + 1)]) {
                    const VInstr& in = c[i];
                    const VInstr& nx = c[i + 1];
                    if (pairAOp(in.op)) {
                        for (int pk = 0; pk < (int)ir.pairShapes.size(); ++pk) {
                            if (ir.pairOps[(size_t)(2 * pk)] != in.op ||
                                ir.pairOps[(size_t)(2 * pk + 1)] != nx.op)
                                continue;
                            VInstr f;
                            f.op = VOP_PAIR0 + pk;
                            f.a = in.a;
                            f.b = in.b;
                            f.c = in.c;
                            f.a2 = nx.a;
                            f.b2 = nx.b;
                            f.c2 = nx.c;
                            f.k2 = nx.k;
                            out.push_back(f);
                            map[i] = (int)out.size() - 1;
                            map[i + 1] = (int)out.size() - 1;
                            i += 2;
                            fused = true;
                            changed = true;
                            ++total;
                            break;
                        }
                    }
                }
            }
            if (!fused) {
                out.push_back(c[i]);
                map[i] = (int)out.size() - 1;
                i += 1;
            }
        }
        if (changed) {
            for (auto& in2 : out)
                if (in2.jump && in2.target >= 0 && in2.target < (int)map.size() &&
                    map[(size_t)in2.target] >= 0)
                    in2.target = map[(size_t)in2.target];
            for (auto& fe : p.flat)
                if (fe.second >= 0 && fe.second < (int)map.size() &&
                    map[(size_t)fe.second] >= 0)
                    fe.second = map[(size_t)fe.second];
            p.code = std::move(out);
        }
    }
    ir.pairCount = total;
    ir.quadCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_QUAD0 && w.op <= VOP_QUAD7) ++ir.quadCount;
    ir.tripCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_TRIP0 && w.op <= VOP_TRIP7) ++ir.tripCount;
    ir.pentaCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_PENTA0 && w.op <= VOP_PENTA7) ++ir.pentaCount;
    ir.hexaCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_HEXAN && w.op <= VOP_HEXA7) ++ir.hexaCount;
    ir.septaCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_SEPTAN && w.op <= VOP_SEPTA7) ++ir.septaCount;
    ir.octaCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_OCTAN && w.op <= VOP_OCTA7) ++ir.octaCount;
    ir.nonaCount = 0;
    for (auto& p : ir.protos)
        for (const VInstr& w : p.code)
            if (w.op >= VOP_NONAN && w.op <= VOP_NONA6) ++ir.nonaCount;
}

void runVmPasses(VmIR& ir, std::uint64_t seed, const VmOptions& opt) {
    Rng rng(seed ^ 0x5A5A57A1ULL);
    const char* dbg = std::getenv("EXF_PASSES");
    std::string on = dbg ? dbg : "branch,fuse,arith,opaque,decoy,flatten,shuffle,thread";
    auto has = [&](const std::string& t) {
        size_t pos = 0;
        while ((pos = on.find(t, pos)) != std::string::npos) {
            bool lOK = pos == 0 || on[pos - 1] == ',';
            bool rOK = pos + t.size() == on.size() || on[pos + t.size()] == ',';
            if (lOK && rOK) return true;
            ++pos;
        }
        return false;
    };
    std::vector<int> parentOf(ir.protos.size(), -1);
    for (size_t pi = 0; pi < ir.protos.size(); ++pi)
        for (int ch : ir.protos[pi].children)
            if (ch >= 0 && ch < (int)ir.protos.size()) parentOf[ch] = (int)pi;
    for (auto& p : ir.protos) {
        if (std::getenv("EXF_NRDBG")) std::cerr << "NR start " << p.nregs << "\n";
        if (opt.branchChance > 0 && has("branch"))
            passBranchXformProto(p, rng, opt.branchChance);
        if (opt.fuseChance > 0 && has("fuse"))
            passFuseProto(p, rng, opt.fuseChance);
        if (opt.arithChance > 0 && has("arith"))
            passArithProto(p, rng, opt.arithChance);
        if (opt.opaqueChance > 0 && has("opaque"))
            passOpaqueProto(p, rng, opt.opaqueChance);
        if (opt.decoyChance > 0 && has("decoy"))
        {
            static size_t dpi = 0;
            passDecoyProto(p, rng, opt.decoyChance,
                           seed ^ (0xA5F00Dull + dpi * 766503ull));
            ++dpi;
        }
        passRegRandProto(p, rng, opt.regBaseMax);
        if (opt.ghostChance > 0 && has("ghost"))
            passGhostProto(p, rng, opt.ghostChance);
        if (std::getenv("EXF_NRDBG")) std::cerr << "NR end " << p.nregs << "\n";
        bool flattened = false;
        if (opt.flattenChance > 0 && has("flatten") &&
            rng.chance(opt.flattenChance)) {
            flattened = passFlattenProto(p, rng);
        }
        if (!flattened && opt.shuffleBlocks && has("shuffle")) {
            passShuffleProto(p, rng);
        }
        if (has("thread")) passThreadProto(p);
    }
    passSuperops(ir, rng, opt.pairChance);
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        int par = parentOf[pi];
        if (par < 0) continue;
        for (auto& u : ir.protos[pi].upvals)
            if (u.kind == 0) u.idx += ir.protos[par].regBase;
    }
}

namespace {

const char* opName(int op) {
    static const char* names[] = {
        "MOVE", "LOADNIL", "LOADTRUE", "LOADFALSE", "LOADINT", "LOADK",
        "GETGLOBAL", "SETGLOBAL", "GETUPVAL", "SETUPVAL",
        "GETT", "GETT_K", "SETT", "SETT_K", "NEWTABLE", "SETLIST", "SELF", "CONCAT",
        "ADD", "SUB", "MUL", "DIV", "MOD", "POW",
        "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK",
        "UNM", "NOT", "LEN",
        "JMP", "IFEQ", "IFNE", "IFLT", "IFLE", "IFGT", "IFGE", "JIFF", "JIFT",
        "IFEK", "IFNK", "FLEQ", "FLNE", "FLLT", "FLLE", "FLGT", "FLGE",
        "CALL", "CALLM", "TAILCALL", "RET", "RETM", "VARARG", "VARARG1", "SPILL",
        "CLOSURE", "CLOSE",
        "FORPREP", "FORLOOP", "TFOR",
        "DISPATCH",
        "GETGF", "SCALL", "RETK",
        "MCALL", "GCALL", "MTAIL", "GTAIL", "KRET", "CRET",
        "SCT", "CRTM",
        "TSETK", "TGET2", "KARITH", "MVSETK",
        "RSUBK", "RDIVK", "RPOWK",
        "ADDI", "SUBI", "MULI",
        "IFLTK", "IFLEK", "IFGTK", "IFGEK",
        "IFKLT", "IFKLE", "IFKGT", "IFKGE",
        "CALL1", "CALL2", "CALL3",
        "RET0", "RET1",
        "GETTK", "GETTRK", "SETTRK",
        "NEWTAB_LIST",
        "LOAD2K", "MOVE2",
        "CONCAT2", "CONCAT3", "CONCATK",
        "GETT_I", "SETT_I",
        "FORPREP1", "FORLOOP1", "STATEJMP",
        "TGETC", "TADDK", "CALL4", "DIVI", "FDIV"
    };
    if (op >= VOP_OCTAN && op <= VOP_OCTA7) {
        static char on[16];
        std::snprintf(on, sizeof(on), "OCTA%d", op - VOP_OCTAN);
        return on;
    }
    if (op >= VOP_SEPTAN && op <= VOP_SEPTA7) {
        static char sn[16];
        std::snprintf(sn, sizeof(sn), "SEPTA%d", op - VOP_SEPTAN);
        return sn;
    }
    if (op >= VOP_DECOY0 && op < VOP_COUNT) {
        static char dn[16];
        std::snprintf(dn, sizeof(dn), "DECOY%d", op - VOP_DECOY0);
        return dn;
    }
    int nreal = VOP_DECOY0;
    return op >= 0 && op < nreal ? names[op] : "?";
}

}

void dumpVmIR(const VmIR& ir, std::ostream& os) {
    for (size_t pi = 0; pi < ir.protos.size(); ++pi) {
        const VProto& p = ir.protos[pi];
        os << "== proto " << pi << " params=" << p.nparams
           << " vararg=" << (p.vararg ? 1 : 0)
           << " nregs=" << p.nregs << "\n";
        for (size_t ui = 0; ui < p.upvals.size(); ++ui)
            os << "  upval[" << (ui + 1) << "] kind=" << p.upvals[ui].kind
               << " idx=" << p.upvals[ui].idx << "\n";
        for (size_t ki = 0; ki < p.ks.size(); ++ki) {
            const VConst& c = p.ks[ki];
            os << "  k[" << (ki + 1) << "] ";
            switch (c.t) {
                case VConst::NIL: os << "nil"; break;
                case VConst::BOOL: os << (c.b ? "true" : "false"); break;
                case VConst::NUM: os << "num " << c.n; break;
                case VConst::STR: os << "str \"" << c.s << "\""; break;
            }
            os << "\n";
        }
        for (size_t ii = 0; ii < p.code.size(); ++ii) {
            const VInstr& in = p.code[ii];
            os << "  [" << ii << "] " << opName(in.op)
               << " a=" << in.a << " b=" << in.b << " c=" << in.c
               << " s=" << in.s << " k=" << in.k;
            if (in.jump && in.target >= 0) os << " -> " << in.target;
            os << "\n";
        }
        os << "  children:";
        for (int ch : p.children) os << " " << ch;
        os << "\n";
        os << "  flat:";
        for (size_t fi = 0; fi < p.flat.size(); ++fi)
            os << " " << p.flat[fi].first << "->" << p.flat[fi].second;
        os << "\n";
    }
}

std::vector<FakeProtoPlan> injectFakeProtos(VmIR& ir, std::uint64_t seed) {
    std::vector<FakeProtoPlan> plans;
    const size_t nreal = ir.protos.size();
    if (nreal == 0) return plans;
    Rng rng(seed ^ 0x9D41FA2EULL);
    const int nf = 3 + (int)rng.range(8);
    const int nboot = 1;

    auto mkJunkStr = [&rng]() {
        for (;;) {
            int len = 4 + (int)rng.range(9);
            std::string s;
            for (int i = 0; i < len; ++i) s.push_back((char)((int)('a' + rng.range(26))));
            if (s != "coroutine") return s;
        }
    };

    for (int f = 0; f < nf; ++f) {
        VProto p;
        p.vararg = false;
        p.nparams = 0;
        p.regBase = 0;
        const bool trip = (f < nboot);
        double expected = 0.0;
        int maxreg = 0;
        auto addOp = [&p](int op, int a, int b, int c, std::int64_t s, int k) {
            VInstr in;
            in.op = op;
            in.a = a;
            in.b = b;
            in.c = c;
            in.s = s;
            in.k = k;
            p.code.push_back(in);
        };
        auto decoys = [&]() {
            int cnt = (int)rng.range(3);
            for (int q = 0; q < cnt; ++q)
                addOp((int)(VOP_DECOY0 + rng.range(60)), 0, 0, 0, 0, -1);
        };
        if (trip) {
            std::int64_t v1 = 1 + (std::int64_t)rng.range(99999);
            std::int64_t v2 = 1 + (std::int64_t)rng.range(99999);
            addOp(VOP_LOADINT, 1, 0, 0, v1, -1);
            decoys();
            addOp(VOP_LOADINT, 2, 0, 0, v2, -1);
            double d1 = (double)v1, d2 = (double)v2;
            int aop = (int)rng.range(3);
            if (aop == 0) {
                addOp(VOP_ADD, 3, 1, 2, 0, -1);
                expected = d1 + d2;
            } else if (aop == 1) {
                addOp(VOP_SUB, 3, 1, 2, 0, -1);
                expected = d1 - d2;
            } else {
                addOp(VOP_MUL, 3, 1, 2, 0, -1);
                expected = d1 * d2;
            }
            maxreg = 3;
            if (rng.chance(0.5)) {
                std::int64_t v3 = 1 + (std::int64_t)rng.range(99999);
                addOp(VOP_LOADINT, 4, 0, 0, v3, -1);
                double d3 = (double)v3;
                int aop2 = (int)rng.range(3);
                if (aop2 == 0) {
                    addOp(VOP_ADD, 5, 3, 4, 0, -1);
                    expected = expected + d3;
                } else if (aop2 == 1) {
                    addOp(VOP_MUL, 5, 3, 4, 0, -1);
                    expected = expected * d3;
                } else {
                    addOp(VOP_SUB, 5, 4, 3, 0, -1);
                    expected = d3 - expected;
                }
                maxreg = 5;
            }
            decoys();
            addOp(VOP_RET1, maxreg, 0, 0, 0, -1);
        } else {
            const int nkc = 2 + (int)rng.range(4);
            for (int q = 0; q < nkc; ++q) {
                VConst c;
                int shp = (int)rng.range(4);
                if (shp == 0) {
                    c.t = VConst::STR;
                    c.s = mkJunkStr();
                } else if (shp == 1) {
                    c.t = VConst::NUM;
                    c.n = (double)(1 + (int)rng.range(999999));
                } else if (shp == 2) {
                    c.t = VConst::NUM;
                    c.n = -(double)(1 + (int)rng.range(999999));
                } else {
                    c.t = VConst::BOOL;
                    c.b = rng.chance(0.5);
                }
                p.ks.push_back(c);
            }
            const int nops = 3 + (int)rng.range(6);
            for (int q = 0; q < nops; ++q) {
                int sel = (int)rng.range(9);
                int a = 1 + (int)rng.range(4);
                int b = 1 + (int)rng.range(4);
                int c2 = 1 + (int)rng.range(4);
                int k = 1 + (int)rng.range((std::uint64_t)nkc);
                if (sel == 0) addOp(VOP_MOVE, a, b, 0, 0, -1);
                else if (sel == 1)
                    addOp(VOP_LOADINT, a, 0, 0, rng.irange(-999999, 999999), -1);
                else if (sel == 2) addOp(VOP_LOADK, a, 0, 0, 0, k);
                else if (sel == 3)
                    addOp(rng.chance(0.5) ? VOP_ADDK : VOP_SUBK, a, b, 0, 0, k);
                else if (sel == 4) addOp(VOP_LOADTRUE, a, 0, 0, 0, -1);
                else if (sel == 5) addOp(VOP_LOADFALSE, a, 0, 0, 0, -1);
                else if (sel == 6) addOp(VOP_LOADNIL, a, b, 0, 0, -1);
                else if (sel == 7) addOp(VOP_UNM, a, b, 0, 0, -1);
                else addOp((int)(VOP_DECOY0 + rng.range(60)), a, b, c2, 0, -1);
            }
            maxreg = 4;
            if (rng.chance(0.5)) addOp(VOP_RET0, 0, 0, 0, 0, -1);
            else addOp(VOP_RET1, 1 + (int)rng.range(4), 0, 0, 0, -1);
        }
        p.nregs = maxreg + 3;
        const int fid = (int)ir.protos.size();
        ir.protos.push_back(std::move(p));
        if (trip) {
            FakeProtoPlan pl;
            pl.protoId = fid + 1;
            pl.expected = expected;
            plans.push_back(pl);
        }
        int host = (int)rng.range((std::uint64_t)nreal);
        ir.protos[(size_t)host].children.push_back(fid);
    }
    return plans;
}

}
}
