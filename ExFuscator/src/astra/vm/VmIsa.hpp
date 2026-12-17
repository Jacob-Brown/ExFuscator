/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include <deque>

#include "astra/Common.hpp"
#include "astra/Random.hpp"

namespace astra {
namespace vm {

enum VOp {
    VOP_MOVE = 0, VOP_LOADNIL, VOP_LOADTRUE, VOP_LOADFALSE, VOP_LOADINT, VOP_LOADK,
    VOP_GETGLOBAL, VOP_SETGLOBAL, VOP_GETUPVAL, VOP_SETUPVAL,
    VOP_GETT, VOP_GETT_K, VOP_SETT, VOP_SETT_K, VOP_NEWTABLE, VOP_SETLIST, VOP_SELF, VOP_CONCAT,
    VOP_ADD, VOP_SUB, VOP_MUL, VOP_DIV, VOP_MOD, VOP_POW,
    VOP_ADDK, VOP_SUBK, VOP_MULK, VOP_DIVK, VOP_MODK, VOP_POWK,
    VOP_UNM, VOP_NOT, VOP_LEN,
    VOP_JMP, VOP_IFEQ, VOP_IFNE, VOP_IFLT, VOP_IFLE, VOP_IFGT, VOP_IFGE, VOP_JIFF, VOP_JIFT,
    VOP_IFEK, VOP_IFNK, VOP_FLEQ, VOP_FLNE, VOP_FLLT, VOP_FLLE, VOP_FLGT, VOP_FLGE,
    VOP_CALL, VOP_CALLM, VOP_TAILCALL, VOP_RET, VOP_RETM, VOP_VARARG, VOP_VARARG1, VOP_SPILL,
    VOP_CLOSURE, VOP_CLOSE,
    VOP_FORPREP, VOP_FORLOOP, VOP_TFOR,
    VOP_DISPATCH,
    VOP_GETGF, VOP_SCALL, VOP_RETK,
    VOP_MCALL, VOP_GCALL, VOP_MTAIL, VOP_GTAIL, VOP_KRET, VOP_CRET,
    VOP_SCT, VOP_CRTM,
    VOP_TSETK, VOP_TGET2, VOP_KARITH, VOP_MVSETK,
    VOP_RSUBK, VOP_RDIVK, VOP_RPOWK,
    VOP_ADDI, VOP_SUBI, VOP_MULI,
    VOP_IFLTK, VOP_IFLEK, VOP_IFGTK, VOP_IFGEK,
    VOP_IFKLT, VOP_IFKLE, VOP_IFKGT, VOP_IFKGE,
    VOP_CALL1, VOP_CALL2, VOP_CALL3,
    VOP_RET0, VOP_RET1,
    VOP_GETTK, VOP_GETTRK, VOP_SETTRK,
    VOP_NEWTAB_LIST,
    VOP_LOAD2K, VOP_MOVE2,
    VOP_CONCAT2, VOP_CONCAT3, VOP_CONCATK,
    VOP_GETT_I, VOP_SETT_I,
    VOP_FORPREP1, VOP_FORLOOP1,
    VOP_STATEJMP,

    VOP_TGETC,
    VOP_TADDK,
    VOP_CALL4,
    VOP_DIVI,
    VOP_FDIV,
    VOP_GKFT,
    VOP_NGKF,
    VOP_LENK,
    VOP_MOVE3,
    VOP_SEPTAN = 121,
    VOP_SEPTA1 = 122,
    VOP_SEPTA2 = 123,
    VOP_SEPTA3 = 124,
    VOP_SEPTA4 = 125,
    VOP_SEPTA5 = 126,
    VOP_SEPTA6 = 127,
    VOP_SEPTA7 = 128,
    VOP_DECOY0 = 129,
    VOP_DECOY10 = 188,
    VOP_OCTAN = 189,
    VOP_OCTA1 = 190,
    VOP_OCTA2 = 191,
    VOP_OCTA3 = 192,
    VOP_OCTA4 = 193,
    VOP_OCTA5 = 194,
    VOP_OCTA6 = 195,
    VOP_OCTA7 = 196,
    VOP_NONAN = 197,
    VOP_NONA1 = 198,
    VOP_NONA2 = 199,
    VOP_NONA3 = 200,
    VOP_NONA4 = 201,
    VOP_NONA5 = 202,
    VOP_NONA6 = 203,
    VOP_DECOY11 = 204,
    VOP_PAIR0 = 205,
    VOP_PAIR11 = 216,
    VOP_TRIP0 = 217,
    VOP_TRIP7 = 224,
    VOP_QUAD0 = 225,
    VOP_QUAD7 = 232,
    VOP_PENTA0 = 233,
    VOP_PENTA7 = 240,
    VOP_HEXAN = 241,
    VOP_HEXA7 = 248,
    VOP_COUNT = 249
};

enum VFmtClass {
    VF_R4, VF_R3, VF_A2, VF_K2, VF_J24, VF_ABS24, VF_ABK, VF_KK, VF_JCS16, VF_SCA,
    VF_GCA, VF_ABSK, VF_ABS6, VF_AKK2
};

enum VLayout {
    VL_ABC4 = 0, VL_AB3, VL_A2, VL_AK3, VL_S24, VL_BAC4, VL_BA3,
    VL_KA3, VL_ABK5, VL_KK6, VL_S16C5, VL_ABS24, VL_SCA7, VL_SCK7, VL_ABSK7,
    VL_ABS6, VL_AKK6, VL_COUNT,
    VL_PAIR_RR = 17, VL_PAIR_RK = 18,
    VL_TRIP_RRR = 19, VL_TRIP_RRK = 20, VL_TRIP_KRR = 21, VL_TRIP_KRK = 22,
    VL_QUAD0 = 23, VL_QUAD1 = 24, VL_QUAD2 = 25, VL_QUAD3 = 26, VL_QUAD4 = 27,
    VL_QUAD5 = 28, VL_QUAD6 = 29, VL_QUAD7 = 30, VL_QUAD8 = 31, VL_QUAD9 = 32,
    VL_QUAD10 = 33, VL_QUAD11 = 34, VL_QUAD12 = 35, VL_QUAD13 = 36, VL_QUAD14 = 37,
    VL_QUAD15 = 38,
    VL_PENTA0 = 39,
    VL_PENTA1,
    VL_PENTA2,
    VL_PENTA3,
    VL_PENTA4,
    VL_PENTA5,
    VL_PENTA6,
    VL_PENTA7,
    VL_PENTA8,
    VL_PENTA9,
    VL_PENTA10,
    VL_PENTA11,
    VL_PENTA12,
    VL_PENTA13,
    VL_PENTA14,
    VL_PENTA15,
    VL_PENTA16,
    VL_PENTA17,
    VL_PENTA18,
    VL_PENTA19,
    VL_PENTA20,
    VL_PENTA21,
    VL_PENTA22,
    VL_PENTA23,
    VL_PENTA24,
    VL_PENTA25,
    VL_PENTA26,
    VL_PENTA27,
    VL_PENTA28,
    VL_PENTA29,
    VL_PENTA30,
    VL_PENTA31,
    VL_HEXAN = 71,
    VL_HEXA1,
    VL_HEXA2,
    VL_HEXA3,
    VL_HEXA4,
    VL_HEXA5,
    VL_HEXA6,
    VL_HEXA7,
    VL_HEXA8,
    VL_HEXA9,
    VL_HEXA10,
    VL_HEXA11,
    VL_HEXA12,
    VL_HEXA13,
    VL_HEXA14,
    VL_HEXA15,
    VL_HEXA16,
    VL_HEXA17,
    VL_HEXA18,
    VL_HEXA19,
    VL_HEXA20,
    VL_HEXA21,
    VL_HEXA22,
    VL_HEXA23,
    VL_HEXA24,
    VL_HEXA25,
    VL_HEXA26,
    VL_HEXA27,
    VL_HEXA28,
    VL_HEXA29,
    VL_HEXA30,
    VL_HEXA31,
    VL_HEXA32,
    VL_HEXA33,
    VL_HEXA34,
    VL_HEXA35,
    VL_HEXA36,
    VL_HEXA37,
    VL_HEXA38,
    VL_HEXA39,
    VL_HEXA40,
    VL_HEXA41,
    VL_HEXA42,
    VL_HEXA43,
    VL_HEXA44,
    VL_HEXA45,
    VL_HEXA46,
    VL_HEXA47,
    VL_HEXA48,
    VL_HEXA49,
    VL_HEXA50,
    VL_HEXA51,
    VL_HEXA52,
    VL_HEXA53,
    VL_HEXA54,
    VL_HEXA55,
    VL_HEXA56,
    VL_HEXA57,
    VL_HEXA58,
    VL_HEXA59,
    VL_HEXA60,
    VL_HEXA61,
    VL_HEXA62,
    VL_HEXA63,
    VL_SEPTAN = 135,
    VL_SEPTA1,
    VL_SEPTA2,
    VL_SEPTA3,
    VL_SEPTA4,
    VL_SEPTA5,
    VL_SEPTA6,
    VL_SEPTA7,
    VL_OCTAN = 143,
    VL_OCTA1,
    VL_OCTA2,
    VL_OCTA3,
    VL_OCTA4,
    VL_OCTA5,
    VL_OCTA6,
    VL_OCTA7,
    VL_NONAN = 151,
    VL_NONA1,
    VL_NONA2,
    VL_NONA3,
    VL_NONA4,
    VL_NONA5,
    VL_NONA6
};

struct VInstr {
    int op = 0;
    int a = 0;
    int b = 0;
    int c = 0;
    std::int64_t s = 0;
    int k = -1;
    int target = -1;
    bool jump = false;
    int a2 = 0;
    int b2 = 0;
    int c2 = 0;
    int k2 = -1;
    int a3 = 0;
    int b3 = 0;
    int c3 = 0;
    int k3 = -1;
    int a4 = 0;
    int b4 = 0;
    int c4 = 0;
    int k4 = -1;
    int a5 = 0;
    int b5 = 0;
    int c5 = 0;
    int k5 = -1;
    int a6 = 0;
    int b6 = 0;
    int c6 = 0;
    int k6 = -1;
    int a7 = 0;
    int b7 = 0;
    int c7 = 0;
    int k7 = -1;
    int a8 = 0;
    int b8 = 0;
    int c8 = 0;
    int k8 = -1;
    int a9 = 0;
    int b9 = 0;
    int c9 = 0;
    int k9 = -1;
};

struct VConst {
    enum T { NIL, BOOL, NUM, STR } t = NIL;
    bool b = false;
    double n = 0.0;
    std::string s;
};

struct VUpval {
    int kind = 0;
    int idx = 0;
};

struct VProto {
    int nparams = 0;
    bool vararg = false;
    int nregs = 0;
    int regBase = 0;
    std::vector<VUpval> upvals;
    std::vector<VConst> ks;
    std::vector<VInstr> code;
    std::vector<int> children;
    bool flattened = false;
    std::vector<std::pair<int, int>> flat;
};

struct VmIR {
    std::deque<VProto> protos;
    int entry = 0;
    std::vector<int> pairOps;
    std::vector<int> pairShapes;
    int pairCount = 0;
    std::vector<int> tripOps;
    std::vector<int> tripShapes;
    int tripCount = 0;
    std::vector<int> quadOps;
    std::vector<int> quadK;
    int quadCount = 0;
    std::vector<int> pentaOps;
    std::vector<int> pentaK;
    int pentaCount = 0;
    std::vector<int> hexaOps;
    std::vector<int> hexaK;
    int hexaCount = 0;
    std::vector<int> septaOps;
    std::vector<int> septaK;
    int septaCount = 0;
    std::vector<int> octaOps;
    std::vector<int> octaK;
    int octaCount = 0;
    std::vector<int> nonaOps;
    std::vector<int> nonaK;
    int nonaCount = 0;
};

inline VFmtClass opFmtClass(int op) {
    switch (op) {
        case VOP_MOVE: case VOP_GETT: case VOP_SETT:
        case VOP_ADD: case VOP_SUB: case VOP_MUL: case VOP_DIV: case VOP_MOD: case VOP_POW:
        case VOP_UNM: case VOP_NOT: case VOP_LEN:
        case VOP_CONCAT: case VOP_SETLIST: case VOP_CALL: case VOP_CALLM:
        case VOP_CONCAT2: case VOP_CONCAT3:
            return VF_R4;
        case VOP_IFEK: case VOP_IFNK: case VOP_GKFT: case VOP_NGKF:
            return VF_ABSK;
        case VOP_FLEQ: case VOP_FLNE: case VOP_FLLT: case VOP_FLLE:
        case VOP_FLGT: case VOP_FLGE:
            return VF_ABS24;
        case VOP_LOADTRUE: case VOP_LOADFALSE: case VOP_GETUPVAL: case VOP_SETUPVAL:
        case VOP_VARARG: case VOP_RET: case VOP_RETM: case VOP_TAILCALL: case VOP_SPILL:
            return VF_R3;
        case VOP_LOADNIL: case VOP_VARARG1: case VOP_CLOSE: case VOP_NEWTABLE: case VOP_DISPATCH:
            return VF_A2;
        case VOP_LOADK: case VOP_GETGLOBAL: case VOP_SETGLOBAL: case VOP_CLOSURE: case VOP_RETK:
            return VF_K2;
        case VOP_GETT_K: case VOP_SETT_K:
        case VOP_ADDK: case VOP_SUBK: case VOP_MULK: case VOP_DIVK: case VOP_MODK: case VOP_POWK:
        case VOP_SELF:
        case VOP_RSUBK: case VOP_RDIVK: case VOP_RPOWK:
        case VOP_IFLTK: case VOP_IFLEK: case VOP_IFGTK: case VOP_IFGEK:
        case VOP_IFKLT: case VOP_IFKLE: case VOP_IFKGT: case VOP_IFKGE:
        case VOP_CONCATK:
            return VF_ABK;
        case VOP_ADDI: case VOP_SUBI: case VOP_MULI: case VOP_DIVI:
        case VOP_LENK:
        case VOP_GETT_I: case VOP_SETT_I:
            return VF_ABS6;
        case VOP_FDIV:
            return VF_R4;
        case VOP_CALL1: case VOP_CALL2: case VOP_CALL3: case VOP_CALL4:
        case VOP_RET1: case VOP_NEWTAB_LIST: case VOP_MOVE2: case VOP_MOVE3:
            return VF_R3;
        case VOP_RET0:
            return VF_A2;
        case VOP_GETTK: case VOP_GETTRK: case VOP_SETTRK:
            return VF_SCA;
        case VOP_LOAD2K:
            return VF_AKK2;
        case VOP_SCALL: case VOP_MCALL: case VOP_MTAIL: case VOP_SCT:
            return VF_SCA;
        case VOP_GCALL: case VOP_GTAIL:
            return VF_GCA;
        case VOP_KRET:
            return VF_ABK;
        case VOP_TSETK:
            return VF_KK;
        case VOP_TGET2: case VOP_KARITH:
        case VOP_TGETC: case VOP_TADDK:
            return VF_GCA;
        case VOP_MVSETK:
            return VF_ABK;
        case VOP_CRET: case VOP_CRTM:
            return VF_R4;
        case VOP_GETGF:
            return VF_KK;
        case VOP_JMP: case VOP_JIFF: case VOP_JIFT: case VOP_FORPREP: case VOP_FORLOOP:
        case VOP_FORPREP1: case VOP_FORLOOP1:
        case VOP_LOADINT:
            return VF_J24;
        case VOP_STATEJMP:
            return VF_J24;
        case VOP_IFEQ: case VOP_IFNE: case VOP_IFLT: case VOP_IFLE: case VOP_IFGT: case VOP_IFGE:
            return VF_ABS24;
        case VOP_TFOR:
            return VF_JCS16;
        default:
            return VF_R4;
    }
}

inline VLayout pickLayout(VFmtClass fc, Rng& rng) {
    switch (fc) {
        case VF_R4: return rng.chance(0.5) ? VL_ABC4 : VL_BAC4;
        case VF_R3: return rng.chance(0.5) ? VL_AB3 : VL_BA3;
        case VF_A2: return VL_A2;
        case VF_K2: return rng.chance(0.5) ? VL_AK3 : VL_KA3;
        case VF_J24: return VL_S24;
        case VF_ABS24: return VL_ABS24;
        case VF_ABK: return VL_ABK5;
        case VF_KK: return VL_KK6;
        case VF_JCS16: return VL_S16C5;
        case VF_SCA: return VL_SCA7;
        case VF_GCA: return VL_SCK7;
        case VF_ABSK: return VL_ABSK7;
        case VF_ABS6: return VL_ABS6;
        case VF_AKK2: return VL_AKK6;
        default: return VL_ABC4;
    }
}

inline int layoutSize(VLayout l) {
    switch (l) {
        case VL_ABC4: return 4;
        case VL_AB3: return 3;
        case VL_A2: return 2;
        case VL_AK3: return 3;
        case VL_S24: return 5;
        case VL_BAC4: return 4;
        case VL_BA3: return 3;
        case VL_KA3: return 3;
        case VL_ABK5: return 5;
        case VL_KK6: return 6;
        case VL_S16C5: return 5;
        case VL_ABS24: return 6;
        case VL_SCA7: return 7;
        case VL_SCK7: return 7;
        case VL_ABSK7: return 7;
        case VL_ABS6: return 6;
        case VL_AKK6: return 6;
        case VL_PAIR_RR: return 7;
        case VL_PAIR_RK: return 8;
        case VL_TRIP_RRR: return 10;
        case VL_TRIP_RRK: return 10;
        case VL_TRIP_KRR: return 10;
        case VL_TRIP_KRK: return 10;
        case VL_QUAD0: return 13;
        case VL_PENTA0: return 16;
        case VL_HEXAN: return 19;
        case VL_SEPTAN: return 22;
        case VL_OCTAN: return 25;
        case VL_NONAN: return 28;
        default: return 4;
    }
}

inline bool isWindowCanon(int op) {
    return (op >= VOP_OCTAN && op <= VOP_NONA6);
}

inline bool isDecoyCanon(int op) {
    if (op >= VOP_DECOY0 && op < VOP_OCTAN) return true;
    return op == VOP_DECOY11;
}

inline bool isJumpOp(int op) {
    return op == VOP_JMP || op == VOP_JIFF || op == VOP_JIFT ||
           op == VOP_FORPREP || op == VOP_FORLOOP || op == VOP_TFOR ||
           op == VOP_FORPREP1 || op == VOP_FORLOOP1 ||
           op == VOP_GKFT || op == VOP_NGKF ||
           op == VOP_IFEK || op == VOP_IFNK ||
           (op >= VOP_IFEQ && op <= VOP_IFGE) ||
           (op >= VOP_FLEQ && op <= VOP_FLGE) ||
           (op >= VOP_IFLTK && op <= VOP_IFKGE);
}

inline bool isTermOp(int op) {
    return op == VOP_RET || op == VOP_TAILCALL || op == VOP_MTAIL ||
           op == VOP_GTAIL || op == VOP_KRET || op == VOP_CRET ||
           op == VOP_SCT || op == VOP_CRTM || op == VOP_RET0 || op == VOP_RET1 ||
           isJumpOp(op);
}

}
}
