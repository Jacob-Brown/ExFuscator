/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"
#include "astra/parser/Ast.hpp"
#include "astra/vm/VmIsa.hpp"
#include "astra/vm/VmCrypto.hpp"

namespace astra {
namespace vm {

struct VmOptions {
    double opaqueChance = 0.0;
    double flattenChance = 0.0;
    double fuseChance = 0.0;
    double branchChance = 0.0;
    double decoyChance = 0.0;
    double ghostChance = 0.0;
    double arithChance = 0.0;
    bool shuffleBlocks = false;
    int regBaseMax = 0;
    int rotationEvery = 8192;
    bool bLayer = false;
    bool kvm = true;
    double pairChance = 1.0;

    bool sandboxGlobals = true;


    std::string envLockProfile = "generic";
    std::string execLockSpec;
};

VmIR compileVmIR(ast::Chunk& chunk, std::uint64_t seed, const VmOptions& opt);

void runVmPasses(VmIR& ir, std::uint64_t seed, const VmOptions& opt);

struct FakeProtoPlan {
    int protoId = 0;
    double expected = 0.0;
};

std::vector<FakeProtoPlan> injectFakeProtos(VmIR& ir, std::uint64_t seed);

void dumpVmIR(const VmIR& ir, std::ostream& os);

}
}
