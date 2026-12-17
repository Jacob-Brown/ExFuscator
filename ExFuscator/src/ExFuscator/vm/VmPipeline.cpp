/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/vm/VmPipeline.hpp"

#include "astra/vm/VmEmitter.hpp"
#include <chrono>
#include <cstdlib>
#include <cstdio>
#include <unordered_set>

#include "astra/vm/VmSerializer.hpp"
#include "astra/vm/Ed25519.hpp"
#include "astra/vm/EnvLock.hpp"
#include "astra/vm/VmMath.hpp"

namespace astra {
namespace vm {

VmResult runVmPipeline(ast::Chunk& chunk, std::uint64_t seed,
                       const VmOptions& opt, const std::string& watermark) {
    VmResult res;
    res.inputSize = 0;
    const bool timing = std::getenv("EXF_TIME") != nullptr;
    auto tick = [&timing]() -> double {
        if (!timing) return 0;
        return std::chrono::duration<double, std::milli>(
            std::chrono::steady_clock::now().time_since_epoch()).count();
    };
    double t0 = tick();

    pickBuildConsts((std::uint32_t)(((std::uint64_t)seed * 40503ull + 99991ull) %
                                    2147483646ull) + 1u);


    if (std::getenv("EXF_LEGACY_MIXER")) {
        g_bc.lmS = 7u; g_bc.lmOrd = 0u; g_bc.lmMode = 0u; g_bc.mxTail = 0u;
    }


    if (std::getenv("EXF_LEGACY_WIRE")) {
        g_bc.kcb = 830u; g_bc.kcbS = 7u; g_bc.px1 = 911u; g_bc.px2 = 913u;
        g_bc.smx = 707u; g_bc.sbx = 555u; g_bc.kfq = 368251u;
        g_bc.kcs1 = 4711021u; g_bc.kcsS = 97u; g_bc.kcs2 = 613566757u;
        g_bc.als = 404u; g_bc.gk1 = 2654435u; g_bc.gk2 = 131u;
        g_bc.jmA = 97u; g_bc.jmB = 13u; g_bc.jmC = 29u;
    }


    {
        const std::uint32_t mgSeed =
            (std::uint32_t)(((std::uint64_t)seed * 2654435761ull + 0x4D47ULL) %
                            2147483646ull) + 1u;
        planMathGate(mgSeed);
        g_mathGateFold = g_mathGate.on ? g_mathGate.mgv : 0u;
        if (std::getenv("EXF_RUNDBG"))
            std::fprintf(stderr, "DBG mathgate on=%d p=%u mgv=%u\n",
                         (int)g_mathGate.on, g_mathGate.p, g_mathGate.mgv);
    }


    {
        const std::string wmP = wmPlainOf(watermark);
        if (!wmP.empty() && std::getenv("EXF_NOWMSEAL") == nullptr)
            g_wmFold = wmFoldOf(wmP);
        else
            g_wmFold = 0u;
    }


    {
        const bool envOff = std::getenv("EXF_NOENVLOCK") != nullptr ||
                            opt.envLockProfile.empty() ||
                            opt.envLockProfile == "none";
        if (!envOff) {
            buildEnvLockPlan(opt.envLockProfile, opt.execLockSpec);
            g_envProbeFold = g_envLockPlan.evrExpected;
            g_envSumExpected = g_envLockPlan.sumExpected;
        } else {
            g_envLockPlan.on = false;
            g_envLockPlan.entries.clear();
            g_envLockPlan.encoded.clear();
            g_envProbeFold = 0u;
            g_envSumExpected = 0u;
        }
    }

    VmIR ir = compileVmIR(chunk, seed, opt);

    if (std::getenv("EXF_DUMP_IR")) {
        dumpVmIR(ir, std::cerr);
    }
    double t1 = tick();
    runVmPasses(ir, seed, opt);
    if (std::getenv("EXF_DUMP_IR2")) {
        dumpVmIR(ir, std::cerr);
    }
    double t2 = tick();

    for (const VProto& p : ir.protos) {
        res.protos++;
        res.instrs += p.code.size();
        if (p.flattened) res.flattened++;
        const int n = (int)p.code.size();
        if (n > 0) {
            std::vector<char> isTgt((size_t)n + 1, 0);
            for (const VInstr& in : p.code)
                if (in.jump && isJumpOp(in.op) && in.target >= 0 && in.target < n)
                    isTgt[(size_t)in.target] = 1;
            for (const auto& fe : p.flat)
                if (fe.second >= 0 && fe.second < n) isTgt[(size_t)fe.second] = 1;
            for (int pc = 0; pc < n; ++pc) {
                if (isTermOp(p.code[(size_t)pc].op) || isTgt[(size_t)(pc + 1)] ||
                    pc == n - 1)
                    res.blocks++;
            }
        }
    }
    res.pairs = (size_t)ir.pairCount;
    res.trips = (size_t)ir.tripCount;
    res.quads = (size_t)ir.quadCount;
    res.pentas = (size_t)ir.pentaCount;
    res.hexas = (size_t)ir.hexaCount;

    std::vector<FakeProtoPlan> fakePlans;
    if (std::getenv("EXF_NO_FAKE") == nullptr)
        fakePlans = injectFakeProtos(ir, seed);


    if (std::getenv("EXF_NO_SIGN") != nullptr)
        g_sigFold = 0u;
    else
        g_sigFold = sigFoldForSeed(seed);
    VmBuild b = serializeVm(ir, seed, opt.rotationEvery, opt.bLayer, opt.kvm);
    if (std::getenv("EXF_RUNDBG") && !b.sig.empty()) {
        std::fprintf(stderr, "DBG licSeal:");
        for (unsigned char c9 : b.licSeal) std::fprintf(stderr, " %02x", c9);
        std::fprintf(stderr, "\nDBG build sigFold=%u probeFold=%u g_sigFold=%u envBase=%u envSig=%u\n",
                     sigFold64(b.sig), probeFoldConst(), g_sigFold,
                     envFoldOf(), envFoldSig());
    }
    b.totalInstr = (int)res.instrs;
    b.sandboxGlobals = opt.sandboxGlobals;
    for (const FakeProtoPlan& fp : fakePlans) {
        std::pair<int, double> bf(fp.protoId, fp.expected);
        b.bootFakes.push_back(bf);
    }

    {
        std::unordered_set<std::string> seen;
        for (const VProto& p : ir.protos) {
            for (const VInstr& in : p.code) {
                if (in.op != VOP_GETGLOBAL && in.op != VOP_SETGLOBAL &&
                    in.op != VOP_GCALL && in.op != VOP_GTAIL &&
                    in.op != VOP_GETGF)
                    continue;
                if (in.k < 1 || in.k > (int)p.ks.size()) continue;
                const VConst& kc = p.ks[(size_t)in.k - 1];
                if (kc.t != VConst::STR || kc.s.empty()) continue;
                if (seen.insert(kc.s).second) b.pinNames.push_back(kc.s);
            }
        }
    }

    for (const VProto& vp : ir.protos) {
        for (const VConst& vc : vp.ks) {
            if (vc.t == VConst::STR && vc.s == "coroutine") { b.usesCo = true; break; }
        }
        if (b.usesCo) break;
    }
    double t3 = tick();
    std::string out = emitVmOutput(b, seed, watermark);
    double t4 = tick();
    if (timing) {
        std::fprintf(stderr, "TIME codegen=%.1f passes=%.1f serialize=%.1f emit=%.1f total=%.1f\n",
                     t1 - t0, t2 - t1, t3 - t2, t4 - t3, t4 - t0);
    }

    res.output = out;

    res.envProfile = opt.envLockProfile.empty() ? "generic" : opt.envLockProfile;
    if (std::getenv("EXF_NOENVLOCK") == nullptr && res.envProfile != "none")
        res.envEntries = g_envLockPlan.entries.size();
    res.loadStages = g_splitStages > 0 ? g_splitStages : 1;
    res.protosRooted = (int)ir.protos.size();
    res.outputSize = out.size();
    return res;
}

}
}
