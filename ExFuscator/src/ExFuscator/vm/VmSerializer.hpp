/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/vm/VmIsa.hpp"
#include "astra/vm/VmCrypto.hpp"

namespace astra {
namespace vm {

struct VmBuild {
    std::string blob;

    std::string sig;
    std::string licSeal;
    std::string foldView;
    std::string kFoldView;
    std::string kFoldViewG;
    std::vector<int> opId;
    std::vector<int> opLayout;
    std::vector<int> decoyIds;

    std::vector<char> usedCanon = std::vector<char>(256, 0);
    std::uint32_t buildSeed = 0;
    std::uint32_t blobSalt = 0;
    std::uint32_t digest = 0;
    std::uint32_t sc1 = 0, sc2 = 0, sc3 = 0;
    std::uint32_t poolKey = 0;
    int stringsIdx = 0;
    int rotationEvery = 8192;
    int flush = 24;
    int probeEvery = 9;
    bool bLayer = false;
    bool kvm = false;
    bool usesCo = false;
    int totalInstr = 0;
    std::string kblob;
    std::uint32_t kG1 = 0;
    int kSIdx = 1;
    int kPA = 1, kPB = 2, kPC = 3;
    int kPS = 4, kPK = 5;
    int kLay = 0;
    int kW = 5;
    int kSlot = 0;
    std::vector<int> kOpIds;
    std::string ghostBlob;
    int kSIdxG = 1;
    int kLayG = 0;
    int kWG = 5;
    int nsf = 0;
    int veilGate = 512;
    int veilK = 0;

    bool sandboxGlobals = true;

    std::vector<std::string> pinNames;
    std::vector<int> opFreq;
    std::vector<std::pair<int, double>> bootFakes;
    std::vector<int> pairOps;
    std::vector<int> pairShapes;
    std::vector<int> tripOps;
    std::vector<int> tripShapes;
    std::vector<int> quadOps;
    std::vector<int> quadK;
    std::vector<int> pentaOps;
    std::vector<int> pentaK;
    std::vector<int> hexaOps;
    std::vector<int> hexaK;
    std::vector<int> septaOps;
    std::vector<int> septaK;
    std::vector<int> octaOps;
    std::vector<int> octaK;
    std::vector<int> nonaOps;
    std::vector<int> nonaK;
    std::vector<int> usedOps;
    bool hasHexa = false;
};

VmBuild serializeVm(const VmIR& ir, std::uint64_t seed, int rotationEvery, bool bLayer,
                    bool kvm);


std::uint32_t sigFoldForSeed(std::uint64_t seed);

}
}
