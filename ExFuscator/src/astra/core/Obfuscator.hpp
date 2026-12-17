/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Config.hpp"
#include "astra/passes/Pass.hpp"

namespace astra {

struct ObfuscatorResult {
    std::string output;
    passes::Stats stats;
    size_t inputSize = 0;
    size_t outputSize = 0;
    std::string compressionLevel = "off";
    bool compressionAuto = true;
    size_t inputLines = 0;
    double buildMs = 0.0;

    std::string envProfile;
    size_t envEntries = 0;
    int loadStages = 0;
    int protosRooted = 0;
};

class Obfuscator {
public:
    explicit Obfuscator(const Config& cfg);

    ObfuscatorResult run();

private:
    Config cfg_;

    std::string buildPrologue(const passes::PassContext& ctx) const;
    std::string buildWatermark() const;
};

}
