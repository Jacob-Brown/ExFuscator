/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"
#include "astra/parser/Ast.hpp"
#include "astra/vm/VmCodegen.hpp"

namespace astra {
namespace vm {

struct VmResult {
    std::string output;
    size_t inputSize = 0;
    size_t outputSize = 0;
    size_t protos = 0;
    size_t instrs = 0;
    size_t flattened = 0;
    size_t fused = 0;
    size_t opaque = 0;
    size_t pairs = 0;
    size_t trips = 0;
    size_t quads = 0;
    size_t pentas = 0;
    size_t hexas = 0;
    size_t blocks = 0;

    std::string envProfile;
    size_t envEntries = 0;
    int loadStages = 0;
    int protosRooted = 0;
};

VmResult runVmPipeline(ast::Chunk& chunk, std::uint64_t seed,
                       const VmOptions& opt, const std::string& watermark);

}
}
