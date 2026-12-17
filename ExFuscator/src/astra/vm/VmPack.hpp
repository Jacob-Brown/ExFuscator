/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"
#include "astra/Random.hpp"

namespace astra {
namespace vm {

std::string azPack(const std::string& raw);
std::string azUnpack(const std::string& packed);


std::string huffPack(const std::string& raw, std::uint32_t blockSize,
                     std::uint32_t frame = 0);
std::string huffUnpack(const std::string& packed);

std::string b85Alphabet(std::uint32_t buildSeed);

std::string b85Encode(const std::string& in, const std::string& alpha);

}
}
