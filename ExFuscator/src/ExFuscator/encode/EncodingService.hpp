/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include <cstddef>
#include <cstdint>
#include <string>

namespace astra {
namespace enc {

enum class Level { Off, Medium, High };

bool levelFromName(const std::string& s, Level& out);

Level autoLevelForLines(size_t lines);

const char* levelName(Level lv);


std::string compress(const std::string& raw, Level lv);

std::string decompress(const std::string& packed);

size_t countLines(const std::string& source);

}
}
