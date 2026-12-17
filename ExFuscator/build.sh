#!/usr/bin/env bash
# This file is a part of ExFuscator by kYro
# >> https://github.com/neosnappp/ExFuscator/ <<

set -e
cd "$(dirname "$0")"

SRC=$(find src -name '*.cpp' | sort)
CXX=${CXX:-g++}

$CXX -std=c++17 -O3 -flto -Wall -Wextra -Isrc $SRC -o exfuscator
echo "build ok -> ./exfuscator"
