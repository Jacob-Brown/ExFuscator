# This file is a part of ExFuscator by kYro
# >> https://github.com/neosnappp/ExFuscator/ <<

cmake_minimum_required(VERSION 3.12)
project(Exfuscator CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

if(NOT CMAKE_BUILD_TYPE)
    set(CMAKE_BUILD_TYPE Release)
endif()

add_executable(exfuscator
    src/Main.cpp
    src/astra/Config.cpp
    src/astra/cff/CfgFlow.cpp
    src/astra/core/Obfuscator.cpp
    src/astra/emitter/Emitter.cpp
    src/astra/lexer/Lexer.cpp
    src/astra/parser/Parser.cpp
    src/astra/passes/DeadCodePass.cpp
    src/astra/passes/MaskPass.cpp
    src/astra/passes/NumberEncodePass.cpp
    src/astra/passes/OpaquePass.cpp
    src/astra/passes/ProxyPass.cpp
    src/astra/passes/RenamePass.cpp
    src/astra/passes/StringEncryptPass.cpp
    src/astra/vm/Ed25519.cpp
    src/astra/vm/VmCodegen.cpp
    src/astra/vm/VmEmitter.cpp
    src/astra/vm/VmPack.cpp
    src/astra/vm/VmPasses.cpp
    src/astra/vm/VmPipeline.cpp
    src/astra/vm/VmSerializer.cpp
)

target_include_directories(exfuscator PRIVATE src)

if(MSVC)
    target_compile_options(exfuscator PRIVATE /O2 /EHsc)
else()
    target_compile_options(exfuscator PRIVATE -O2 -Wall -Wextra)
endif()
