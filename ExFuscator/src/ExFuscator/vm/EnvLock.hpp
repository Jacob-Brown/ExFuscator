/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"
#include "astra/vm/VmCrypto.hpp"

#include <cctype>
#include <string>
#include <vector>

namespace astra {
namespace vm {


struct EnvEntry {
    std::string name;
    int tc;
};

inline std::uint32_t djb2x(const std::string& s) {
    std::uint64_t h = 5381;
    for (size_t i = 0; i < s.size(); ++i)
        h = (h * 33ull + (std::uint64_t)(std::uint8_t)s[i]) & 0xFFFFFFFFull;
    return (std::uint32_t)h;
}

inline const std::vector<EnvEntry>& envProfileEntries(const std::string& prof);

namespace envlock_profiles {


inline const std::vector<EnvEntry>& generic() {
    static const std::vector<EnvEntry> v = {
        {"assert", 1}, {"error", 1}, {"pcall", 1}, {"xpcall", 1},
        {"select", 1}, {"type", 1}, {"tostring", 1}, {"tonumber", 1},
        {"ipairs", 1}, {"pairs", 1}, {"next", 1}, {"rawget", 1},
        {"rawset", 1}, {"rawequal", 1}, {"setmetatable", 1},
        {"getmetatable", 1}, {"print", 1}, {"collectgarbage", 1},
        {"string", 2}, {"table", 2}, {"math", 2}, {"coroutine", 2},
        {"os", 2}, {"_G", 2}, {"_VERSION", 4},
    };
    return v;
}


inline const std::vector<EnvEntry>& lua51() {
    static const std::vector<EnvEntry> v = {
        {"assert", 1}, {"error", 1}, {"pcall", 1}, {"xpcall", 1},
        {"select", 1}, {"type", 1}, {"tostring", 1}, {"tonumber", 1},
        {"ipairs", 1}, {"pairs", 1}, {"next", 1}, {"rawget", 1},
        {"rawset", 1}, {"rawequal", 1}, {"setmetatable", 1},
        {"getmetatable", 1}, {"print", 1}, {"collectgarbage", 1},
        {"string", 2}, {"table", 2}, {"math", 2}, {"coroutine", 2},
        {"os", 2}, {"_G", 2}, {"_VERSION", 4},
        {"io", 2}, {"debug", 2}, {"load", 1}, {"loadfile", 1},
        {"loadstring", 1}, {"dofile", 1}, {"require", 1},
        {"unpack", 1}, {"module", 1}, {"gcinfo", 1}, {"newproxy", 1},
    };
    return v;
}


inline const std::vector<EnvEntry>& roblox() {
    static const std::vector<EnvEntry> v = {
        {"assert", 1}, {"error", 1}, {"pcall", 1}, {"xpcall", 1},
        {"select", 1}, {"type", 1}, {"tostring", 1}, {"tonumber", 1},
        {"ipairs", 1}, {"pairs", 1}, {"next", 1}, {"rawget", 1},
        {"rawset", 1}, {"rawequal", 1}, {"setmetatable", 1},
        {"getmetatable", 1}, {"print", 1}, {"collectgarbage", 1},
        {"string", 2}, {"table", 2}, {"math", 2}, {"coroutine", 2},
        {"os", 2}, {"_G", 2}, {"_VERSION", 4},
        {"getfenv", 1}, {"loadstring", 1}, {"typeof", 1},
        {"require", 1}, {"tick", 1}, {"wait", 1}, {"spawn", 1},
        {"delay", 1},
        {"game", 3}, {"workspace", 3},
        {"Enum", 2}, {"Instance", 2}, {"Vector3", 2}, {"Vector2", 2},
        {"Vector3int16", 2}, {"Vector2int16", 2}, {"CFrame", 2},
        {"UDim", 2}, {"UDim2", 2}, {"Color3", 2}, {"Color3uint8", 2},
        {"BrickColor", 2}, {"Ray", 2}, {"Region3", 2},
        {"Region3int16", 2}, {"Rect", 2}, {"Faces", 2}, {"Axes", 2},
        {"TweenInfo", 2}, {"NumberRange", 2}, {"NumberSequence", 2},
        {"NumberSequenceKeypoint", 2}, {"ColorSequence", 2},
        {"ColorSequenceKeypoint", 2}, {"PhysicalProperties", 2},
        {"Random", 2}, {"DateTime", 2}, {"task", 2}, {"utf8", 2},
        {"bit32", 2}, {"buffer", 2},
        {"shared", 0}, {"settings", 0},
    };
    return v;
}


inline const std::vector<EnvEntry>& roblox_lite() {
    static const std::vector<EnvEntry> v = {
        {"assert", 1}, {"error", 1}, {"pcall", 1}, {"xpcall", 1},
        {"select", 1}, {"type", 1}, {"tostring", 1}, {"tonumber", 1},
        {"ipairs", 1}, {"pairs", 1}, {"next", 1}, {"rawget", 1},
        {"rawset", 1}, {"rawequal", 1}, {"setmetatable", 1},
        {"getmetatable", 1}, {"print", 1}, {"collectgarbage", 1},
        {"string", 2}, {"table", 2}, {"math", 2}, {"coroutine", 2},
        {"os", 2}, {"_G", 2}, {"_VERSION", 4},
        {"getfenv", 1}, {"loadstring", 1}, {"typeof", 1},
        {"wait", 1}, {"spawn", 1}, {"delay", 1},
        {"game", 3}, {"workspace", 3},
        {"Enum", 2}, {"Instance", 2}, {"Vector3", 2}, {"Vector2", 2},
        {"CFrame", 2}, {"UDim", 2}, {"UDim2", 2}, {"Color3", 2},
        {"TweenInfo", 2}, {"task", 2}, {"utf8", 2},
    };
    return v;
}

}

inline const std::vector<EnvEntry>& envProfileEntries(const std::string& prof) {
    if (prof == "lua51") return envlock_profiles::lua51();
    if (prof == "roblox") return envlock_profiles::roblox();
    if (prof == "roblox-lite" || prof == "robloxlite")
        return envlock_profiles::roblox_lite();
    return envlock_profiles::generic();
}

struct EnvLockPlan {
    bool on = false;
    std::string profile;
    std::vector<EnvEntry> entries;
    std::string encoded;
    std::uint32_t evrExpected = 0;
    std::uint64_t sumExpected = 0;
};

inline EnvLockPlan g_envLockPlan;


inline bool appendExecLockEntries(const std::string& spec,
                                  std::vector<EnvEntry>& entries,
                                  std::string& err) {
    size_t pos = 0;
    while (pos <= spec.size()) {
        size_t comma = spec.find(',', pos);
        std::string item = spec.substr(pos, comma == std::string::npos
                                                ? std::string::npos
                                                : comma - pos);

        size_t a = 0, b = item.size();
        while (a < b && (item[a] == ' ' || item[a] == '\t')) ++a;
        while (b > a && (item[b - 1] == ' ' || item[b - 1] == '\t')) --b;
        item = item.substr(a, b - a);
        if (!item.empty()) {
            int tc = 1;
            size_t colon = item.rfind(':');
            if (colon != std::string::npos) {
                std::string kind = item.substr(colon + 1);
                std::string nm = item.substr(0, colon);
                for (char& c : kind) c = (char)tolower((unsigned char)c);
                if (kind == "func" || kind == "function") tc = 1;
                else if (kind == "table") tc = 2;
                else if (kind == "any") tc = 0;
                else if (kind == "absent") tc = 8;
                else {
                    err = "bad execlock kind '" + kind + "'";
                    return false;
                }
                item = nm;
            }
            bool nameOk = !item.empty();
            for (char c : item) {
                if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                      (c >= '0' && c <= '9') || c == '_'))
                    nameOk = false;
            }
            if (!nameOk) {
                err = "bad execlock API name '" + item + "'";
                return false;
            }
            entries.push_back({item, tc});
        }
        if (comma == std::string::npos) break;
        pos = comma + 1;
    }
    return true;
}


inline void buildEnvLockPlan(const std::string& profile,
                             const std::string& execSpec) {
    EnvLockPlan plan;
    plan.on = true;
    plan.profile = profile;
    plan.entries = envProfileEntries(profile);
    std::string err;
    if (!execSpec.empty() &&
        !appendExecLockEntries(execSpec, plan.entries, err)) {


        plan.entries.clear();
        plan.entries.push_back({"__exf_execlock_invalid__", 8});
        plan.entries.push_back({"__exf_execlock_invalid__", 1});
    }
    std::uint32_t evr = g_bc.envC;
    std::uint64_t sum = 0;
    for (size_t i = 0; i < plan.entries.size(); ++i) {
        const EnvEntry& e = plan.entries[(size_t)i];
        const std::uint32_t nIdx = djb2x(e.name);
        const std::uint32_t tEff = (e.tc == 0) ? 0u : (std::uint32_t)e.tc;
        const std::uint32_t cOk =
            mixIdx(mixIdx(g_bc.envA, nIdx), tEff);
        sum += cOk;
        evr = mixIdx(evr, cOk);
        if (std::getenv("EXF_ENVDBG"))
            std::fprintf(stderr, "ENVDBG b %zu %s tcv=%d c=%u nIdx=%u\n",
                         i + 1, e.name.c_str(), e.tc, cOk, nIdx);
    }
    plan.evrExpected = evr;
    plan.sumExpected = sum;
    std::string plain;
    for (const EnvEntry& e : plan.entries) {
        plain += e.name;
        plain += (char)('0' + e.tc);
        plain += '\n';
    }
    plan.encoded.resize(plain.size());
    for (size_t i = 0; i < plain.size(); ++i) {
        const std::uint32_t kb =
            (g_bc.envXk >> (8u * (std::uint32_t)(i % 4))) & 0xFFu;
        plan.encoded[i] = (char)((std::uint8_t)plain[i] ^ (std::uint8_t)kb);
    }
    g_envLockPlan = plan;
}

}
}
