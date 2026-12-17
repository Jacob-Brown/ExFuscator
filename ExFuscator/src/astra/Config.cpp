/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/Config.hpp"

#include <fstream>
#include <cstdlib>

namespace astra {

namespace {

std::string trimCopy(const std::string& s) {
    size_t a = 0, b = s.size();
    while (a < b && (s[a] == ' ' || s[a] == '\t' || s[a] == '\r')) ++a;
    while (b > a && (s[b - 1] == ' ' || s[b - 1] == '\t' || s[b - 1] == '\r')) --b;
    return s.substr(a, b - a);
}

bool parseBool(const std::string& v, bool dflt) {
    std::string t = trimCopy(v);
    if (t == "1" || t == "true" || t == "yes" || t == "on") return true;
    if (t == "0" || t == "false" || t == "no" || t == "off") return false;
    return dflt;
}

}

void Config::applyConfigFile(const std::string& path, bool& ok) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "error: cannot open config file: " << path << "\n";
        ok = false;
        return;
    }
    std::string line;
    while (std::getline(in, line)) {
        size_t hash = line.find('#');
        if (hash != std::string::npos) line = line.substr(0, hash);
        size_t eq = line.find('=');
        if (eq == std::string::npos) {
            std::string t = trimCopy(line);
            if (!t.empty()) {
                std::cerr << "error: bad config line (expected key=value): " << line << "\n";
                ok = false;
                return;
            }
            continue;
        }
        std::string key = trimCopy(line.substr(0, eq));
        std::string val = trimCopy(line.substr(eq + 1));
        if (key == "preset") preset = val;
        else if (key == "output") outputFile = val;
        else if (key == "seed") { seed = std::strtoull(val.c_str(), nullptr, 10); seedSet = true; }
        else if (key == "strings") encryptStrings = parseBool(val, encryptStrings);
        else if (key == "numbers") encodeNumbers = parseBool(val, encodeNumbers);
        else if (key == "rename") renameLocals = parseBool(val, renameLocals);
        else if (key == "rename-globals") renameGlobals = parseBool(val, renameGlobals);
        else if (key == "deadcode") injectDeadCode = parseBool(val, injectDeadCode);
        else if (key == "flatten") flattenControlFlow = parseBool(val, flattenControlFlow);
        else if (key == "proxies") useProxies = parseBool(val, useProxies);
        else if (key == "opaque") opaqueWrap = parseBool(val, opaqueWrap);
        else if (key == "dfm") dataMask = parseBool(val, dataMask);
        else if (key == "watermark") watermark = parseBool(val, watermark);
        else if (key == "watermark-text") watermarkText = val;
        else if (key == "globals-real") sandboxGlobals = parseBool(val, sandboxGlobals);
        else if (key == "envlock") envLockProfile = val;
        else if (key == "execlock") execLockSpec = val;
        else if (key == "compression") compression = val;
        else if (key == "report") reportFile = val;
        else if (key == "quiet") quiet = parseBool(val, quiet);
        else if (key == "deadcode-chance") deadCodeChance = std::atof(val.c_str());
        else if (key == "proxy-chance") proxyChance = std::atof(val.c_str());
        else if (key == "opaque-chance") opaqueChance = std::atof(val.c_str());
        else if (key == "cff-level") cffLevel = std::atoi(val.c_str());
        else if (key == "auto-cff") autoCff = parseBool(val, true) ? 1 : 0;
        else {
            std::cerr << "error: unknown config key '" << key << "'\n";
            ok = false;
            return;
        }
    }
    configUsed = path;
}

Config Config::fromArgs(int argc, char** argv, bool& ok) {
    Config c;
    ok = true;
    std::string configFile;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--preset" && i + 1 < argc) c.preset = argv[++i];
        else if (a == "--config" && i + 1 < argc) configFile = argv[++i];
    }
    c.applyPreset();
    if (!configFile.empty()) {
        c.applyConfigFile(configFile, ok);
        if (!ok) return c;
    }

    std::vector<std::string> pos;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&](const char* what) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "error: missing value for " << what << "\n";
                ok = false;
                return "";
            }
            return argv[++i];
        };

        if (a == "-h" || a == "--help") { c.showHelp = true; return c; }
        else if (a == "--preset") { if (i + 1 < argc) ++i; continue; }
        else if (a == "--config") { if (i + 1 < argc) ++i; continue; }
        else if (a == "--report") c.reportFile = next("--report");
        else if (a == "-q" || a == "--quiet") c.quiet = true;
        else if (a == "-o" || a == "--output") c.outputFile = next("--output");
        else if (a == "--seed") {
            c.seed = std::strtoull(next("--seed").c_str(), nullptr, 10);
            c.seedSet = true;
        }
        else if (a == "--no-strings") c.encryptStrings = false;
        else if (a == "--no-numbers") c.encodeNumbers = false;
        else if (a == "--no-rename") c.renameLocals = false;
        else if (a == "--no-deadcode") c.injectDeadCode = false;
        else if (a == "--no-flatten") c.flattenControlFlow = false;
        else if (a == "--no-proxies") c.useProxies = false;
        else if (a == "--no-opaque") c.opaqueWrap = false;
        else if (a == "--no-dfm") c.dataMask = false;
        else if (a == "--auto-cff") c.autoCff = 1;
        else if (a == "--no-auto-cff") c.autoCff = 0;
        else if (a == "--no-watermark") c.watermark = false;
        else if (a == "--rename-globals") c.renameGlobals = true;
        else if (a == "--vm") c.useVm = true;
        else if (a == "--globals-real") c.sandboxGlobals = false;
        else if (a == "--envlock") {
            std::string v = next("--envlock");
            if (v == "generic" || v == "lua51" || v == "roblox" ||
                v == "roblox-lite" || v == "robloxlite" || v == "none") {
                c.envLockProfile = v;
            } else {
                std::cerr << "error: --envlock expects generic | lua51 | roblox | roblox-lite | none\n";
                ok = false;
            }
        }
        else if (a == "--execlock") c.execLockSpec = next("--execlock");
        else if (a == "--watermark") c.watermarkText = next("--watermark");
        else if (a == "--compression") {
            std::string v = next("--compression");
            if (v == "auto" || v == "off" || v == "medium" || v == "high") {
                c.compression = v;
            } else {
                std::cerr << "error: --compression expects auto | off | medium | high\n";
                ok = false;
            }
        }
        else if (a.rfind("-", 0) == 0) {
            std::cerr << "error: unknown option '" << a << "'\n";
            ok = false;
        }
        else pos.push_back(a);
    }

    if (!ok) return c;
    if (pos.empty() && !c.showHelp) {
        std::cerr << "error: no input file\n";
        ok = false;
        return c;
    }
    if (!pos.empty()) c.inputFile = pos[0];

    return c;
}

void Config::applyPreset() {
    if (preset == "light") {
        dataMask = false;
        renameLocals = true;
        renameGlobals = false;
        encryptStrings = false;
        encodeNumbers = false;
        injectDeadCode = false;
        flattenControlFlow = false;
        useProxies = false;
        opaqueWrap = false;
        useVm = true;
    } else if (preset == "medium") {
        renameLocals = true;
        renameGlobals = false;
        encryptStrings = true;
        encodeNumbers = true;
        injectDeadCode = false;
        flattenControlFlow = true;
        useProxies = true;
        proxyChance = 0.5;
        opaqueWrap = true;
        opaqueChance = 0.08;
        useVm = true;
    } else if (preset == "maximum") {
        renameLocals = true;
        renameGlobals = true;
        encryptStrings = true;
        encodeNumbers = true;
        injectDeadCode = true;
        deadCodeChance = 0.28;
        flattenControlFlow = true;
        useProxies = true;
        proxyChance = 0.85;
        opaqueWrap = true;
        opaqueChance = 0.30;
        useVm = true;
    } else {
        std::cerr << "error: unknown preset '" << preset
                  << "' (use light | medium | maximum)\n";
        std::exit(1);
    }
}

}
