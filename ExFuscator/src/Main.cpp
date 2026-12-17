/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/Config.hpp"
#include "astra/core/Obfuscator.hpp"
#include "astra/Diagnostic.hpp"

#include <chrono>
#include <fstream>
#include <sstream>
#include <iomanip>

namespace {

void writeReport(const astra::Config& cfg, const astra::ObfuscatorResult& r) {
    std::ostringstream j;
    j << std::fixed << std::setprecision(2);
    j << "{\n";
    j << "  \"version\": \"" << astra::kVersion << "\",\n";
    j << "  \"input\": \"" << cfg.inputFile << "\",\n";
    j << "  \"output\": \"" << cfg.outputFile << "\",\n";
    j << "  \"preset\": \"" << cfg.preset << "\",\n";
    j << "  \"seed\": " << cfg.seed << ",\n";
    if (!cfg.configUsed.empty())
        j << "  \"config\": \"" << cfg.configUsed << "\",\n";
    j << "  \"input_size\": " << r.inputSize << ",\n";
    j << "  \"output_size\": " << r.outputSize << ",\n";
    double delta = r.inputSize > 0
        ? 100.0 * ((double)r.outputSize - (double)r.inputSize) / (double)r.inputSize
        : 0.0;
    j << "  \"size_delta_pct\": " << delta << ",\n";
    j << "  \"build_ms\": " << r.buildMs << ",\n";
    j << "  \"compression\": \"" << r.compressionLevel
      << (r.compressionAuto ? " (auto)" : "") << "\",\n";
    const astra::passes::Stats& s = r.stats;
    j << "  \"transforms\": {\n";
    j << "    \"locals_renamed\": " << s.localsRenamed << ",\n";
    j << "    \"globals_renamed\": " << s.globalsRenamed << ",\n";
    j << "    \"strings_encrypted\": " << s.stringsEncrypted << ",\n";
    j << "    \"numbers_encoded\": " << s.numbersEncoded << ",\n";
    j << "    \"masked_locals\": " << s.maskedLocals << ",\n";
    j << "    \"dead_blocks\": " << s.deadBlocks << ",\n";
    j << "    \"flatten_blocks\": " << s.flattenBlocks << ",\n";
    j << "    \"cfg_regions\": " << s.cfgRegions << ",\n";
    j << "    \"cfg_states\": " << s.cfgStates << ",\n";
    j << "    \"cfg_bogus_edges\": " << s.cfgBogus << ",\n";
    j << "    \"call_proxies\": " << s.proxies << ",\n";
    j << "    \"opaque_wraps\": " << s.opaqueWraps << "\n";
    j << "  },\n";
    j << "  \"vm\": {\n";
    j << "    \"protos\": " << s.vmProtos << ",\n";
    j << "    \"instructions\": " << s.vmInstrs << ",\n";
    j << "    \"fused\": " << s.vmFused << ",\n";
    j << "    \"superoperator_pairs\": " << s.vmPairs << ",\n";
    j << "    \"superoperator_triples\": " << s.vmTrips << ",\n"
       << "    \"superoperator_quads\": " << s.vmQuads << ",\n"
       << "    \"superoperator_pentas\": " << s.vmPentas << ",\n"
       << "    \"superoperator_hexas\": " << s.vmHexas << ",\n";
    j << "    \"decode_blocks\": " << s.vmBlocks << "\n";
    j << "  },\n";
    // v4.18: key-surface / load-architecture report
    j << "  \"protection\": {\n"
      << "    \"env_lock_profile\": \"" << (r.envProfile.empty() ? std::string("generic") : r.envProfile) << "\",\n"
      << "    \"env_lock_entries\": " << r.envEntries << ",\n"
      << "    \"load_stages\": " << r.loadStages << ",\n"
      << "    \"chacha_rooted_protos\": " << r.protosRooted << "\n"
      << "  }\n";
    j << "}\n";
    std::ofstream out(cfg.reportFile, std::ios::binary);
    out << j.str();
}

void printHelp() {
    std::cout <<
        "Exfuscator v" << astra::kVersion << " - Luau obfuscator\n"
        "\n"
        "usage:\n"
        "  exfuscator <input.lua> [options]\n"
        "\n"
        "options:\n"
        "  -o, --output <file>      output path (default: out.lua)\n"
        "      --preset <name>      light | medium (default) | maximum\n"
        "      --config <file>      key=value config file (CLI flags override)\n"
        "      --report <file>      write a JSON build report (CI-friendly)\n"
        "      --seed <n>           deterministic seed (reproducible builds)\n"
        "      --no-strings         disable string encryption\n"
        "      --no-numbers         disable number encoding\n"
        "      --no-rename          disable identifier renaming\n"
        "      --no-deadcode        disable dead code injection\n"
        "      --no-flatten         disable CFG control-flow transformation\n"
        "      --no-proxies         disable call proxy indirection\n"
        "      --no-opaque          disable opaque predicate wrapping (v0.2)\n"
        "      --no-dfm             disable data-flow masking\n"
        "      --auto-cff           strong control-flow flattening (v4.19):\n"
        "                           arithmetic state folds, split guard-state\n"
        "                           invariant, double-cover opaque edges\n"
        "      --no-auto-cff        disable control-flow flattening entirely\n"
        "                           (default: auto-cff ON wherever the preset\n"
        "                           enables CFF)\n"
        "      --rename-globals     also rename globals (advanced)\n"
        "      --watermark <text>   embed an integrity-sealed owner mark\n"
        "      --compression <lv>   off | medium | high | auto (default)\n"
        "                           auto picks by input line count:\n"
        "                           0-6500 off, 6501-10000 medium, else high\n"
        "      --globals-real       payload global writes also land in the\n"
        "                           host environment (default: writes stay in\n"
        "                           the instance-private sandbox)\n"
        "      --envlock <profile>  environment fingerprint lock (v4.17):\n"
        "                           generic | lua51 | roblox | roblox-lite | none\n"
        "                           (default generic). The payload key surface\n"
        "                           folds a host-global probe: a tampered or\n"
        "                           foreign environment silently decoys and\n"
        "                           every payload key desyncs. roblox is the\n"
        "                           strictest 68-probe fingerprint; roblox-lite\n"
        "                           (v4.20.2) keeps the executor flavor but only\n"
        "                           probes what every shipping executor has -\n"
        "                           recommended for executor distribution.\n"
        "      --execlock <list>    executor lock (v4.17): require dedicated\n"
        "                           APIs, comma-separated Name[:kind], kind in\n"
        "                           func|table|any|absent (default func).\n"
        "                           Missing APIs silently decoy and desync the\n"
        "                           key surface.\n"
        "  -q, --quiet              no console output\n"
        "  -h, --help               this help\n"
        "\n"
        "presets:\n"
        "  light    rename locals + minify + ExVM virtualization (fast)\n"
        "  medium   + strings/numbers + flattening + proxies + opaque\n"
        "           + ExVM register VM (custom encrypted bytecode)\n"
        "  maximum  + global renaming + heavy dead code + aggressive\n"
        "           flattening, opaque wrapping and VM intensity\n";
}

}

int main(int argc, char** argv) {
    using namespace astra;

    bool ok = true;
    Config cfg = Config::fromArgs(argc, argv, ok);
    if (!ok) {
        std::cerr << "run with --help for usage\n";
        return 1;
    }
    if (cfg.showHelp) {
        printHelp();
        return 0;
    }

    try {
        Obfuscator ob(cfg);
        ObfuscatorResult r = ob.run();

        std::ofstream out(cfg.outputFile, std::ios::binary);
        if (!out) {
            std::cerr << "error: cannot write output file: " << cfg.outputFile << "\n";
            return 1;
        }
        out << r.output;

        if (!cfg.quiet) {
            std::cout << "Exfuscator v" << kVersion << " - done\n";
            std::cout << "  input      : " << cfg.inputFile
                      << " (" << r.inputSize << " bytes)\n";
            std::cout << "  output     : " << cfg.outputFile
                      << " (" << r.outputSize << " bytes)\n";
            std::cout << "  seed       : " << cfg.seed << "\n";
            std::cout << "  transforms :\n";
            if (cfg.renameLocals || cfg.renameGlobals)
                std::cout << "    renamed locals   : " << r.stats.localsRenamed << "\n";
            if (cfg.renameGlobals)
                std::cout << "    renamed globals  : " << r.stats.globalsRenamed << "\n";
            if (cfg.encryptStrings)
                std::cout << "    strings encrypted: " << r.stats.stringsEncrypted << "\n";
            if (cfg.encodeNumbers)
                std::cout << "    numbers encoded  : " << r.stats.numbersEncoded << "\n";
            if (cfg.dataMask)
                std::cout << "    masked locals    : " << r.stats.maskedLocals << "\n";
            if (cfg.injectDeadCode)
                std::cout << "    dead blocks      : " << r.stats.deadBlocks << "\n";
            if (cfg.flattenControlFlow) {
                std::cout << "    cfg regions      : " << r.stats.cfgRegions << "\n";
                std::cout << "    cfg states       : " << r.stats.cfgStates << "\n";
                std::cout << "    cfg bogus edges  : " << r.stats.cfgBogus << "\n";
            }
            if (cfg.useProxies && cfg.renameLocals)
                std::cout << "    call proxies     : " << r.stats.proxies << "\n";
            if (cfg.opaqueWrap && cfg.renameLocals)
                std::cout << "    opaque wraps     : " << r.stats.opaqueWraps << "\n";
            if (cfg.useVm) {
                std::cout << "    vm protos        : " << r.stats.vmProtos << "\n";
                std::cout << "    vm instructions  : " << r.stats.vmInstrs << "\n";
                std::cout << "    fused pairs      : " << r.stats.vmFused << "\n";

                std::cout << "    compression      : " << r.compressionLevel;
                if (r.compressionAuto)
                    std::cout << " (auto, " << r.inputLines << " lines)";
                else
                    std::cout << " (flag)";
                std::cout << "\n";
            }
            if (!cfg.watermarkText.empty() && cfg.watermark)
                std::cout << "    watermark        : sealed\n";
            if (r.loadStages)
                std::cout << "    load stages      : " << r.loadStages << "\n";
            if (!r.envProfile.empty() && r.envProfile != "none")
                std::cout << "    env lock         : " << r.envProfile
                          << " (" << r.envEntries << " probes)\n";
            if (r.protosRooted)
                std::cout << "    chacha-root protos: " << r.protosRooted << "\n";
        }
        if (!cfg.reportFile.empty())
            writeReport(cfg, r);
        return 0;
    } catch (const AstraError& e) {
        std::cerr << e.pretty(cfg.inputFile) << "\n";
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "internal error: " << e.what() << "\n";
        return 1;
    }
}
