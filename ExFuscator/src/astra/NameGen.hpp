/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#pragma once

#include "astra/Common.hpp"

namespace astra {

class NameGen {
public:


    explicit NameGen(std::unordered_set<std::string> avoid = {},
                     const std::string& pool = "")
        : avoid_(std::move(avoid)), index_(0) {
        if (pool.empty()) {
            pool_ = "abcdefghijklmnopqrstuvwxyz";
            first_ = pool_;
        } else {
            pool_ = pool;
            for (char c : pool)
                if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_')
                    first_.push_back(c);
            if (first_.empty()) first_ = pool_;
        }
    }

    void reserve(const std::string& name) { avoid_.insert(name); }

    void reserveMany(const std::unordered_set<std::string>& names) {
        for (const auto& n : names) avoid_.insert(n);
    }

    std::string next() {
        for (;;) {
            std::string cand = make(index_++);
            if (avoid_.count(cand)) continue;
            if (isReserved(cand)) continue;
            avoid_.insert(cand);
            return cand;
        }
    }

private:

    static bool isReserved(const std::string& s) {
        static const std::unordered_set<std::string> kw = {
            "and", "break", "do", "else", "elseif", "end", "false",
            "for", "function", "goto", "if", "in", "local", "nil",
            "not", "or", "repeat", "return", "then", "true", "until",
            "while", "continue", "self"
        };
        return kw.count(s) != 0;
    }

    std::string make(std::uint64_t i) {


        const size_t f = first_.size(), p = pool_.size();
        std::uint64_t v = i + 1;
        std::uint64_t cum = 0, block = f, pw = 1;
        size_t L = 1;
        while (v > cum + block) {
            cum += block;
            ++L;
            pw *= p;
            if (pw > (std::uint64_t)1 << 60) break;
            block = f * pw;
        }
        std::uint64_t off = v - cum - 1;
        std::string s;
        s.push_back(first_[(size_t)(off / pw)]);
        std::uint64_t rem = off % pw;
        for (std::uint64_t k = L - 1; k-- > 0;)
            s.push_back(pool_[(size_t)((rem / pw_pow(p, k)) % p)]);
        return s;
    }

    static std::uint64_t pw_pow(std::uint64_t p, std::uint64_t k) {
        std::uint64_t r = 1;
        while (k-- > 0) r *= p;
        return r;
    }

    std::unordered_set<std::string> avoid_;
    std::uint64_t index_;
    std::string pool_;
    std::string first_;
};

}
