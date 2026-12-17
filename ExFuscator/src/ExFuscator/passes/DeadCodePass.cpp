/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/passes/Pass.hpp"

namespace astra {
namespace passes {

namespace {

class Injector {
public:
    explicit Injector(PassContext& ctx) : ctx_(ctx) {}

    void run(ast::Block* root) {
        block(root);
    }

private:
    PassContext& ctx_;

    ast::Expr* junkValue(int depth = 0) {
        int form = (int)ctx_.rng.range(depth >= 1 ? 4 : 6);
        if (form == 0)
            return ctx_.num(ctx_.rng.irange(-999999, 999999));
        if (form == 1) {
            std::string junk;
            int len = 3 + (int)ctx_.rng.range(18);
            for (int k = 0; k < len; ++k)
                junk += (char)ctx_.rng.byte();
            return ctx_.str(junk);
        }
        if (form == 2) {
            ast::Expr* t = ctx_.ex(ast::EK::Table);
            int n = 1 + (int)ctx_.rng.range(4);
            for (int i = 0; i < n; ++i) {
                ast::TableField f;
                f.value = junkValue(depth + 1);
                t->fields.push_back(f);
            }
            return t;
        }
        if (form == 3) {
            ast::Expr* bin = ctx_.ex(ast::EK::Bin);
            bin->op = ctx_.rng.chance(0.5) ? ast::SO::Add : ast::SO::Mul;
            bin->a = ctx_.num(ctx_.rng.irange(-99999, 99999));
            bin->b = ctx_.num(ctx_.rng.irange(-99999, 99999));
            return bin;
        }
        if (form == 4) {
            ast::Expr* bin = ctx_.ex(ast::EK::Bin);
            bin->op = ast::SO::Concat;
            bin->a = junkValue(depth + 1);
            bin->b = junkValue(depth + 1);
            return bin;
        }
        ast::Expr* fn = ctx_.ex(ast::EK::Func);
        fn->fn = ctx_.fn();
        fn->fn->params.push_back(ctx_.gen.next());
        ast::Stmt* ret = ctx_.st(ast::Stmt::K::Return);
        ret->exprs.push_back(ctx_.num(ctx_.rng.irange(-9999, 9999)));
        fn->fn->body->stats.push_back(ret);
        return fn;
    }

    ast::Expr* falseCond() {
        int form = (int)ctx_.rng.range(5);
        ast::Expr* cond = ctx_.ex(ast::EK::Bin);
        if (form == 0) {
            std::int64_t a = ctx_.rng.irange(1000, 999999);
            std::int64_t b = ctx_.rng.irange(1000, 999999);
            while (a == b) b = ctx_.rng.irange(1000, 999999);
            cond->op = ast::SO::Eq;
            cond->a = ctx_.num(a);
            cond->b = ctx_.num(b);
        } else if (form == 1) {
            std::int64_t a = ctx_.rng.irange(1000, 999999);
            std::int64_t b = ctx_.rng.irange(1000, 999999);
            cond->op = ast::SO::Gt;
            cond->a = ctx_.num(std::min(a, b));
            cond->b = ctx_.num(std::max(a, b));
        } else if (form == 2) {
            std::int64_t a = ctx_.rng.irange(1000, 999999);
            std::int64_t b = ctx_.rng.irange(1000, 999999);
            cond->op = ast::SO::Lt;
            cond->a = ctx_.num(std::max(a, b));
            cond->b = ctx_.num(std::min(a, b));
        } else if (form == 3) {
            std::int64_t a = ctx_.rng.irange(1000, 999999);
            cond->op = ast::SO::Ne;
            cond->a = ctx_.num(a);
            cond->b = ctx_.num(a);
        } else {
            std::string s1, s2;
            int l1 = 2 + (int)ctx_.rng.range(8);
            int l2 = 2 + (int)ctx_.rng.range(8);
            for (int k = 0; k < l1; ++k) s1 += (char)(97 + ctx_.rng.range(26));
            for (int k = 0; k < l2; ++k) s2 += (char)(97 + ctx_.rng.range(26));
            while (s1 == s2) s2 += (char)(97 + ctx_.rng.range(26));
            cond->op = ast::SO::Eq;
            cond->a = ctx_.str(s1);
            cond->b = ctx_.str(s2);
        }
        return cond;
    }

    ast::Stmt* makeJunkBranch() {
        ast::Stmt* junkIf = ctx_.st(ast::Stmt::K::If);
        ast::IfClause c;
        c.cond = falseCond();
        c.body = ctx_.blk();

        int junkCount = 1 + (int)ctx_.rng.range(4);
        for (int i = 0; i < junkCount; ++i) {
            ast::Stmt* loc = ctx_.st(ast::Stmt::K::Local);
            loc->names.push_back(ctx_.gen.next());
            loc->exprs.push_back(junkValue());
            c.body->stats.push_back(loc);
        }
        junkIf->clauses.push_back(c);
        ++ctx_.stats.deadBlocks;
        return junkIf;
    }

    void block(ast::Block* b) {

        for (ast::Stmt* s : b->stats) stmt(s);

        size_t limit = 0;
        while (limit < b->stats.size()) {
            ast::Stmt::K k = b->stats[limit]->kind;
            if (k == ast::Stmt::K::Return || k == ast::Stmt::K::Break ||
                k == ast::Stmt::K::Continue)
                break;
            ++limit;
        }
        if (limit > 0) {
            int tries = ctx_.cfg.deadCodeChance >= 0.2 ? 1 + (int)ctx_.rng.range(3) : 1;
            for (int t = 0; t < tries; ++t) {
                if (!ctx_.rng.chance(ctx_.cfg.deadCodeChance)) continue;
                size_t at = (size_t)ctx_.rng.range(limit + 1);
                b->stats.insert(b->stats.begin() + at, makeJunkBranch());
                ++limit;
            }
        }
    }

    void expr(ast::Expr* e) {
        if (!e) return;
        switch (e->kind) {
            case ast::EK::Func:
                block(e->fn->body);
                break;
            case ast::EK::Bin:
                expr(e->a);
                expr(e->b);
                break;
            case ast::EK::Un:
                expr(e->a);
                break;
            case ast::EK::Call:
            case ast::EK::MCall:
                expr(e->a);
                for (ast::Expr* a : e->args) expr(a);
                break;
            case ast::EK::Index:
                expr(e->a);
                expr(e->b);
                break;
            case ast::EK::Table:
                for (ast::TableField& f : e->fields) {
                    if (f.keyExpr) expr(f.keyExpr);
                    expr(f.value);
                }
                break;
            default:
                break;
        }
    }

    void stmt(ast::Stmt* s) {
        using K = ast::Stmt::K;
        switch (s->kind) {
            case K::Local:
            case K::Assign:
                for (ast::Expr* e : s->exprs) expr(e);
                if (s->kind == K::Assign)
                    for (ast::Expr* e : s->targets) expr(e);
                break;
            case K::Call:
                expr(s->call);
                break;
            case K::LocalFunc:
                block(s->fn->body);
                break;
            case K::Do:
                block(s->body);
                break;
            case K::While:
                expr(s->exprs[0]);
                block(s->body);
                break;
            case K::Repeat:
                block(s->body);
                expr(s->exprs[0]);
                break;
            case K::If:
                for (ast::IfClause& c : s->clauses) {
                    expr(c.cond);
                    block(c.body);
                }
                if (s->elseBody) block(s->elseBody);
                break;
            case K::NumFor:
            case K::GenFor:
                for (ast::Expr* e : s->exprs) expr(e);
                block(s->body);
                break;
            case K::Func:
                block(s->fn->body);
                break;
            case K::Return:
                for (ast::Expr* e : s->exprs) expr(e);
                break;
            default:
                break;
        }
    }
};

}

void runDeadCodePass(ast::Chunk& chunk, PassContext& ctx) {
    if (!ctx.cfg.injectDeadCode) return;
    Injector w(ctx);
    w.run(chunk.root);
}

}
}
