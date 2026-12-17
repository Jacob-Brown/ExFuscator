/*

This file is a part of ExFuscator by kYro

>> https://github.com/neosnappp/ExFuscator/ <<

*/

#include "astra/passes/Pass.hpp"

namespace astra {
namespace passes {

namespace {

using K = ast::Stmt::K;

class OpaquePass {
public:
    OpaquePass(PassContext& ctx, double chance) : ctx_(ctx), chance_(chance) {}

    void run(ast::Chunk& chunk) {
        wrapBlock(chunk.root);
    }

    int wraps() const { return wraps_; }

private:
    PassContext& ctx_;
    double chance_;
    int wraps_ = 0;

    ast::Expr* tautology() {
        int kind = (int)ctx_.rng.range(7);
        ast::Expr* e = ctx_.ex(ast::EK::Bin);
        switch (kind) {
            case 0: {

                std::int64_t m = ctx_.rng.irange(3, 999983);
                std::int64_t a = ctx_.rng.irange(-99999, 999999);
                std::int64_t b = ctx_.rng.irange(-99999, 999999);
                ast::Expr* mul = ctx_.ex(ast::EK::Bin);
                mul->op = ast::SO::Mul;
                mul->a = ctx_.num(a);
                mul->b = ctx_.num(b);
                ast::Expr* mod = ctx_.ex(ast::EK::Bin);
                mod->op = ast::SO::Mod;
                mod->a = mul;
                mod->b = ctx_.num(m);
                e->op = ast::SO::Lt;
                e->a = mod;
                e->b = ctx_.num(m);
                break;
            }
            case 1: {

                std::int64_t k = ctx_.rng.irange(-99999, 999999);
                ast::Expr* sq = ctx_.ex(ast::EK::Bin);
                sq->op = ast::SO::Mul;
                sq->a = ctx_.num(k);
                sq->b = ctx_.num(k);
                e->op = ast::SO::Ge;
                e->a = sq;
                e->b = ctx_.num(k);
                break;
            }
            case 2: {

                std::int64_t a = ctx_.rng.irange(-999999, 999999);
                std::int64_t b = ctx_.rng.irange(-999999, 999999);
                ast::Expr* sum = ctx_.ex(ast::EK::Bin);
                sum->op = ast::SO::Add;
                sum->a = ctx_.num(a);
                sum->b = ctx_.num(b);
                ast::Expr* sq = ctx_.ex(ast::EK::Bin);
                sq->op = ast::SO::Mul;
                sq->a = sum;
                sq->b = sum;
                e->op = ast::SO::Ge;
                e->a = sq;
                e->b = ctx_.num(0);
                break;
            }
            case 4: {

                std::int64_t k = ctx_.rng.irange(-999999, 999999);
                ast::Expr* sq = ctx_.ex(ast::EK::Bin);
                sq->op = ast::SO::Mul;
                sq->a = ctx_.num(k);
                sq->b = ctx_.num(k);
                ast::Expr* mod = ctx_.ex(ast::EK::Bin);
                mod->op = ast::SO::Mod;
                mod->a = sq;
                mod->b = ctx_.num(4);
                e->op = ast::SO::Ne;
                e->a = mod;
                e->b = ctx_.num(2);
                break;
            }
            case 5: {

                std::int64_t x = ctx_.rng.irange(-999999, 999999);
                ast::Expr* x1 = ctx_.ex(ast::EK::Bin);
                x1->op = ast::SO::Add;
                x1->a = ctx_.num(x);
                x1->b = ctx_.num(1);
                ast::Expr* prod = ctx_.ex(ast::EK::Bin);
                prod->op = ast::SO::Mul;
                prod->a = ctx_.num(x);
                prod->b = x1;
                ast::Expr* mod = ctx_.ex(ast::EK::Bin);
                mod->op = ast::SO::Mod;
                mod->a = prod;
                mod->b = ctx_.num(2);
                e->op = ast::SO::Eq;
                e->a = mod;
                e->b = ctx_.num(0);
                break;
            }
            case 6: {

                std::int64_t a = ctx_.rng.irange(-46340, 46340);
                std::int64_t b = ctx_.rng.irange(-46340, 46340);
                std::int64_t m = ctx_.rng.irange(3, 997);
                std::int64_t k = ctx_.rng.irange(1, 99);
                ast::Expr* modL = ctx_.ex(ast::EK::Bin);
                modL->op = ast::SO::Mod;
                modL->a = ctx_.num(a);
                modL->b = ctx_.num(m);
                ast::Expr* off = ctx_.ex(ast::EK::Bin);
                off->op = ast::SO::Add;
                off->a = ctx_.num(a);
                off->b = ctx_.num(m * k);
                ast::Expr* modR = ctx_.ex(ast::EK::Bin);
                modR->op = ast::SO::Mod;
                modR->a = off;
                modR->b = ctx_.num(m);
                e->op = ast::SO::Eq;
                e->a = modL;
                e->b = modR;
                break;
            }
            default: {

                std::int64_t k = ctx_.rng.irange(-999999, 999999);
                ast::Expr* mod = ctx_.ex(ast::EK::Bin);
                mod->op = ast::SO::Mod;
                mod->a = ctx_.num(k);
                mod->b = ctx_.num(2);
                e->op = ast::SO::Ne;
                e->a = mod;
                e->b = ctx_.num(2);
                break;
            }
        }
        return e;
    }

    void addJunkLocals(ast::Block* b) {
        int n = 1 + (int)ctx_.rng.range(3);
        for (int i = 0; i < n; ++i) {
            ast::Stmt* loc = ctx_.st(K::Local);
            loc->names.push_back(ctx_.gen.next());
            if (ctx_.rng.chance(0.5)) {
                loc->exprs.push_back(ctx_.num(ctx_.rng.irange(-999999, 999999)));
            } else {
                std::string junk;
                int len = 3 + (int)ctx_.rng.range(18);
                for (int k = 0; k < len; ++k)
                    junk += (char)ctx_.rng.byte();
                loc->exprs.push_back(ctx_.str(junk));
            }
            b->stats.push_back(loc);
        }
    }

    bool wrappable(ast::Stmt* s) const {
        switch (s->kind) {
            case K::Empty:
            case K::Local:
            case K::LocalFunc:
                return false;
            default:
                return true;
        }
    }

    ast::Stmt* wrapOnce(ast::Stmt* s) {
        ast::Stmt* ifs = ctx_.st(K::If, s->line);
        ast::IfClause c;
        c.cond = tautology();
        c.body = ctx_.blk();
        c.body->stats.push_back(s);
        ifs->clauses.push_back(c);
        if (ctx_.rng.chance(0.5)) {
            ifs->elseBody = ctx_.blk();
            addJunkLocals(ifs->elseBody);
        }
        ++wraps_;
        return ifs;
    }

    ast::Stmt* wrap(ast::Stmt* s) {
        ast::Stmt* out = wrapOnce(s);

        if (ctx_.rng.chance(0.22)) out = wrapOnce(out);
        return out;
    }

    void exprWrap(ast::Expr* e) {
        if (!e) return;
        switch (e->kind) {
            case ast::EK::Func:
                wrapBlock(e->fn->body);
                break;
            case ast::EK::Bin:
                exprWrap(e->a);
                exprWrap(e->b);
                break;
            case ast::EK::Un:
                exprWrap(e->a);
                break;
            case ast::EK::Call:
            case ast::EK::MCall:
                exprWrap(e->a);
                for (ast::Expr* a : e->args) exprWrap(a);
                break;
            case ast::EK::Index:
                exprWrap(e->a);
                exprWrap(e->b);
                break;
            case ast::EK::Table:
                for (ast::TableField& f : e->fields) {
                    if (f.keyExpr) exprWrap(f.keyExpr);
                    exprWrap(f.value);
                }
                break;
            default:
                break;
        }
    }

    void wrapBlock(ast::Block* b) {

        for (ast::Stmt* s : b->stats) wrapStmt(s);
        for (size_t i = 0; i < b->stats.size(); ++i) {
            ast::Stmt* s = b->stats[i];
            if (!wrappable(s)) continue;
            if (!ctx_.rng.chance(chance_)) continue;
            b->stats[i] = wrap(s);
        }
    }

    void wrapStmt(ast::Stmt* s) {
        switch (s->kind) {
            case K::Local:
            case K::Assign:
                for (ast::Expr* e : s->exprs) exprWrap(e);
                if (s->kind == K::Assign)
                    for (ast::Expr* e : s->targets) exprWrap(e);
                break;
            case K::Call:
                exprWrap(s->call);
                break;
            case K::While:
                exprWrap(s->exprs[0]);
                wrapBlock(s->body);
                break;
            case K::Repeat:
                wrapBlock(s->body);
                exprWrap(s->exprs[0]);
                break;
            case K::If:
                for (ast::IfClause& c : s->clauses) {
                    exprWrap(c.cond);
                    wrapBlock(c.body);
                }
                if (s->elseBody) wrapBlock(s->elseBody);
                break;
            case K::NumFor:
            case K::GenFor:
                for (ast::Expr* e : s->exprs) exprWrap(e);
                wrapBlock(s->body);
                break;
            case K::Return:
                for (ast::Expr* e : s->exprs) exprWrap(e);
                break;
            case K::LocalFunc:
                wrapBlock(s->fn->body);
                break;
            case K::Func:
                wrapBlock(s->fn->body);
                break;
            case K::Do:
                wrapBlock(s->body);
                break;
            default:
                break;
        }
    }
};

}

void runOpaquePass(ast::Chunk& chunk, PassContext& ctx) {
    OpaquePass p(ctx, ctx.cfg.opaqueChance);
    p.run(chunk);
    ctx.stats.opaqueWraps = p.wraps();
}

}
}
