---
rg: 2
id: best-models-lose-at-most-a-factor-when-n-drops-by-one
kind: claim
title: "If a group contains a copy of itself that commutes with a finite perfect subgroup, the best matrix model of size n-1 is at most a constant factor worse than the best one of size n"
---

**ESTABLISHED.** Proof: `best-models-lose-at-most-a-factor-when-n-drops-by-one-pf`.

**Setting.** `G = <S | R>` is a finite presentation of a nontrivial perfect group. For a tuple `U` of unitary `n × n` matrices, one for each generator, let `e(U)` be the largest `||r(U) - 1||` over the relators and `d(U)` the largest `||U_s - 1||` over the generators, in the operator norm. As `G` is perfect, there is a gap: there are `d_0, e_0 > 0`, depending only on the presentation, such that `e(U) ≤ e_0` implies `d(U) ≤ d_0/4` or `d(U) ≥ d_0`, for all `n`. Let

    f(n) = min { e(U) : U in U(n)^S, d(U) ≥ d_0 }.

This is the error of the best model of size `n` that isn't near the trivial one. `f` never increases, because one can add a trivial line. `G` has a nontrivial MF quotient exactly if `f(n) → 0`.

**Theorem.** Suppose that `G` has a finite perfect subgroup `K` and a homomorphism `i : G → G` such that `i(G)` commutes with `K`, and that `G` is the normal closure of `K` and also the normal closure of `i(G)`. Then there is a constant `C` with

    f(n-1) ≤ C · f(n)      for all n ≥ 2.

**Example.** Thompson's group `V`. Take for `K` the alternating group that permutes five pieces of the left half of the Cantor set, and for `i(V)` the copy of `V` that acts on the right half. `V` is finitely presented and simple.

**What it is for.** Suppose that `f(n)` is much smaller than `f(n-1)`. Then a best model of size `n` can't be cut in two: a projection that nearly commutes with it would give a good model of smaller size. So being the best would give a gap, without any gap property of the group, and one could try to use it against projections that come from a finite subgroup. The theorem says that in the groups where such projections are at hand the drop from `n-1` to `n` is at most a constant times the error. So this gap is never better than the error. See `non-mf-via-the-gap-of-a-best-model`.

**What it does not say.** Nothing about groups without such `K` and `i`. It gives no lower bound for `f` that doesn't go to 0, so it doesn't decide whether `V` is MF.

**Status.** The proof is by an AI agent. One other AI agent has read it and found it correct; no human expert has. We have not searched the literature for it and do not claim that it is new.
