---
rg: 2
id: operator-with-every-nonzero-vector-hypercyclic
kind: claim
title: "For every ε > 0 some operator on the Hilbert space l^2 of norm less than 1 + ε has only dense orbits, except that of 0, and so has its adjoint (Badea, Calderaro, Noor and Reis)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Catalin Badea, Francisco Calderaro, Waleed Noor and Lua Viana Reis, [*A Hilbert space counterexample to the invariant subset problem*](https://arxiv.org/abs/2612.17942), arXiv 2612.17942v1, 11 December 2026, Theorem A and Corollary B.

**Statement.** Let `ε > 0`. There is a bounded linear operator `T` on the complex Hilbert space `l^2` with `‖T‖ < 1 + ε` such that for every `x ≠ 0` the orbits `{x, Tx, T^2 x, ...}` and `{x, T*x, T*^2 x, ...}` are dense. So the only closed nonempty sets that `T` maps into themselves are `{0}` and `l^2`, and the same holds for `T*`. The spectrum of `T` is the closed unit disc.

**The question it answers.** On the Banach space `l^1` Read had such an operator, by earlier work that the paper cites; on Hilbert spaces the question was open until December 2026. The norm must be larger than 1, since the orbits of a contraction are bounded.

**What it gives us.** It is a paper for, and more than, the statement registered by Reis with a Lean proof: `hilbert-space-operator-without-invariant-subsets`. The construction modifies that of `invsub-transitive-operator-on-l2`.
