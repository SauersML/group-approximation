---
rg: 2
id: hodge-conjecture-for-powers-of-cover-jacobians
kind: claim
title: The rational Hodge conjecture holds for all powers of the Jacobian of a Hodge-generic abelian cover of curves, of every Fermat hypersurface, and of a very general smooth intersection of two diagonal hypersurfaces of the same degree (OpenAI)
---

**ESTABLISHED (literature import)** by `hodge-conjecture-for-powers-of-cover-jacobians-citation`. The result is OpenAI's, not ours.

**Abelian covers.** Fix a compact connected oriented surface `B`, a finite set `D` of points of it, a finite abelian group `P` and a surjection from the fundamental group of `B` minus `D` onto `P` that maps no loop around a point of `D` to the identity. For every complex structure on `B` with marked points this gives a connected cover `C_s -> B` of curves; let `T` be the parameter space of
all these structures, with marking. A parameter `s` is *Hodge-generic* if every rational tensor in `H^1(C, Q)^(⊗ 2a)`, `a >= 0`, that has type `(a,a)` at `s` has this type on all of `T`. The parameters that are not Hodge-generic lie in a countable union of proper closed analytic subsets.

**Theorem.** Let `s` be Hodge-generic and let `M` be any complex abelian variety with complex multiplication, or a point. Then the rational Hodge conjecture holds in every codimension for `(Jac(C_s) x M)^N` for all `N >= 1`, and for `C_s^a x M^b` for all `a, b >= 0`.

**Diagonal intersections.** Let `n >= 2`, `d >= 0`, `c` in `{0, 1, 2}`, `m = d + c + 1`, and let `A` be a complex matrix with `c` rows and `m` columns all of whose maximal minors are nonzero. Let `X_A` be the subvariety of the projective space of dimension `m-1` given by `sum_i a_(j,i) x_i^n = 0` for `j = 1, ..., c`. For these `A` it is smooth of dimension `d`.

**Theorem.** For `c <= 1`, and for `d = 0`, the rational Hodge conjecture holds in every codimension for `X_A^u` for all `u >= 1`. For `c = 2` it holds for all `X_A` outside a countable union of proper closed algebraic subsets of the parameter space.

For `c = 1` and all coefficients 1 this is the Fermat hypersurface `x_1^n + ... + x_m^n = 0`: the conjecture holds for all its powers, in every degree `n >= 2` and every dimension.

**What it does not say.** For covers the condition is on the full family of all complex structures. For a smaller family it has to be checked that its points are Hodge-generic in the full one. More than two diagonal equations are not treated, and "very general" refers to the equations, not to moduli of the varieties. Nothing is said about integral classes.

Source: OpenAI, *Abelian covers, Gale correspondences, and the Hodge conjecture for powers*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Abelian-covers-Gale-correspondences-and-the-Hodge-conjecture-for-powers-October-6-2026
