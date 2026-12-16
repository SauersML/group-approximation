---
rg: 2
id: exact-midpoint-moduli-in-subspaces-of-l1
kind: claim
title: "In every infinite-dimensional closed real subspace of L^1 of a probability space that has the Daugavet property and a unit ball totally bounded in measure, the averaged midpoint modulus is max(t/2, t-1) and the one-sided asymptotic modulus is max(0, t-2) (OpenAI)"
distinct_from:
  midpoint-convex-reflexive-space-without-auc-norm: "That page is about one reflexive space and a lower bound for its midpoint modulus. This one computes both moduli exactly for a class of subspaces of L^1."
---

**ESTABLISHED (literature import)** by `exact-midpoint-moduli-in-subspaces-of-l1-citation`. The result is OpenAI's, not ours.

**Moduli.** Let `E` be an infinite-dimensional real Banach space, `x` in `E` with `||x|| = 1`, and `t > 0`. Let `H(x, t)` be the supremum over all closed subspaces `F` of finite codimension of the infimum over all `y` in `F` with `||y|| >= 1` of

    (||x + t y|| + ||x - t y||)/2 - 1,

and let `D(x, t)` be the supremum over the same `F` of the infimum over all `y` in `F` with `||y|| = 1` of `||x + t y|| - 1`. A norm is asymptotically uniformly convex (AUC) if for every `t > 0` the infimum of `D(x, t)` over all unit vectors `x` is positive.

**Theorem.** Let `E` be an infinite-dimensional closed real subspace of `L^1` of a probability space, with the norm of `L^1`. Suppose that the closed unit ball of `E` is totally bounded for convergence in measure and that `E` has the Daugavet property: `||I + A|| = 1 + ||A||` for every bounded operator `A` on `E` of rank one. Then for all unit vectors `x` and all `t > 0`

    H(x, t) = max(t/2, t - 1)      and      D(x, t) = max(0, t - 2).

The same formulas hold for the infima over all unit vectors `x`. No equivalent norm on `E` is AUC.

**What it does not say.** The theorem is stated only for subspaces with both properties. In the proof the two enter different parts: total boundedness in measure gives the lower bound for `H`, and the Daugavet property gives both upper bounds and excludes an equivalent AUC norm.

Source: OpenAI, *Exact asymptotic moduli in a Daugavet subspace of L1*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Exact-asymptotic-moduli-in-a-Daugavet-subspace-of-L1-September-27-2026
