---
rg: 2
id: equality-cases-of-the-aleksandrov-fenchel-inequality
kind: claim
title: "The equality cases of the Aleksandrov–Fenchel inequality are characterized for arbitrary convex bodies in R^n (Xiong and Zou)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ge Xiong and Du Zou, [*The equality cases of the Aleksandrov–Fenchel inequality*](https://arxiv.org/abs/2612.11359), arXiv 2612.11359v1, 7 December 2026, Theorem 1.1 and the text after it.

**Statement.** Let `V` be the mixed volume in `R^n`, `n ≥ 2`, `B` the unit ball, `K`, `L` convex bodies and `C = (C_1, ..., C_(n-2))` a collection of convex bodies, each containing the origin in its relative interior. Suppose that `V(K, L, C) > 0`, let `a = V(K, B, C)/V(L, B, C)`, and let `h` denote support functions. For a set `I` of indices let `L_I` be the linear span of the bodies `C_i` with `i` in `I`.
1. Suppose that `dim L_I ≥ |I| + 2` for every nonempty `I`. Then `V(K, L, C)^2 = V(K, K, C) V(L, L, C)` if and only if `h_K - a h_L` agrees with a linear function on the support of the mixed area measure of `B, C`.
2. Suppose that `dim L_I ≥ |I| + 1` for every nonempty `I`, with equality for some `I`. Let `J_1, ..., J_s` be the maximal sets with equality and `E_i` their spans. Then equality holds if and only if on that support `h_K - a h_L` is the sum of a linear function and of functions `u ↦ h_(M_i)(P_i u) - h_(N_i)(P_i u)`, where `P_i` is the orthogonal projection onto `E_i` and `M_i`, `N_i` are convex bodies in `E_i` with the same mixed volume in `E_i` with the bodies `C_j`, `j` in `J_i`.

The paper says that after translations and a reduction of the dimension these two cases cover all cases of positive mixed volume. If `V(K, L, C) = 0`, equality holds, because by the inequality the right side is at most 0, and it is not negative.

**The question it answers.** A problem of Aleksandrov (1937). Shenfeld and van Handel had solved it for polytopes `C_i` and for `C_1 = ... = C_(n-2)`; the proof builds on their work.

**What it gives us.** No page here uses it yet.
