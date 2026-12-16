---
rg: 2
id: mixing-implies-mixing-of-all-orders
kind: claim
title: "An invertible measure-preserving transformation of a probability space that is mixing is mixing of every order (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 8.1.

**Statement.** Let `T` be an invertible measure-preserving transformation of a probability space with `μ(A ∩ T^{-n}B) -> μ(A) μ(B)` as `|n| -> ∞`, for all measurable `A, B`. Then for every `k >= 3` and all measurable
`A_1, ..., A_k` the measure of `T^{-t_1}A_1 ∩ ... ∩ T^{-t_k}A_k` tends to `μ(A_1) ... μ(A_k)` when `t_1 < ... < t_k` and the smallest gap between neighbours tends to infinity. The same holds for
mixing endomorphisms, and for mixing flows that are continuous in measure.

**The question it answers.** Rokhlin's problem of 1949 for one transformation. For actions of `Z^2` the statement is false (Ledrappier).

**What it gives us.** Let a discrete group `G` act by a mixing action, and let `g` in `G` have infinite order. Then `g` alone is mixing of all orders, for every such `G`. So relations like the one of Ledrappier among three far places need
places that do not lie along the powers of one element.

**What it leaves open.** For which groups `G` every mixing action is mixing of all orders. Theorem 1.1 gives this for `G = Z` and Corollary 8.1 for continuous actions of `R`. The paper does not speak
about other groups.
