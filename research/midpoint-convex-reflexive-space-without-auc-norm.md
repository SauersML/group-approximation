---
rg: 2
id: midpoint-convex-reflexive-space-without-auc-norm
kind: claim
title: "There is a separable reflexive Banach space with an asymptotically midpoint uniformly convex norm but no equivalent asymptotically uniformly convex norm (OpenAI)"
---

**ESTABLISHED (literature import)** by `midpoint-convex-reflexive-space-without-auc-norm-citation`. The result is OpenAI's, not ours.

Let `N` be the norm of an infinite-dimensional real Banach space `Y`. For `t > 0` take the infimum over all `x` with `N(x) = 1` of the supremum over all closed subspaces `F` of finite codimension of the infimum over all `y` in `F` with `N(y) = 1` of

    N(x + t y) - 1,             respectively        (N(x + t y) + N(x - t y))/2 - 1.

If the first number is positive for all `t > 0`, the norm is asymptotically uniformly convex (AUC); if the second is, it is asymptotically midpoint uniformly convex (AMUC). Let `D_k` be the countably branching diamond graph: `D_0` is one edge, and `D_(k+1)` arises from `D_k` when each edge is replaced by countably many disjoint paths of two edges.

**Theorem.** There is an infinite-dimensional, separable, reflexive real Banach space `X` with these properties. No equivalent norm on `X` is AUC. For the given norm the second number is at least `sqrt(1 + t^2/12) - 1` for every `t > 0`, so that the norm is AMUC. For every `k >= 0` every embedding of `D_k` with its path metric into `X` has distortion at least `sqrt(1 + k/12)`.

**What it gives us.**

- So for reflexive spaces, that the `D_k` do not embed with one bound on the distortion does not give an equivalent AUC norm. For reflexive spaces with an unconditional asymptotic structure it does, by a theorem of F. Baudier, R. Causey, S. Dilworth, D. Kutzarova, N. L. Randrianarivony, Th. Schlumprecht and S. Zhang (2017); the theorem here does not contradict that.

Source: OpenAI, *Asymptotic midpoint uniform convexity and unbounded diamond distortion in a reflexive tree space*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Asymptotic-midpoint-uniform-convexity-and-unbounded-diamond-distortion-in-a-reflexive-tree-space-September-27-2026
