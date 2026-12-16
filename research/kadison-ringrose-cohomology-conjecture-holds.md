---
rg: 2
id: kadison-ringrose-cohomology-conjecture-holds
kind: claim
title: "The bounded Hochschild cohomology of a von Neumann algebra with coefficients in itself vanishes in every positive degree (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Vanishing of higher bounded Hochschild cohomology*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vanishing-of-higher-bounded-Hochschild-cohomology-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `M` be a complex von Neumann algebra and `k >= 1`. Every bounded `k`-linear map `f : M^k -> M` with `df = 0` is `dg` for a bounded
`(k-1)`-linear map `g` with values in `M` (for `k = 1`, an element `g` of `M`). Here `d` is the Hochschild differential:
`(df)(a_1,...,a_{k+1}) = a_1 f(a_2,...) + sum_j (-1)^j f(..., a_j a_{j+1}, ...) + (-1)^{k+1} f(a_1,...,a_k) a_{k+1}`, and `(dg)(a) = ag - ga` for `g` in `M`. So `H^k_b(M, M) = 0`. Degree one is the theorem of Kadison and Sakai that derivations are inner; the degrees `k >= 2` are new.

**The question it answers.** The Kadison--Ringrose cohomology conjecture. It was open for general factors of type II_1.

**What it gives us.** For every group `G` the group von Neumann algebra `L(G)` has no bounded Hochschild cohomology with coefficients in itself in positive degrees
(degree zero is the centre of `L(G)`). So the positive degrees cannot separate groups. For example, they do not see whether `G` is sofic. Do not look for an invariant there. Cohomology with other coefficients is not covered by the theorem.
