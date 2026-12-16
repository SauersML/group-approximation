---
rg: 2
id: ball-evans-approximation-holds-in-dimension-three
kind: claim
title: For 1 <= p < infinity every W^(1,p) homeomorphism between bounded domains in R^3 is a strong W^(1,p) limit of smooth diffeomorphisms between the same domains (OpenAI)
---

**ESTABLISHED (literature import)** by `ball-evans-approximation-holds-in-dimension-three-citation`. The result is OpenAI's, not ours.

**Theorem.** Let `U` and `V` be nonempty bounded connected open sets in `R^3`, let `1 <= p < infinity`, and let `f : U -> V` be a homeomorphism whose components and weak first derivatives are in `L^p(U)`. Then there are smooth diffeomorphisms
`f_j` from `U` onto `V`, each in `W^(1,p)(U; R^3)`, such that the integral of `|f_j - f|^p + |Df_j - Df|^p` over `U` tends to zero.

Nothing is assumed about the boundaries of `U` and `V`, about the Jacobian of `f` or about derivatives of the inverse map. The first paper below proves the case `p <= 2` and the second the case `p > 2`, by different constructions; neither uses the theorem of
the other.

This is the approximation problem of Ball and Evans in dimension three.

**What it does not say.** The inverse maps are smooth, but they are not claimed to converge in a Sobolev norm, and energies with a penalty for a small determinant are not claimed to converge. In dimension `n >= 4` the statement is false for `1 <= p < floor(n/2)`
(Campbell, Hencl and Tengvall 2018).

Source: OpenAI, *Strong diffeomorphic approximation in three dimensions for 1 ≤ p ≤ 2*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Strong-diffeomorphic-approximation-in-three-dimensions-for-1-le-p-le-2-September-24-2026

Source: OpenAI, *Strong diffeomorphic approximation in three dimensions for p > 2*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Strong-diffeomorphic-approximation-in-three-dimensions-for-p-gt-2-September-24-2026
