---
rg: 2
id: stable-coordinate-conjecture-fails-in-dim-four
kind: claim
title: Some polynomial in four complex variables is no coordinate but becomes one after adding a variable (OpenAI)
---

**ESTABLISHED (literature import)** by `stable-coordinate-conjecture-fails-in-dim-four-citation`. The result is OpenAI's, not ours.

A polynomial `f` in `R = C[x_1, ..., x_n]` is a *coordinate* if some automorphism of the algebra `R` carries it to `x_1`.

**Theorem.** In `C[x_1, x_2, x_3, x_4]` put `Q = x_2^2 - x_4^2 + x_1 x_3` and `f = x_1 - 2Q (Q (x_2 + x_4) + x_1 x_4)`. Then `f` is a
coordinate in `C[x_1, x_2, x_3, x_4, w]` but not in `C[x_1, x_2, x_3, x_4]`.

**Corollary.** For every complex number `c` the hypersurface `f = c` is isomorphic to affine three-space, but no automorphism of affine
four-space carries it to a coordinate hyperplane. So the Abhyankar--Sathaye embedding conjecture fails in ambient dimension four.

**What it gives us.**

- *A contrast with free groups* (elementary and certainly known; short proof here). There the same question has the answer yes: if a word `w` in a free group `F` of finite
  rank is primitive in `F * Z`, then it is primitive in `F`. Indeed `(F / <<w>>) * Z` is then free, so its subgroup `F / <<w>>` is free,
  and a one-relator group is free only if the relator is trivial or primitive (Whitehead); `w` is not trivial. So "stably a basis element"
  is a harmless notion for free groups and a real one for polynomial rings.
- An explicit test case of degree five for anybody who looks for invariants that see coordinates.
- Two earlier OpenAI papers are close: one of 24 September 2026 already refutes the Abhyankar--Sathaye conjecture in four variables, and
  one of 23 September 2026, on cancellation, refutes the stable coordinate conjecture in five variables.

**What it does not say.** In two and three variables the stable coordinate conjecture is true over `C` (Shpilrain--Yu, as the paper says). The
Abhyankar--Sathaye conjecture in ambient dimension three is not touched.

Source: OpenAI, *A stable coordinate that is not a coordinate in four variables*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-stable-coordinate-that-is-not-a-coordinate-in-four-variables-October-5-2026
