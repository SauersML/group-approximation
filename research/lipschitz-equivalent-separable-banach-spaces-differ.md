---
rg: 2
id: lipschitz-equivalent-separable-banach-spaces-differ
kind: claim
title: "Two separable real Banach spaces can be Lipschitz equivalent without being linearly isomorphic (OpenAI)"
---
**ESTABLISHED (literature import)** by `lipschitz-equivalent-banach-spaces-differ-via-openai`. The theorem is due to
OpenAI, [*Lipschitz Equivalent Separable Banach Spaces Need Not Be Linearly Isomorphic*](https://github.com/openai/math/tree/main/preprints/Lipschitz-Equivalent-Separable-Banach-Spaces-Need-Not-Be-Linearly-Isomorphic-September-24-2026), 24 September 2026.

Part 2 is due to OpenAI, [*Bi-Lipschitz Absorption of c0 Without a Linear Copy of c0*](https://github.com/openai/math/tree/main/preprints/Bi-Lipschitz-Absorption-of-c0-Without-a-Linear-Copy-of-c0-September-26-2026), 26 September 2026.

**In plain words.** Suppose two Banach spaces can be matched point by point so that all distances stay the same up to a fixed factor.
Must there also be a linear matching? For spaces with a countable dense set this was open for a long time. The answer is no.

**Statement.** All spaces are real.
1. There are separable Banach spaces `X`, `Y` and a bijection `f : X -> Y` with
   `(4/21) ||s - t|| <= ||f(s) - f(t)|| <= (76/25) ||s - t||` for all `s`, `t`, such that `X` contains an isometric linear copy of
   `c_0(l_2)` (sequences of vectors in Hilbert space that tend to zero) and `Y` contains no isomorphic one. So `X` and `Y` are not
   isomorphic.
2. There is a separable Banach space `Z` without a subspace isomorphic to `c_0` that is Lipschitz equivalent to `Z + c_0` (direct
   sum). It contains a bi-Lipschitz copy of every separable metric space.

**History, as told in the papers.** Aharoni and Lindenstrauss had nonseparable examples and asked for separable ones. Ribe, and later
Johnson, Lindenstrauss and Schechtman, had separable examples for the weaker uniform equivalence; Albiac and Kalton had separable
quasi-Banach examples. A space Lipschitz equivalent to `c_0` is isomorphic to `c_0` (Godefroy, Kalton and Lancien). Kalton
asked whether a space with a bi-Lipschitz copy of `c_0` must have a linear one; part 2 says no. Before it, Kalton had a separable space
without a linear `c_0` that is uniformly homeomorphic to a space with one, and Sari embedded `c_0` in such a space with additive
errors allowed. Aharoni's theorem, that every separable metric space has a bi-Lipschitz copy in `c_0`, gives the last sentence of
part 2.

**What it gives us.** Part 2 is the counterpart for Banach spaces of `fg-group-bilipschitz-to-its-product-with-integers`: there a finitely
generated group `G` has the same geometry as `G x Z`, here a Banach space swallows `c_0`. In both cases the geometry hides a factor
that the algebra sees.

**Not said.** All spaces are real and none of the examples is reflexive. For reflexive spaces and for complex spaces the papers give no
answer.
