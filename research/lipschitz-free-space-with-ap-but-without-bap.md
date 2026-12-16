---
rg: 2
id: lipschitz-free-space-with-ap-but-without-bap
kind: claim
title: "Some countable metric space with all distances at least one has a Lipschitz-free space with the approximation property but without the bounded one (OpenAI)"
---
**ESTABLISHED (literature import)** by `lipschitz-free-space-with-ap-without-bap-via-openai`. The theorem is due to
OpenAI, [*A uniformly discrete counterexample to bounded approximation in Lipschitz-free spaces*](https://github.com/openai/math/tree/main/preprints/Failure-of-Bounded-Approximation-in-a-Lipschitz-Free-Space-over-a-Uniformly-Discrete-Metric-Space-September-26-2026), 26 September 2026.

**In plain words.** To each metric space belongs a Banach space that turns Lipschitz maps into linear ones, its Lipschitz-free space.
Kalton asked whether this Banach space is well approximated by finite-dimensional pieces, with a uniform bound, if the points of the
metric space keep a fixed distance from each other. In general it is not.

**Statement.**
1. There is a countable metric space `M` with `d(x, y) >= 1` for all `x != y` such that its Lipschitz-free space `F(M)` has the
   approximation property but not the bounded approximation property. The space `M` is unbounded and not proper.
2. For every integer `p >= 1` the real space `l_1` has an equivalent norm that has the `2B`-bounded approximation property, with
   `B = 300 p^2 + 150 p + 5`, but not the `p`-bounded one. For `p = 1`: an equivalent norm on `l_1` without the metric approximation
   property.
3. `F(M)` is a separable Banach space that is not approximable in the sense of Kalton: there is no equi-uniformly continuous
   sequence of maps `F(M) -> F(M)` with relatively compact ranges that converges pointwise to the identity.

**History, as told in the paper.** The question is Kalton's, restated by Godefroy and Ozawa and by Godefroy. Kalton had proved that the
approximation property always holds when the distances have a positive lower bound; new is that the bounded one can fail. Smith had
countable complete discrete examples without such a bound. Kalton also asked whether every separable Banach space is approximable
(part 3 says no), and noted that the metric approximation property for all equivalent norms of `l_1` would give a positive answer to
the first question (part 2 says that it fails).

**What it gives us.** For a finitely generated group with the word metric of a finite generating set, balls are finite, so the
metric space is countable and proper. For such spaces Dalet proved the metric approximation property. So no finitely generated group with a word metric is an
example, and the condition that balls are finite cannot be dropped.
