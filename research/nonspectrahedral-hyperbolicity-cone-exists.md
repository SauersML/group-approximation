---
rg: 2
id: nonspectrahedral-hyperbolicity-cone-exists
kind: claim
title: "Some hyperbolicity cone is not the feasible set of any linear matrix inequality (OpenAI)"
---
**ESTABLISHED (literature import)** by `nonspectrahedral-hyperbolicity-cone-exists-via-openai`. The theorem is due to
OpenAI, [*A nonspectrahedral hyperbolicity cone*](https://github.com/openai/math/tree/main/preprints/A-Nonspectrahedral-Hyperbolicity-Cone-September-24-2026), 24 September 2026.

**In plain words.** Two kinds of convex cones are used in optimization: those given by "this matrix, whose entries are linear, has no negative
eigenvalue", and those given by polynomials all of whose roots are real along each line in one direction. The first kind belongs to the
second. The conjecture was that there is no difference. There is.

**Statement.** There is an explicit homogeneous polynomial of degree `20` in `23` real variables, hyperbolic with respect to a vector `e`,
whose closed hyperbolicity cone `K` is not spectrahedral: for no `N` is there a real linear map `L` to the symmetric `N x N`
matrices with `K = {x : L(x) >= 0}`. A factor can be removed, so that degree `16` suffices for the same cone.

**History, as told in the paper.** This is the geometric form of the generalized Lax conjecture. In three variables Lax's conjecture is
true (Helton and Vinnikov; Lewis, Parrilo and Ramana). Braenden refuted a stronger form about determinants. Raghavendra, Ryder, Srivastava
and Weitz showed that the matrices may have to be exponentially large. For strictly hyperbolic polynomials the cone is spectrahedral
(Kummer and Netzer). The example is built from a biquadratic form of Choi and Lam. A preprint of Gonzalez Nevado (January 2026) claims
the opposite, that the conjecture is true; an appendix of the paper gives a counterexample to one step of that argument.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper makes no assertion about descriptions with additional variables (projections of spectrahedra). They exist if the
boundary of the cone is smooth (Netzer and Sanyal). The cone `K` above has one, with 307 additional variables
(OpenAI, [*An exact semidefinite lift of a nonspectrahedral hyperbolicity cone*](https://github.com/openai/math/tree/main/preprints/An-Exact-Semidefinite-Lift-of-a-Nonspectrahedral-Hyperbolicity-Cone-October-5-2026), 5 October 2026). Some other hyperbolicity cones have none: `hyperbolicity-cone-without-semidefinite-lift` (OpenAI, 5 October 2026). Dimension and degree are not claimed to be minimal.
