---
rg: 2
id: positive-scalar-curvature-is-inessential
kind: claim
title: "The fundamental class of a closed oriented manifold with positive scalar curvature vanishes rationally in the homology of its fundamental group (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Positive scalar curvature forces rational inessentiality*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Positive-scalar-curvature-forces-rational-inessentiality-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollaries 1.2 and 1.3.

**Statement.**

1.  Let `M` be a closed connected oriented smooth manifold of dimension `n >= 2` with a Riemannian metric of positive scalar curvature, and let `c : M -> Bπ_1(M)` classify its universal cover. Then `c_*[M] = 0`
   in `H_n(Bπ_1(M); Q)`.
2. No closed smooth aspherical manifold has a metric of positive scalar curvature.
3. A metric of nonnegative scalar curvature on a closed smooth aspherical manifold is flat.

**The question it answers.** The conjecture of Gromov and Lawson on aspherical manifolds is part 2, for all dimensions, without a spin condition and without a condition on the group. Part 1 is the stronger rational form, stated as a conjecture by Hanke.

**What it gives us.**

-  Part 2 needs no condition on the group: a closed manifold with positive scalar curvature is never aspherical, however strange its fundamental group is.
- Rational injectivity of the maximal or of the reduced assembly map of a group implies part 1 for spin manifolds with this group. So a spin manifold with positive scalar curvature
  and nonzero class would have refuted both for its group. Since part 1 holds for all groups, this way to a
  counterexample is closed.
