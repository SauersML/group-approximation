---
rg: 2
id: twisted-dirac-index-vanishes-on-psc-manifolds
kind: claim
title: "On a closed manifold of positive scalar curvature the index per dimension of a Dirac operator with a central scalar is 0, for every fundamental group"
distinct_from:
  positive-scalar-curvature-is-inessential: That says that the fundamental class vanishes rationally in the homology of the fundamental group; this is about the A-hat class with a class of degree two, and has a short proof by the heat kernel on the universal cover.
---

**Theorem.** Let `M` be a closed connected oriented Riemannian manifold of even dimension with positive scalar curvature, `Q` any group, and `f : M -> BQ` continuous.

(a) If `w_2(M) = f^*a` for some `a` in `H^2(BQ; Z/2)`, then `Â(M) = 0`.

(b) If `M` is spin and `w` is a closed 2-form that represents `f^*a` for some `a` in `H^2(BQ; R)`, then the integral of `Â(M) e^(s w)` over `M` is 0 for every real `s`.

There is no condition on `Q`.

**What it is for.** Let `z` be central in `G` and `Q = G/<z>`. Near-representations of `G` by unitary matrices in which `z` is a scalar other than 1 give almost flat bundles on `M`, and the Dirac operator with values in such a bundle has an index close to the rank times the number in (a) or (b). Positive scalar curvature makes the index 0. So a manifold with a nonzero number would show that `z` dies in all matrix models. The theorem says that there is no such manifold, for any group.

**Status.** Proof in `twisted-dirac-index-vanishes-on-psc-manifolds-proof`, by an AI agent, read line by line by a second one. No human expert has read it. The result is not new: (a) follows from Atiyah's index theorem for coverings, and results of the kind (b) go back to Mathai (Contemp. Math. 231, 1999, 203-225; not read by us, known through Guo and Mathai, arXiv 2108.01838). The proof is given in full because it was unclear to us whether the older statements need a condition on the group.
