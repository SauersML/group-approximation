---
rg: 2
id: psc-manifold-with-nonzero-twisted-index-exists
kind: claim
title: "Some closed manifold of positive scalar curvature has a nonzero index per dimension for a central scalar of its fundamental group"
refuted_by:
  - twisted-dirac-index-vanishes-on-psc-manifolds
---

**REFUTED** by `twisted-dirac-index-vanishes-on-psc-manifolds`.

**Statement.** There are a closed connected oriented Riemannian manifold `M` of even dimension with positive scalar curvature, a group `Q` and a continuous map `f : M -> BQ` such that one of the following holds:

- `w_2(M) = f^*a` for some `a` in `H^2(BQ; Z/2)`, and `Â(M)` is not 0;
- `M` is spin, a closed 2-form `w` represents `f^*a` for some `a` in `H^2(BQ; R)`, and the integral of `Â(M) e^(s w)` over `M` is not 0 for some real `s`.

**Why it was wanted.** Such a manifold would give a central extension of `Q` whose central element is trivial in all near-representations by matrices, at least for the scalar in question: see `non-mf-via-a-dirac-index`.
