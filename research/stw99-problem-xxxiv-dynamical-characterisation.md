---
rg: 2
id: stw99-problem-xxxiv-dynamical-characterisation
kind: claim
title: Z-stability of minimal amenable crossed products is dynamically characterised by almost finiteness (STW Problem XXXIV)
root: true
artifacts:
  - research/artifacts/stw99-dynamics-cluster-2026-08-30.md
---

**Note, 2026-12-16.** For `G = Z` the candidate below is right. For a minimal homeomorphism of an infinite compact metrizable space mean dimension zero, the small boundary property, `Z`-stability of the crossed product and its finite nuclear dimension are equivalent, by OpenAI, [*Radius of comparison equals half the mean dimension*](https://github.com/openai/math/tree/main/preprints/Radius-of-comparison-equals-half-the-mean-dimension-September-25-2026), 25 September 2026. The small boundary property is there equivalent to almost finiteness, by Kerr and Szabó ([arXiv 1807.04326](https://arxiv.org/abs/1807.04326)) and Naryshkin ([arXiv 2108.04670](https://arxiv.org/abs/2108.04670)). For every countably infinite amenable group, free actions on compact metrizable spaces with the *topological* small boundary property, for instance on finite-dimensional spaces, are almost finite, and if they are minimal, the crossed product is `Z`-stable, by Glasner and Liu ([arXiv 2609.23702](https://arxiv.org/abs/2609.23702), September 2026, Theorems E and F in version 3). Open for general amenable groups: does `Z`-stability of the crossed product imply that the action is almost finite? Also open, as far as we know: is the ordinary small boundary property, or mean dimension zero, enough for almost finiteness? What follows was written before we knew this.

**Problem XXXIV of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(their Challenge): characterise dynamically when `C(X) ⋊ G` is
`Z`-stable, for free minimal actions of countable discrete amenable
groups.  Closed-form candidate recorded here (the optimistic reading
STW name): `C(X) ⋊ G` is `Z`-stable iff the action is almost finite
iff it has mean dimension zero / the small boundary property (for
`G = Z` this is now a theorem, see the note).

## Attempts

* One direction is Kerr's theorem (almost finite ⟹ `Z`-stable).  The
  KLTV / Elliott--Niu C*-description makes the converse a precise
  relative-vs-absolute regularity question: SBP ⟺ relative uniform Γ
  of `(C(X) ⊆ C(X)⋊G)` and almost finiteness ⟺ relative tracial
  `Z`-stability, so the candidate characterisation says ABSOLUTE
  `Z`-stability of the crossed product forces the RELATIVE property of
  the inclusion.  The Giol--Kerr example is consistent (both fail);
  a counterexample would be a minimal action whose crossed product is
  `Z`-stable while the canonical Cartan inclusion fails relative Γ —
  i.e. regularity created by the algebra away from the diagonal.  No
  mechanism producing central sequences that avoid every Cartan
  conditional expectation is known; conversely proving none exists is
  a Cartan-rigidity statement for Γ, untouched in the literature.
