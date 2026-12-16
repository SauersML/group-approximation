---
rg: 2
id: hyperbolic-reflection-group-trick-citation
kind: route
title: Theorem D of Avramidi, Okun and Schreve, arXiv:2301.06112v2
target: hyperbolic-reflection-group-trick
requires: []
artifacts:
  - https://arxiv.org/abs/2301.06112
---
**By citation.** Checked 2026-12-15 in the LaTeX source of arXiv:2301.06112v2 (17 January 2024). The article is published in
Geom. Funct. Anal. 34 (2024), 303--376, doi:10.1007/s00039-024-00667-w; the numbering here is that of the arXiv version.

**Theorem D, quoted** (parts (3) and (5), on `F`-asphericity and virtual specialness, left out).

> Given a compact n-manifold (N, ∂N) with a flag triangulation ∂ of the boundary, the hyperbolic reflection group trick
> produces a closed n-manifold M = hP^N_∂ satisfying: (1) N is a retract of M, (2) If N is aspherical then M is aspherical,
> [...] (4) If π_1(N) is hyperbolic then π_1(M) is hyperbolic, [...] (6) If π_1(N) is residually finite then π_1(M) is
> residually finite.

**How the proof goes** (their Section 7).

- The right-angled Coxeter group of the triangulation gives a finite locally CAT(0) cube complex `P`, a manifold except at
  finitely many cone points, whose links are the triangulated boundary.
- Charney--Davis strict hyperbolization turns `P` into a locally CAT(-1) space `hP` with the same links. `M` is `hP` with a
  small ball around each cone point replaced by a copy of `N`.
- `M` folds onto one resolved chamber, which maps to `N` and fixes it. This gives (1).
- Collapsing the lifts of `N` in the universal cover of `M` to points gives a CAT(-1) space. If `N` is aspherical, the
  collapse is a homotopy equivalence. This gives (2).
- The 1-skeleton of a triangulation of that space is a hyperbolic graph. It is fine in Bowditch's sense, because nearest-point projection to a
  cone shortens distances and `pi_1(N)` acts properly and cocompactly on the preimage of the boundary. So `pi_1(M)` is
  hyperbolic relative to the copies of `pi_1(N)`, and it is hyperbolic if `pi_1(N)` is. This gives (4).

**How far read.** The introduction and the part of Section 7 that proves (1) to (4). The appendix, which proves (6), was not
read. Part (6) is not used in `closed-aspherical-hyperbolic-nonsofic-manifolds`.
