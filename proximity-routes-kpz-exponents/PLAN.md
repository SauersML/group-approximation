# Plan

Target: `kpz_exponents` and `exists_poissonProcess` in `ProximityRoutesKPZ/Challenge.lean`.

Sources (branch `main`): `research/shortest-routes-in-proximity-networks-have-kpz-proof.md`
(four chapters), `research/proximity-network-routes-are-at-most-linear-proof.md`,
`papers/proximity-routes/proximity-routes.tex`.

## Outside inputs, and why there is no conditional fallback

The written proof uses only its own Theorem 1 (linear route lengths, proved in the repository
itself) and textbook probability and plane topology. No deep published theorem is cited, so no part
may be taken as a hypothesis. Everything has to be proved.

## Reuse

Neither Mathlib nor the main library has spatial Poisson processes, Gabriel or Delaunay graphs, or
first-passage percolation on random networks. `GroupApproximation/Growth/Line/Clock.lean` is a
Poisson process on a line only. The percolation folder of anthropics/formal-math is about `Z^d`;
nothing was copied from it. Mathlib gives `poissonMeasure`, `Measure.infinitePi`,
`Measure.ext_of_charFun`.

## Lemma tree (in the order of building)

* A. Poisson process: existence (done); void probability; independence of the restrictions to
  disjoint regions; resampling a disc; the Mecke formula for tuples (needed for chains).
* B. Geometry: inclusions RNG, template, Gabriel, Delaunay (done); empty disc (1.1) (done); edges do not cross (planarity); routes (partly done); a shortest route exists (done).
* C. Linear bound (Part 1): descending chains (Mecke), good squares, the region, the forest of
  useful pairs (Lemma 3), holes of a connected set of squares.
* D. Chapter 1: rho(q) (Lemma 2.1), good squares, fences (Lemma 4.1, needs a Jordan curve for
  polygons), I(q), the cut map, contacts, Proposition 8.1.
* E. Chapter 2: sub-exponential norms, concentration by exploration, limit shape, `mu > 1`,
  records.
* F. Chapter 3: contacts with similar times are close (non-planarity of K_{3,3}), recursion, upper
  bound.
* G. Chapter 4: lower bound, wandering (Berry-Esseen is used in Theorem 7.1; Mathlib has no
  Berry-Esseen theorem, so it must be proved or replaced), two vertices at distance r.

## Missing from Mathlib

Planar Poisson processes and the Mecke formula; Jordan curve theorem and planarity of K_{3,3};
Berry-Esseen; concentration inequalities for explorations. This is a very large development
(tens of thousands of lines).

## Chapter 2 of the written proof, split into lemmas

Folder `ProximityRoutesKPZ/Ch2/`. "done" means it has a proof with no `sorry`.

Tools
* T1 exponential norms `|X|_1` (`ExpNorm.lean`): monotone, triangle, maximum of N, tail, from a
  moment bound, from a linear tail bound, attained. (done)
* T2 rotations; the law of `T(x,y)` depends on `|x-y|` (`Deviation.lean`, `map_T_eq`). (done)
* T3 Efron-Stein (`EfronStein.lean`). (done)
* T4 records: `R`, `w`, `R(t) = o(t)`, existence of records, iteration of Proposition 3.3, growth of
  the maximum across record-free dyadic intervals (`Records.lean`). (done)

Section 1: (1.1) for all vertices of two cells (needs the region of `LinearBound.lean` opened up);
local errors `e(q)`, (1.2); the event `N_a(x)`: locality and `P(N_a^c) <= C a^C e^(-ca)`.

Section 2: `q(s)` finite and `<= C s`, `E T_s >= s` (done, `exists_expBound_dev`, `exists_mu_dev`);
`T_s/s -> 1` in probability and `q(s) = o(s)` (subadditive ergodic theorem, not in Mathlib: use the
localized costs of `N_a` and independence); (2.1) short connections by halving; first bound;
(2.2), (2.3) by cuts, cells and Hölder over residue classes; Lemma 2.1; Lemma 2.2 (tube).

Section 3: interpolated fields `D^L_(u,v)`; Lemma 3.1 compactness (tightness in `C`, Prokhorov,
Arzelà-Ascoli) and items 1-3; Lemma 3.2; Proposition 3.3 (uses T3, T4).

Section 4: Lemma 4.1, Lemma 4.2 (shape). Section 5: Lemma 5.1 (directions), Corollary 5.2.
Section 6: certified routes, Lemma 6.1, Lemma 6.2. Section 7: Lemma 7.0 (done,
`MuGtOne.lean`), Proposition 7.1 (fast discs), Corollary 7.2 (from T4, 7.1, 3.3).
