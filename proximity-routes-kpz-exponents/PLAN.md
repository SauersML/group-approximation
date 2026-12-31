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
* B. Geometry: inclusions RNG, template, Gabriel, Delaunay (done); empty disc (1.1) (template done,
  Delaunay open); edges do not cross (planarity); routes (partly done); a shortest route exists.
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
