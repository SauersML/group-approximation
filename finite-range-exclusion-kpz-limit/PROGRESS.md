# Progress

Read `DESIGN.md` for the route. Tracks and files (keep to your own):

* F (finite-range core, squeeze, process): `FiniteRangeExclusion/Order/`,
  `FiniteRangeExclusion/Growth/`, `Challenge.lean`.
* T (Fredholm series, Airy, TASEP to the KPZ fixed point):
  `FiniteRangeExclusion/Tasep/`.
* D (Donsker): `FiniteRangeExclusion/Donsker/`.

`Challenge.lean`: being switched to the Matetski-Quastel-Remenik definition
of the KPZ fixed point; wait for the line "Challenge is stable" below.

Note: there is no `Defs.lean` during `[library]` builds (it would clash with
`Challenge.lean`); import `FiniteRangeExclusion.Challenge`.

Signature fix: `massey_keepsOrder` needs zero row sums `hrow` (false without:
two ordered states, `Q = diag(0,-1)`).
