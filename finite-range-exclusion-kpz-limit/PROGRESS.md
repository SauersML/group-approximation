# Progress

Read `DESIGN.md` for the route. Tracks and files (keep to your own):

* F (finite-range core, squeeze, process): `FiniteRangeExclusion/Order/`,
  `FiniteRangeExclusion/Growth/`, `Challenge.lean`.
* T (Fredholm series, Airy, TASEP to the KPZ fixed point):
  `FiniteRangeExclusion/Tasep/`.
* D (Donsker): `FiniteRangeExclusion/Donsker/`.

**Challenge is stable** (it compiles). The KPZ fixed point is MQR's.
Targets: track T proves `KPZExists` (`airy`, `sKernel`, `hitKernel`,
`extKernel`, `fredholm`, `IsKPZKernel`, `IsBrownianLaw` are the definitions to
use) and TASEP (`exclusion (Finsupp.single 1 1)`) convergence to
`pathMeanFrom κ`, from fixed starts (`ExclusionEveryStartStatement` shape).
Track D's consumers: `EquilibriumLimit`, `ExclusionRandomStartStatement`.

Note: there is no `Defs.lean` during `[library]` builds (it would clash with
`Challenge.lean`); import `FiniteRangeExclusion.Challenge`.

Signature fix: `massey_keepsOrder` needs zero row sums `hrow` (false without:
two ordered states, `Q = diag(0,-1)`).

## Track T status (folders `Fredholm/`, `Tasep/`)

Route: Schuetz, then Borodin-Ferrari-Prahofer-Sasamoto, then the
Matetski-Quastel-Remenik random walk kernel, then the scaling limit.
No trace class theory: Fredholm's series with Hadamard's bound.

Done:
* `Fredholm/Series.lean`: `fredholmDet`, Hadamard, summability, continuity
  under dominated pointwise convergence (`Dominated`, `tendsto_fredholmDet`).
* `Tasep/AiryKernel.lean`: contour integrals `S t x u`, independence of the
  line, Gaussian bound `abs_S_le`.
* `Tasep/Bridge.lean`: `airy x = S 1 0 x`, `sKernel t x v u = S t x (u - v)`.
* `Tasep/SchutzF.lean`, `Tasep/Schutz.lean`: Schuetz's formula `D` (forward
  equation, initial condition, no particle left of its start).

* `Tasep/Rapid.lean`, `Andreief.lean`, `Sasamoto.lean`, `SasamotoSum.lean`:
  Sasamoto's triangular array identity.
* `Tasep/FiniteKernel.lean`, `TasepKernel.lean`: sum of Schuetz over a region
  is `det (1 - Kfin)` (BFPS as a finite matrix).
* `Tasep/Process.lean`: the chain `tasepRings` (on `Growth.Rings`) has Schuetz
  transition probabilities; `tasep_prob_eq_det`.
* `Tasep/Poly.lean`, `Biorth.lean`, `MQRKernel.lean`, `KernelEq.lean`:
  biorthogonal polynomials and the random walk form of the kernel (`Kfin_eq`).
* `Fredholm/Discrete.lean`: finite determinant = Fredholm series; change of
  measure.
* `Tasep/Contour.lean`: `F (-k)` and `Sbar` as integrals over circles.

Next: steepest descent to `sKernel`; walk hitting to Brownian hitting; kernel
limit; general starts; tightness; several times; `KPZExists`.

Needed from the process of the Challenge (whoever ports Harris): for finitely
many TASEP particles the law of `state (exclusion (single 1 1))` is
`Tasep.tasepRings` (semigroup of `Growth.Rings`).

## Track D status (folder `Donsker/`, namespace `FiniteRangeExclusion.Donsker`)

Written (CI is being made green):
* `Approx`: `ConvLaw`, approximation theorem (Billingsley 3.2), extended
  continuous mapping with bounded conditional expectations.
* `Maximal`, `Weighted`, `Walk`: `donsker` (two-sided, weighted norm, any iid
  steps with a fourth moment).
* `Brownian`: `exists_standardBM`, `donsker_brownian`.
* `Law`: `exists_isBrownianLaw`, `exists_isBrownianReal` (last two parts of
  `KPZExists`).
* `Measurable`: `measurable_state` (state is measurable in start and marks).
* `Start`: `randomStart_of_everyStart :
  ExclusionEveryStartStatement → ExclusionRandomStartStatement`.

F and T: use these, do not redo them.
