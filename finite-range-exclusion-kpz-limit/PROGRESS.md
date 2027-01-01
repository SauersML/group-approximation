# Progress

Read `DESIGN.md` for the route. Tracks and files (keep to your own):

* F (finite-range core, squeeze, process): `FiniteRangeExclusion/Growth/`,
  `Challenge.lean` (and a new `Bridge/`).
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

## Track F status

The repository's main branch already proves the whole reduction to TASEP
(strong window move, small perturbations keep order, comparison with no error
term, analytic continuation): `late_limit_given_growth_limit`. It is ported to
Lean 4.37 in `Growth/` (namespace `FiniteRangeExclusion.Growth`); the earlier
`Order/` files duplicated it and are gone. Form of the input it needs:
`Growth.Window.lineProduct (Finsupp.single 1 1) R P` converges as `R -> oo`
(products of bounded Lipschitz functions of rescaled centred heights, from
equilibrium, as limits over rings).

Next: `Bridge/`: rings to `state` (Harris), and that form to
`EquilibriumLimit`.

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

* `Tasep/Steep.lean`: both kernel factors are one integral `core`; steepest
  descent `Scaling.tendsto_core_S`, uniform bound `norm_core_le`.
* `Tasep/WalkKernel.lean`: `det (1 - Kfin) = det (1 - Kt)`, `Kt` = sum of
  `Afun * walkSum` minus geometric transition probabilities.
* `Tasep/WalkExpect.lean`, `Hitting.lean`, `ContinuousMapping.lean`,
  `WalkLimit.lean`: the walk expectation converges to the Brownian hitting
  expectation (`tendsto_walkSum`, for a.e. level; uses Donsker of track D).

Next: limit of `Kt` (Riemann sum over `w`, dominated), Fredholm limit;
two sided form with `extKernel`; general starts; tightness; `KPZExists`.

Needed from the process of the Challenge (whoever ports Harris): for finitely
many TASEP particles the law of `state (exclusion (single 1 1))` is
`Tasep.tasepRings` (semigroup of `Growth.Rings`).

## Track D status (folder `Donsker/`, namespace `FiniteRangeExclusion.Donsker`)

All green on CI (commit 28c3ab9aa6) except `Stationary`, just added:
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

* `Equilibrium`: `IsBrownianLaw.unique`; `equilibrium_of_randomStart`
  (fair start, finitely many times and places, limit from any `β`).
* `FunctionalLimit`: `convLaw_of_fdd_of_modulus` (values at finitely many
  points + tight moduli give convergence in law in `κ → C(ℝ, ℝ)`).
* `Tightness`: `tight_of_fluct`, `donsker_continuous`.
* `Stationary`: `tight_of_fair` (heights whose configuration has the fair law
  are tight); `equilibrium_of_fdd` (first part of `EquilibriumLimit` from
  stationarity of `fairLaw` and convergence at finitely many points).

F: to reach `EquilibriumLimit` you need only those two hypotheses of
`equilibrium_of_fdd`. T: a Skorokhod representation is not needed, use
`tendsto_integral_of_continuous_convergence` (`Approx`).

F and T: use these, do not redo them.
