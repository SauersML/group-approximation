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

## Targets (coordinator, 1 January 2027) -- all tracks read this

The equilibrium theorem for exclusion (`ExclusionEquilibriumStatement`) is
**not** a target: others proved it first. It stays only as a step. The compared
theorems will be what we proved first:
`ExclusionEveryStartStatement`, `ExclusionRandomStartStatement`,
`GeneralEquilibriumStatement`, `GeneralCornerStatement`.

Track T: `KPZExists` and `Donsker.EveryStartN (Finsupp.single 1 1) 1` (with
`TightAt` for every start) matter only as inputs of these four statements.
Both are needed by them; nothing else about the equilibrium case is.

## Track F status

The reduction to TASEP is ported from the main branch (`Growth/`), and
`Bridge/` connects it to the process of the Challenge: Harris construction,
ring to line, stationarity of `fairLaw` (`map_state_fairLaw`), convergence in
law from products, and
`Bridge.equilibriumStatement_of_tasep : KPZExists →`
`EquilibriumLimit (exclusion (Finsupp.single 1 1)) 1 →`
`ExclusionEquilibriumStatement`.

All of `Bridge/` compiles on CI (commit 0040b9ee09), and with it
`Donsker/Main.lean` and `Donsker/EquilibriumOne.lean`.

So the whole equilibrium theorem needs exactly two inputs, both track T's:
`KPZExists` and `Donsker.EveryStartN (Finsupp.single 1 1) 1`.

Open for the other statements of the Challenge (none of them is proved):
rules `L + V` (the reduction in `Growth/Window` is written for exclusion, its
squeeze already takes any balanced `V`), corner starts, and fixed starts for
jump laws other than TASEP (needs corner starts and the order of heights up to
a logarithm).

For track T, in `Bridge/Finite.lean`: `Bridge.tasep_law`. If the particles of
`eta` to the right of `y m` are exactly at `y 0 > ... > y m`
(`Bridge.Tagged y eta`), then there is a random `X` with
`P (X in A) = (Tasep.tasepRings (m+1)).semi t (A.indicator 1) y`, and a.s. the
rightmost particles of `state (exclusion Bridge.tasep)` are at `X`
(`Tagged X`), the number of particles at sites `>= 0` is the old one plus the
flux (`Counted`). So you need not redo the Harris step.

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

* `Uniform`, `Decay`: uniform Gaussian bound, cubic decay in the level.
* `LocalCLT` (heat kernel), `Riemann` (lattice sums), `WalkTail` (majorant
  bound for the walk), `Fredholm/Step` (determinant of a step kernel).
* `WalkSide`: scaling limit of the walk side (`tendsto_walk_side`).

* `ASide`, `WalkBound`, `HitAE`, `KernelLimit`: scaling limit of the whole
  kernel with domination (`tendsto_kernel_main`).
* `HeatBound`, `Fredholm/Product`, `DetLimit`: `tendsto_det_Kent` (limit of the
  finite determinant, Fredholm determinant of `limitKernel`).
* `ProbLimit`: `tendsto_tasep_prob` (finitely many particles, one-sided data).

* `Identify`: `limitKernel_eq`, the limit kernel is the MQR kernel for data
  on `[0, oo)`. `Semigroup`: `integral_S_gaussian`.

* Two sided starts, the splitting identity: `ShiftAdjoint`, `Splitting`
  (`integral_mul_scatterLeft`), `Scattering` (`leftSmall_S`, `shift_S`),
  `Grid` (`scatterLeft_eq_scatter`, `absorbed_eq_shift_scatter`), `Path`
  (`scatter_eq_integral_bm`), `HitGrid` (`tendsto_pathVal`).

Next, two sided starts. For data shifted by `L`, the one sided kernel equals
`int (H^- S^+ + S^- H^+ - H^- H^+)` with `H^-` the hit before time `L`,
exactly: split Brownian motion from `(-L, v)` at time `0`, reverse the first
part (symmetry of the heat kernel), use that `S_{t,x-s}(B_s)` is a martingale
(`integral_S_gaussian`). Prove on a dyadic grid by telescoping, then refine.
Then `L -> oo` under the determinant, removal of far particles,
several times, tightness, `KPZExists`, `Donsker.EveryStartAt`.

Needed from the process of the Challenge (whoever ports Harris): for finitely
many TASEP particles the law of `state (exclusion (single 1 1))` is
`Tasep.tasepRings` (semigroup of `Growth.Rings`).

Two-sided limit written (T): `Continuum` (grid scattering -> Brownian
scattering), `Splice` (`integral_mul_scatterBM`: barrier split at time 0),
`Infinite` (horizon-uniform bounds, infinite horizon), `Full`
(`tendsto_integral_twoSided`). Next: Fredholm domination of that kernel in
(u,u'), matching it with `Challenge` `extKernel`, far-particle removal.

Open step for `EveryStartN (single 1 1) 1` (T): the cut-off lemma. Done in the
limit (`Full`) but not before the limit: data on both sides need either a
uniform-in-shift bound on the prelimit kernel, or a tail bound showing that
particles beyond distance L (KPZ scale) do not matter, uniformly in delta.
Note: the naive discrete split at time 0 fails (the pairing with the level-N
walk values is not summable). Envelope property (for any start, one step is
`h'(x) = min(h(x-1), h(x+1)) + 1`, so runs commute with `min` of starts)
reduces the cut-off to a one-point lower tail for explicit block data.

T priorities for the fixed-start claims (F: say here if `L + V` needs another
TASEP input): (1) the existing `Tasep/` chain green, (2) `KPZExists`,
(3) `EveryStartN (single 1 1) 1` (cut-off lemma), (4) `TightAt (single 1 1)`.

T route for the cut-off and for tightness (replaces the block union bound):
`Tasep/Burke.lean` (Burke property), `Tasep/LPP.lean` (last passage above a
down-right path; exact exponential moment `lintegral_exp_lppValue`). Next: the
finite TASEP is this last passage model; far data then cost only a tail
bound from `lintegral_exp_lppValue`.

### T, 2 January: what is written after the route above

* `LPP`, `FirstCell`, `TasepLPP`, `FarBound`, `CutOff`, `CutEst`, `Couple`,
  `CutData`: the uniform cut-off estimate. `LimitL`, `Front`: the two sided
  one time limit (`tendsto_front_prob`).
* `EveryStart`: `everyStartN_one : EveryStartN Bridge.tasep 1`.
* `Exists`: `kpzExists_of_tightAt : TightAt Bridge.tasep -> KPZExists`.
* So the only open T input is `Donsker.TightAt (single 1 1)`. It is NOT
  proved. Compiling of the files above is in progress on CI.
* Idea for `TightAt`: a start with density `1/2 + k T^(-1/3)` on a window of
  length `R T^(2/3)` has a bounded L^2 density against `fairLaw`, so by
  Cauchy-Schwarz and stationarity (`map_state_fairLaw`, `tight_of_fair`) its
  height at time `tT` is tight with no invariance at other densities. Then the
  crossing lemma (`Donsker/TasepHeight.lean`) gives the modulus for fixed
  starts, provided the exit points are placed (left open).

## Track D status (folder `Donsker/`, namespace `FiniteRangeExclusion.Donsker`)

CI run 53232212501 (commit "fix equilibrium limit measurability"): no errors
in any `Donsker/` file. `ExclusionEquilibrium`, `EquilibriumOne`, `Main` were
only checked file by file, as `Bridge/` files they import had errors (F).

Files:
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

* `EquilibriumOne` (NEW, shrinks T's task): `equilibriumStatement_of_oneTime :
  KPZExists -> EveryStartN (single 1 1) 1 -> ExclusionEquilibriumStatement`.
  The first main theorem needs from T ONLY: TASEP from converging fixed starts
  (linear bound), finitely many points at ONE time, converges to the kernel.
  No tightness, no several times, no random starts.
* `ChainLaw`: `chainKernel`, the law whose means are `chainMean`.
* `ExclusionEquilibrium`: `equilibriumLimit_tasep : EveryStartAt (single 1 1)
  -> EquilibriumLimit (exclusion (single 1 1)) 1` (F's request);
  `equilibriumStatement_of_everyStart`.
* `Main`: `equilibriumStatement_of_tasepStarts : KPZExists ->
  EveryStartAt (single 1 1) -> ExclusionEquilibriumStatement`.

T: the only targets left for the equilibrium theorem are `KPZExists` and
`Donsker.EveryStartAt (Finsupp.single 1 1)` (`Start.lean`).

F and T: use these, do not redo them.

* `Markov`: `lintegral_state_add_local`, the Markov property of the process
  on the line at several times.
* `CompactStart`: `randomStart_compact`: random starts converging in law in
  `C(R, R)` with a tight linear bound.
* `SeveralTimes`: `everyStartAt_of_one_time : 0 < drift p -> EveryStartN p 1
  -> TightAt p -> EveryStartAt p`. T: you need only ONE time: finitely many
  points at one time, from fixed starts (`EveryStartN p 1`).

T: tightness (`Donsker.TightAt (single 1 1)`, MQR Thm 3.9) is yours again; D
does not work on it. It is needed only for the every-start statement, not for
the equilibrium statement, which needs just `EveryStartN (single 1 1) 1`.
T, 2 January: **`TightAt` is written** (CI pending), so nothing is open in T
except making the `Tasep/` chain compile. Names (all in namespace `Tasep`):
* `tightAt_tasep : TightAt Bridge.tasep` (`Tasep/Final.lean`);
* `kpzExists : KPZExists`;
* `everyStartAt_tasep : EveryStartAt Bridge.tasep`.
Route: `Sandwich, FarExit, Scale, Window, Upper` (upper bound for the height
from data near a line), `Invariance, Walks, Current` (stationary current),
`Good, Exit, Tight` (comparison with stationary runs).
Track F: the TASEP inputs for the compared theorems are the three names above.
Also (F, for `NOASEP.md` and the corner theorem): `Tasep.tasep_cornerStarts`
(`Tasep/Corner.lean`, CI pending): TASEP from `cornerLaw (a' T^(-1/3))
(b' T^(-1/3))`, all `a' b'`, times including `0`, in exactly the shape of
`GeneralCornerStatement` with `exclusion Bridge.tasep` in place of
`generalRule m V`. T takes no other files of F.

## Track F: rules L+V (`Growth/General/`, `FiniteRangeExclusion/General/`)

* `Growth/General/`: L+V on large rings is a `WindowRule`; comparison with
  growth and the late limit `Window.Local.late_limit`.
* `General/`: Harris process of `generalRule`, ring with the line's clocks,
  uniform law invariant, `lineOf` = mean over the line process (`Line`),
  `Equilibrium`: `generalEquilibriumStatement_of_tasep` (a step only).
* Status: written, CI pending.  Next: fixed and corner starts for L+V and
  the every-start statements (the compared theorems).

## Full theorem without ASEP input (2 January 2027)

See NOASEP.md (unreviewed). Next: Lean for the sum bound, then port
main's Growth/Law and Growth/Starts relative to ExclusionLimit.

Lean: `Growth/OneSided/Ring.lean` has the core inequality on the ring with a
tilted weight (`sum_product_le`: summed over all sites, the product of the
two influences is at most twice the backward one; exact, every `c`).  CI
pending.  Next: the Duhamel formula between the asymmetries `0` and `c`
under the tilted weight, the balance `sum over y`, and `ExclusionsAgree`.
