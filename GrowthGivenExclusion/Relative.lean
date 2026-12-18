import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformConvergence
import GroupApproximation.Growth.Frame.Statement

/-!
# Growth from every start, given the convergence of the exclusion process

**This is not a full proof of the limit.**  The theorem is relative to the convergence of the
exclusion process to a common limit (`ExclusionLimit`): A. Aggarwal, I. Corwin, M. Hegde,
arXiv:2412.18117, Theorem 2.10.  That theorem is a hypothesis here; nothing in this package or in
the library proves it.

`SameLimit`: given it, rules with window moves of any size and at any rate have the same limit, from
every start of linear growth, jointly at finitely many places and times.  What is proved without a
hypothesis is in the library, see `GroupApproximation.Growth.Frame.Statement`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth

/-! ## Theorem B: the limit, relative to the limit of the exclusion processes -/

/-- The rescaled height, with the scaling of arXiv:2412.18117 for the velocity `0` and `ε = 2 / T`,
at the place `p.1` and the time `p.2`:
`-(T/2)^(-1/3) * (h_{tT}(2 x (T/2)^(2/3)) - t T / 2)`, read at the nearest site on the left. -/
noncomputable def rescaled (T : ℝ) (X : ℝ≥0 → Front) (p : ℝ × ℝ) : ℝ :=
  -((T / 2) ^ (-(1 / 3) : ℝ) *
    (X (p.2 * T).toNNReal ⌊2 * p.1 * (T / 2) ^ (2 / 3 : ℝ)⌋ - p.2 * T / 2))

/-- The starts `h n`, rescaled with the times `T n → ∞`, converge to `f` uniformly on compact sets,
and all lie between two lines `± A (1 + |x|)`. -/
structure StartsConverge (T : ℕ → ℝ) (h : ℕ → Front) (f : C(ℝ, ℝ)) : Prop where
  times : Tendsto T atTop atTop
  bound : ∃ A : ℝ, ∀ n x, |rescaled (T n) (fun _ ↦ h n) (x, 0)| ≤ A * (1 + |x|)
  conv : ∀ B : ℝ, TendstoUniformlyOn (fun n x ↦ rescaled (T n) (fun _ ↦ h n) (x, 0)) (⇑f) atTop
    (Icc (-B) B)

/-- `limit f pts` is the limit law of the rescaled heights at the finitely many places and times
`pts`, for all rules with the rates `1 + c`, `c`, `k`, where `(c, k)` is in `S`, and for all starts
that converge to `f`. -/
def HasLimit (m : ℕ) (S : Set (ℝ × ℝ))
    (limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)) : Prop :=
  ∀ q ∈ S, ∀ (f : C(ℝ, ℝ)) (T : ℕ → ℝ) (h : ℕ → Front), StartsConverge T h f →
    ∀ (n : ℕ) (pts : Fin n → ℝ × ℝ), (∀ i, 0 < (pts i).2) →
      ∀ (Ω : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (P : ∀ j, Measure (Ω j))
        (X : ∀ j, ℝ≥0 → Ω j → Front), (∀ j, GrowsFrom (P j) m q.1 q.2 (h j) (X j)) →
        ∀ g : BoundedContinuousFunction (Fin n → ℝ) ℝ,
          Tendsto (fun j ↦ ∫ ω, g (fun i ↦ rescaled (T j) (fun t ↦ X j t ω) (pts i)) ∂(P j)) atTop
            (𝓝 (∫ z, g z ∂(limit f n pts : Measure (Fin n → ℝ))))

/-- **Hypothesis from the literature.**  The exclusion processes with rates `1 + c` and `c`, for
all fixed `c ≥ 0`, have a common limit from every start of linear growth.  This is A. Aggarwal, I.
Corwin, M. Hegde, arXiv:2412.18117, Theorem 2.10, for the velocity `0`; there the limit is
identified: it is the KPZ fixed point started from `f`.  Here only its existence and its
independence of `c` are used.  Nothing in this package or in the library proves it.  It follows from
its case of a single `c`, for instance `c = 0` (`exclusionLimit_of_one` in `OneParameter.lean`).

The scaling is that of their theorem at density `1/2`: their step is `0` or `-1`, a particle is a
step down here, their asymmetry is `q = c / (1 + c)`, their time is `1 + c` times ours, and their
parameter is `2 / T`.  Three small steps lie between the two texts.
* Their parameter goes to `0` through all values, here through a sequence.
* They speak of the process that is built from Poisson clocks, here of every process that solves the
  martingale problem `GrowsFrom`.  All of these have the same law (`BoxesFollow` with `k = 0`),
  and the process built from the clocks is one of them (`LineExists` builds it).
* They start at times `s > 0`; the clocks are homogeneous in time, so this is the same as a start
  at `0`.  They interpolate between the sites in another way, which changes the rescaled heights by
  at most `(T / 2) ^ (-1 / 3)`. -/
structure ExclusionLimit where
  /-- the limit law, for a start and for finitely many places and times -/
  limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)
  /-- it is the limit for every fixed asymmetry -/
  hasLimit : HasLimit 0 {q | 0 ≤ q.1 ∧ q.2 = 0} limit

/-- **Theorem B, relative to `ExclusionLimit`.**  Windows of any size, drawn anew at any rate, do
not change the limit of the exclusion process, from any start of linear growth, at finitely many
places and times jointly. -/
def SameLimit : Prop :=
  ∀ (H : ExclusionLimit) (m : ℕ), HasLimit m {q | 0 ≤ q.1 ∧ 0 ≤ q.2} H.limit

end GroupApproximation.Growth
