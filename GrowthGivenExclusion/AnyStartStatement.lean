import GroupApproximation.Growth.Corner.BoxStatement
import GrowthGivenExclusion.Relative
import GroupApproximation.Growth.Law.StartCurve

/-!
# Many starts at once, and random starts: statements

`SameLimit` speaks of one sequence of starts that converges after rescaling.  Two consequences:

* `SameLimitControlled`: the comparison holds uniformly for all starts in a compact set of
  continuous functions with a common linear bound.  So it also holds for random starts if, for
  every `η > 0`, their curves lie in one such set, with fixed `A` and `δ`, up to the probability
  `η`.
* `SameLimitWalks`: the start is made of two random walks, one on each side of the site `0`.  With
  the slopes `0` this is the growth from equilibrium between the sites `-N` and `N`, for every `N`.

Both are **relative to `ExclusionLimit`**, the convergence of the exclusion process: A. Aggarwal,
I. Corwin, M. Hegde, arXiv:2412.18117, Theorem 2.10.  It is a hypothesis here and is not proved.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BoundedContinuousFunction NNReal

namespace GroupApproximation.Growth.Law

/-- The mean of a function of the rescaled heights at finitely many places and times. -/
noncomputable def meanAt {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : ℝ≥0 → Ω → Front) (T : ℝ) (pts : Fin n → ℝ × ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) : ℝ :=
  ∫ ω, g (fun i ↦ rescaled T (fun t ↦ X t ω) (pts i)) ∂P

/-- **Uniformly for all starts in a compact set.**  From every start `h` whose curve on the scale
`ρ` has at most the linear growth `A` and the moduli of continuity `δ`, window moves with the rate
`k ≥ 0` change the mean of `g` by at most `ε`, for all large `ρ`.  The other rates are `1 + c` and
`c` with `c ≥ 0`, and all times in `pts` are positive.

Between two sites the curve has the slope `2 * ρ` or `-2 * ρ`, so `δ i` has to go to `0` fast
enough.  For example, `δ i = 1 / (2 * (i + 1) ^ 2)` and `A = 1` admit the alternating front with the
heights `0` and `1` for every `ρ ≥ 1`. -/
def SameLimitControlled : Prop :=
  ∀ (_ : ExclusionLimit) (m n : ℕ) (c k A ε : ℝ) (δ : ℕ → ℝ) (pts : Fin n → ℝ × ℝ)
    (g : (Fin n → ℝ) →ᵇ ℝ), 0 ≤ c → 0 ≤ k → (∀ i, 0 < δ i) → (∀ i, 0 < (pts i).2) → 0 < ε →
    ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ h : Front, curve ρ h ∈ Controlled A δ →
      ∀ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω)
        (P' : Measure Ω') (X : ℝ≥0 → Ω → Front) (X' : ℝ≥0 → Ω' → Front),
        GrowsFrom P m c k h X → GrowsFrom P' m c 0 h X' →
          |meanAt P X (2 * ρ ^ 3) pts g - meanAt P' X' (2 * ρ ^ 3) pts g| ≤ ε

/-- **From two random walks**, one with the slope `tanh (b / ρ)` to the right and one with the slope
`tanh (a / ρ)` to the left of the site `0`, each with `N` steps.  Window moves with the rate `k ≥ 0`
change the mean of `g`; the mean over the start of the absolute value of this change is at most `ε`,
for all large `ρ` and for every `N`.  The other rates are `1 + c` and `c` with `c ≥ 0`, and all
times in `pts` are positive.  For `a = b = 0` the start is in equilibrium between the sites `-N` and
`N`. -/
def SameLimitWalks : Prop :=
  ∀ (_ : ExclusionLimit) (m n : ℕ) (a b c k ε : ℝ) (pts : Fin n → ℝ × ℝ)
    (g : (Fin n → ℝ) →ᵇ ℝ), 0 ≤ c → 0 ≤ k → (∀ i, 0 < (pts i).2) → 0 < ε →
    ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∀ N : ℕ, 0 < N →
      ∀ (Ω Ω' : Front → Type) (_ : ∀ h, MeasurableSpace (Ω h)) (_ : ∀ h, MeasurableSpace (Ω' h))
        (P : ∀ h, Measure (Ω h)) (P' : ∀ h, Measure (Ω' h)) (X : ∀ h, ℝ≥0 → Ω h → Front)
        (X' : ∀ h, ℝ≥0 → Ω' h → Front), (∀ h, GrowsFrom (P h) m c k h (X h)) →
        (∀ h, GrowsFrom (P' h) m c 0 h (X' h)) →
          ∑' h : Front, (if h 0 = 0 then boxWeight N (a / ρ) (b / ρ) h else 0) *
            |meanAt (P h) (X h) (2 * ρ ^ 3) pts g - meanAt (P' h) (X' h) (2 * ρ ^ 3) pts g| ≤ ε

end GroupApproximation.Growth.Law
