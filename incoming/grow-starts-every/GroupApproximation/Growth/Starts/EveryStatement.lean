import GroupApproximation.Growth.Frame.Relative
import GroupApproximation.Growth.Law.CornerStatement

/-!
# From corners to every start of linear growth: statement

`StartsAgree`: along starts that converge after rescaling, windows of any size, drawn anew at any
rate, do not change the means of increasing test functions at finitely many times.

It is proved in `Every.lean` **relative to `ExclusionLimit`**, the convergence of the exclusion
process, which is a theorem of the literature and is not proved here.  The passage from corners to a
given start (`Encloses`) needs no such hypothesis.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Starts

open Law

/-- The unit of height at the time `T`.  Places have the unit `scale T ^ 2`, and `T` itself is
`2 * scale T ^ 3`. -/
noncomputable def scale (T : ℝ) : ℝ :=
  (T / 2) ^ (1 / 3 : ℝ)

/-- The mean of a product of test functions along a process: the functions of the list `l`, the
first of them at the time `s * ρ ^ 3`, and `Ψ` at the end. -/
noncomputable def pathMean {Ω S : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → Front)
    (y : S → ℝ) (ρ s : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) : ℝ :=
  ∫ ω, lineChain X (s * ρ ^ 3) (onFronts (place y ρ) ρ s l) (atEnd (place y ρ) ρ s l Ψ) ω ∂P

/-- **Every start.**  Let the starts `h j`, rescaled with the times `T j → ∞`, converge to a
continuous function, with linear growth.  Let `X j` grow from `h j` with window moves at rate `k`,
and `X' j` from the same start without them.  Then the means of increasing test functions at
finitely many times have the same limit. -/
def StartsAgree : Prop :=
  ∀ (m : ℕ) (c k : ℝ), 0 ≤ c → 0 ≤ k → ∀ (f : C(ℝ, ℝ)) (T : ℕ → ℝ) (h : ℕ → Front),
    StartsConverge T h f → ∀ ⦃S : Type⦄ [Fintype S] [Nonempty S] (y : S → ℝ) (τ : ℝ)
      (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ), 0 < τ →
      (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → Law.IsTest Ψ →
      ∀ (Ω Ω' : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ω j)) (_ : ∀ j, MeasurableSpace (Ω' j))
        (P : ∀ j, Measure (Ω j)) (P' : ∀ j, Measure (Ω' j)) (X : ∀ j, ℝ≥0 → Ω j → Front)
        (X' : ∀ j, ℝ≥0 → Ω' j → Front), (∀ j, GrowsFrom (P j) m c k (h j) (X j)) →
        (∀ j, GrowsFrom (P' j) m c 0 (h j) (X' j)) →
        Tendsto (fun j ↦ pathMean (P j) (X j) y (scale (T j)) τ l Ψ -
          pathMean (P' j) (X' j) y (scale (T j)) τ l Ψ) atTop (𝓝 0)

end GroupApproximation.Growth.Starts
