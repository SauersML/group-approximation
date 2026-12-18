import GroupApproximation.Growth.Exact.Main
import GroupApproximation.Growth.Exact.Weights
import GroupApproximation.Growth.Frame.MainLimit

/-!
# One exclusion process decides the limit

`exclusions_agree` compares exclusion processes with different parameters from corner starts.  With
the passage from corners to every start (`Starts.startsNear`) this gives the following, for every
number `c₀ ≥ 0`, for instance `c₀ = 0`, the process in which minima rise and nothing falls.

* `hasLimit_exclusions`: if the exclusion process with the one parameter `c₀` has a limit from every
  start of linear growth, then the exclusion process with any fixed `c ≥ 0` has the same limit.
* `hasLimit_all`: and so has every rule with window moves.

**Both are relative to the limit for `c₀`**, which is the argument `H`.  For `c₀ = 0` it is a
theorem of the literature on the totally asymmetric process; it is not proved here.
-/

set_option autoImplicit false

open MeasureTheory

namespace GroupApproximation.Growth

variable {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)} {c₀ : ℝ}

/-- **All exclusion processes have the limit of one of them**, relative to the limit of that one. -/
theorem hasLimit_exclusions (h₀ : 0 ≤ c₀) (H : HasLimit 0 {(c₀, 0)} limit) :
    HasLimit 0 {q | 0 ≤ q.1 ∧ q.2 = 0} limit := by
  rintro ⟨c, k⟩ ⟨hc, hk⟩
  change 0 ≤ c at hc
  change k = 0 at hk
  subst hk
  have hW : Starts.WeightsNear c 0 c₀ := fun m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ ↦
    Exact.weightsMeet_of test_rises Corner.converges exclusions_agree m a b c c₀ τ y f l Ψ hab hc h₀
      hL hf hτ hl hΨ
  have hS : Starts.StartsNear c 0 c₀ :=
    Starts.startsNear keeps_rising test_rises lineExists boxesFollow hc le_rfl h₀ hW H
  exact hasLimit_of_near H h₀ hS lineExists 0 (c, 0) (Set.mem_singleton _)

/-- **All rules of the family have the limit of one exclusion process**, relative to the limit of
that one: windows of any size, drawn anew at any rate, and any fixed `c ≥ 0`. -/
theorem hasLimit_all (h₀ : 0 ≤ c₀) (H : HasLimit 0 {(c₀, 0)} limit) (m : ℕ) :
    HasLimit m {q | 0 ≤ q.1 ∧ 0 ≤ q.2} limit :=
  sameLimit ⟨limit, hasLimit_exclusions h₀ H⟩ m

end GroupApproximation.Growth
