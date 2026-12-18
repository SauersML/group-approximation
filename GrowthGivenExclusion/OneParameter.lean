import GroupApproximation.Growth.Exact.Main
import GrowthGivenExclusion.MainLimit

/-!
# One exclusion process decides the limit

`exclusions_agree` compares exclusion processes with different parameters from corner starts.  With
the passage from corners to every start (`Starts.startsNear`) this gives the following, for every
number `c₀ ≥ 0`, for instance `c₀ = 0`, the process in which minima rise and nothing falls.

* `hasLimit_exclusions`: if the exclusion process with the one parameter `c₀` has a limit from every
  start of linear growth, then the exclusion process with any fixed `c ≥ 0` has the same limit.
* `exclusionLimit_of_one`: so `ExclusionLimit`, the hypothesis of the other theorems of this
  package, follows from its case of one parameter.
* `hasLimit_all`: every rule with window moves has this limit too.

**All three are relative to the limit for `c₀`**, which is the argument `H` and is not proved here.

For `c₀ = 0` this is the convergence of the totally asymmetric process to the KPZ fixed point:
K. Matetski, J. Quastel, D. Remenik, arXiv:1701.00018, Theorem 3.13, at density `1/2` and jointly
for finitely many times.  The differences between that theorem and `H`:

* Starts: theirs are upper semicontinuous with one upper bound of linear growth, and converge in the
  local topology of hypographs.  Uniform convergence on compact sets with one linear bound implies
  this, so the starts of `H` are a special case.  There the height at the site `0` starts at `0`;
  here `h n 0` is subtracted first, and its rescaled value, which tends to `f 0`, is added at the
  end.
* Values: the convergence there is one of functions, in a topology in which the value at a place is
  not continuous.  Their Theorem 3.9, tightness for uniform convergence on compact sets at each
  time, gives the values at finitely many places.
* The small steps listed at `ExclusionLimit`: a sequence of times, every solution of the martingale
  problem, the nearest site.  Their height is minus the height here.

The limit for every fixed `c ≥ 0` is known: A. Aggarwal, I. Corwin, M. Hegde, arXiv:2412.18117,
Theorem 2.10, with `q = c / (1 + c)`; the proof there uses Theorem 3.13 of the first paper.  What is
different here is that only the limit for one `c₀` goes in.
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
    weights_meet m a b c c₀ τ y f l Ψ hab hc h₀ hL hf hτ hl hΨ
  have hS : Starts.StartsNear c 0 c₀ :=
    Starts.startsNear keeps_rising test_rises lineExists boxesFollow hc le_rfl h₀ hW H
  exact hasLimit_of_near H h₀ hS lineExists 0 (c, 0) (Set.mem_singleton _)

/-- `ExclusionLimit` follows from its case of one parameter `c₀`, with the same limit. -/
noncomputable def exclusionLimit_of_one (h₀ : 0 ≤ c₀) (H : HasLimit 0 {(c₀, 0)} limit) :
    ExclusionLimit :=
  ⟨limit, hasLimit_exclusions h₀ H⟩

/-- **All rules of the family have the limit of one exclusion process**, relative to the limit of
that one: windows of any size, drawn anew at any rate, and any fixed `c ≥ 0`. -/
theorem hasLimit_all (h₀ : 0 ≤ c₀) (H : HasLimit 0 {(c₀, 0)} limit) (m : ℕ) :
    HasLimit m {q | 0 ≤ q.1 ∧ 0 ≤ q.2} limit :=
  sameLimit (exclusionLimit_of_one h₀ H) m

end GroupApproximation.Growth
