import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.Moments.Basic

/-!
# From exponential moments to tails

Let the exponential moments of a random variable `X` be at most those of a Poisson process with rate
one at the time `T`, moved to the mean `m`: the mean of `exp (θ * X)` is at most
`exp (θ * m + T * (exp θ - 1 - θ))` for `|θ| ≤ 1`.  Then for `s ≤ T` the probability that `X`
differs from `m` by at least `s` is at most `2 * exp (-(1 / 4 * s ^ 2 / T))`
(`measureReal_abs_ge_le`).

The heights of K-exclusion satisfy this bound for the exponential moments (`semi_exp_height_le`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace GroupApproximation.KExclusion.Price

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {m T s : ℝ}

theorem measureReal_abs_ge_le [IsFiniteMeasure μ] (hT : 0 < T)
    (hi : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * X ω)) μ)
    (h : ∀ θ : ℝ, |θ| ≤ 1 →
      ∫ ω, Real.exp (θ * X ω) ∂μ ≤ Real.exp (θ * m + T * (Real.exp θ - 1 - θ)))
    (hs : 0 ≤ s) (hsT : s ≤ T) :
    μ.real {ω | s ≤ |X ω - m|} ≤ 2 * Real.exp (-(1 / 4 * s ^ 2 / T)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = s / (2 * T) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθT : s = 2 * (θ * T) := by
    rw [hθ, div_mul_eq_mul_div, mul_div_mul_right _ _ hT.ne']
    ring
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hθa : |θ| ≤ 1 := by rwa [abs_of_nonneg hθ0]
  have hθ2 : T * θ ^ 2 = 1 / 4 * s ^ 2 / T := by
    rw [eq_div_iff hT.ne', hθT]
    ring
  have hθs : θ * s = 2 * (1 / 4 * s ^ 2 / T) := by
    rw [← hθ2, hθT]
    ring
  -- both signs of the parameter
  have h1 : ∀ η : ℝ, |η| = θ → T * (Real.exp η - 1 - η) ≤ 1 / 4 * s ^ 2 / T := by
    intro η hη
    have h2 : Real.exp η - 1 - η ≤ η ^ 2 :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hη.trans_le hθ1))
    have h3 := mul_le_mul_of_nonneg_left h2 hT.le
    rwa [← sq_abs, hη, hθ2] at h3
  have h2 : μ.real {ω | m + s ≤ X ω} ≤ Real.exp (-(1 / 4 * s ^ 2 / T)) := by
    refine (measure_ge_le_exp_mul_mgf (m + s) hθ0 (hi θ)).trans ?_
    refine (mul_le_mul_of_nonneg_left (h θ hθa) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h3 := h1 θ (abs_of_nonneg hθ0)
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : μ.real {ω | X ω ≤ m - s} ≤ Real.exp (-(1 / 4 * s ^ 2 / T)) := by
    refine (measure_le_le_exp_mul_mgf (m - s) (neg_nonpos.2 hθ0) (hi (-θ))).trans ?_
    refine (mul_le_mul_of_nonneg_left (h (-θ) (by rwa [abs_neg])) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h4 := h1 (-θ) (by rw [abs_neg, abs_of_nonneg hθ0])
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : {ω | s ≤ |X ω - m|} ⊆ {ω | m + s ≤ X ω} ∪ {ω | X ω ≤ m - s} := by
    intro ω hω
    have h5 : s ≤ |X ω - m| := hω
    rcases le_abs.1 h5 with h6 | h6
    · have h7 : m + s ≤ X ω := by linarith
      exact Or.inl h7
    · have h7 : X ω ≤ m - s := by linarith
      exact Or.inr h7
  refine (measureReal_mono h4).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end GroupApproximation.KExclusion.Price
