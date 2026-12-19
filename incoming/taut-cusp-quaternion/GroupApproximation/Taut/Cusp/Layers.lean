import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A function that grows more slowly than the measure decreases is in `L ^ r`

Let a space of finite measure be the union of measurable sets `A 0, A 1, …`, let the measure of the
complement of `A n` be at most `B exp (-Q n)`, and let `f` be at most `M exp n` on `A n`. Then `f`
is in `L ^ r` for `0 < r < Q` (`memLp_of_layers`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GroupApproximation.Taut.Cusp

variable {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]

theorem memLp_of_layers [IsFiniteMeasure ν] {f : α → E} (hf : AEStronglyMeasurable f ν)
    {r Q M : ℝ} (hr : 0 < r) (hrQ : r < Q) (hM : 0 ≤ M) {A : ℕ → Set α} (hA : ∀ x, ∃ n, x ∈ A n)
    (hAm : ∀ n, MeasurableSet (A n)) (hfA : ∀ n, ∀ x ∈ A n, ‖f x‖ ≤ M * Real.exp n) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hν : ∀ n : ℕ, ν (A n)ᶜ ≤ B * ENNReal.ofReal (Real.exp (-(Q * n)))) :
    MemLp f (ENNReal.ofReal r) ν := by
  classical
  refine ⟨hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ n, b n = (M * Real.exp (n + 1)) ^ r := ⟨_, fun _ => rfl⟩
  have hpt : ∀ x, ‖f x‖ₑ ^ r ≤ ENNReal.ofReal (M ^ r) +
      ∑' n, (A n)ᶜ.indicator (fun _ => ENNReal.ofReal (b n)) x := fun x => by
    have h1 : ∀ n : ℕ, x ∈ A n → ‖f x‖ₑ ^ r ≤ ENNReal.ofReal ((M * Real.exp n) ^ r) :=
      fun n hn => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) (hfA n x hn) hr.le)
    have h2 := Nat.find_spec (hA x)
    rcases h3 : Nat.find (hA x) with _ | m
    · rw [h3] at h2
      have h4 := h1 0 h2
      rw [Nat.cast_zero, Real.exp_zero, mul_one] at h4
      exact h4.trans le_self_add
    · rw [h3] at h2
      have h4 := h1 (m + 1) h2
      have h5 : x ∈ (A m)ᶜ := Nat.find_min (hA x) (by rw [h3]; exact Nat.lt_succ_self m)
      have h6 : (A m)ᶜ.indicator (fun _ => ENNReal.ofReal (b m)) x = ENNReal.ofReal (b m) :=
        indicator_of_mem h5 _
      rw [Nat.cast_succ, ← hb, ← h6] at h4
      exact h4.trans ((ENNReal.le_tsum (f := fun n =>
        (A n)ᶜ.indicator (fun _ => ENNReal.ofReal (b n)) x) m).trans le_add_self)
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum fun n =>
    (measurable_const.indicator (hAm n).compl).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (r - Q) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    linarith
  have hterm : ∀ n : ℕ, ∫⁻ x, (A n)ᶜ.indicator (fun _ => ENNReal.ofReal (b n)) x ∂ν ≤
      B * ENNReal.ofReal (M ^ r * Real.exp r * q ^ n) := fun n => by
    have h1 : b n * Real.exp (-(Q * n)) = M ^ r * Real.exp r * q ^ n := by
      rw [hb, Real.mul_rpow hM (Real.exp_pos _).le, ← Real.exp_mul, hq, ← Real.exp_nat_mul,
        mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have h2 : 0 ≤ b n := by
      rw [hb]
      exact Real.rpow_nonneg (mul_nonneg hM (Real.exp_pos _).le) r
    rw [lintegral_indicator_const (hAm n).compl, ← h1, ENNReal.ofReal_mul h2]
    refine (mul_le_mul_right (hν n) (ENNReal.ofReal (b n))).trans_eq ?_
    ring
  refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hB.lt_top
    ((summable_geometric_of_lt_one hq0 hq1).mul_left _).tsum_ofReal_lt_top

end GroupApproximation.Taut.Cusp
