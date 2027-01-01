/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Improve
public import QuaternionicCayleyMERigidity.Taut.Integrable.Minimal
public import QuaternionicCayleyMERigidity.Taut.Integrable.Start
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Without a large tame scale the displacement has a small tail

`le_of_not_tame`: if `d ^ k * t k` tends to `0` and no scale from `k₀` on is tame with respect to
`a` and `d`, then `t k ≤ a ^ k₀ / a ^ k`. The numbers `a` may be much larger than `d`, and this is
how a moment of small order gives one of order larger than `1` (`exists_section`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic
open scoped Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

theorem le_of_not_tame {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k) (ht1 : ∀ k, t k ≤ 1) {a d : ℝ}
    (hd : 1 ≤ d) (hda : d ≤ a) (hlim : Tendsto (fun k => d ^ k * t k) atTop (𝓝 0)) {k₀ : ℕ}
    (hno : ∀ k, k₀ ≤ k → ¬ IsTame t a d k) (k : ℕ) : t k ≤ a ^ k₀ / a ^ k := by
  have hd0 : 0 < d := by linarith
  have ha1 : 1 ≤ a := hd.trans hda
  have ha0 : 0 < a := by linarith
  rcases (ht0 k).eq_or_lt with h0 | hk
  · rw [← h0]
    positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = a / d := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by rw [hb, le_div_iff₀ hd0, one_mul]; exact hda
  have hb0 : 0 < b := by linarith
  have hab : a = d * b := by rw [hb, mul_div_cancel₀ _ hd0.ne']
  -- the weighted sequence has a largest member
  let F : ℕ → ℝ := fun j => d ^ j * t j * b ^ min j k
  have hF0 : ∀ j, 0 ≤ F j := fun j =>
    mul_nonneg (mul_nonneg (pow_nonneg hd0.le j) (ht0 j)) (pow_nonneg hb0.le _)
  have hFk : 0 < F k := mul_pos (mul_pos (pow_pos hd0 k) hk) (pow_pos hb0 _)
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have h1 := hlim.mul_const (b ^ k)
    rw [zero_mul] at h1
    refine squeeze_zero hF0 (fun j => ?_) h1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (min_le_right j k))
      (mul_nonneg (pow_nonneg hd0.le j) (ht0 j))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hFlim.eventually_lt_const hFk)
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range (N + k + 1)) F
    ⟨k, Finset.mem_range.2 (by omega)⟩
  have hkm : F k ≤ F m := hm k (Finset.mem_range.2 (by omega))
  have hmax : ∀ j, F j ≤ F m := fun j => by
    by_cases hj : j < N + k + 1
    · exact hm j (Finset.mem_range.2 hj)
    · exact (hN j (by omega)).le.trans hkm
  have htm : 0 < t m := by
    refine lt_of_le_of_ne (ht0 m) fun h => ?_
    have h1 : F m = 0 := by simp only [F, ← h, mul_zero, zero_mul]
    linarith
  -- it is tame
  have htame : IsTame t a d m := by
    refine ⟨htm, fun j hj => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h1 := hmax j
      have h2 : b ^ min (j + i) k ≤ b ^ min j k * b ^ i := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hb1 (by omega)
      have h3 : F (j + i) ≤ d ^ j * b ^ min j k * (a ^ i * t (j + i)) := by
        calc F (j + i) ≤ d ^ (j + i) * t (j + i) * (b ^ min j k * b ^ i) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hd0.le _) (ht0 _))
          _ = _ := by
              rw [hab, mul_pow, pow_add]
              ring
      have h4 : F j = d ^ j * b ^ min j k * t j := by
        simp only [F]
        ring
      rw [h4] at h1
      rw [Nat.add_sub_cancel_left]
      exact le_of_mul_le_mul_left (h1.trans h3) (mul_pos (pow_pos hd0 j) (pow_pos hb0 _))
    · have h1 := hmax (m + i)
      have h2 : b ^ min m k ≤ b ^ min (m + i) k := pow_le_pow_right₀ hb1 (by omega)
      have h3 : d ^ m * b ^ min m k * (t (m + i) * d ^ i) ≤ F (m + i) := by
        calc _ = d ^ (m + i) * t (m + i) * b ^ min m k := by
              rw [pow_add]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hd0.le _) (ht0 _))
      have h4 : F m = d ^ m * b ^ min m k * t m := by
        simp only [F]
        ring
      rw [h4] at h1
      rw [le_div_iff₀ (pow_pos hd0 i)]
      exact le_of_mul_le_mul_left (h3.trans h1) (mul_pos (pow_pos hd0 m) (pow_pos hb0 _))
  have hmk : m < k₀ := by
    by_contra h
    exact hno m (not_lt.1 h) htame
  -- the bound
  have h1 : F k = a ^ k * t k := by
    simp only [F, min_self]
    rw [hab, mul_pow]
    ring
  have h2 : F m ≤ a ^ m := by
    calc F m ≤ d ^ m * 1 * b ^ m := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (ht1 m) (pow_nonneg hd0.le m))
            (pow_le_pow_right₀ hb1 (min_le_left m k)) (pow_nonneg hb0.le _) ?_
          rw [mul_one]
          exact pow_nonneg hd0.le m
      _ = a ^ m := by rw [hab, mul_pow, mul_one]
  rw [le_div_iff₀ (pow_pos ha0 k), mul_comm, ← h1]
  exact hkm.trans (h2.trans (pow_le_pow_right₀ ha1 hmk.le))

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Chebyshev's inequality with a limit. -/
theorem tendsto_pow_mul_measureReal {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {q : ℝ}
    (hq : 0 < q) (hi : Integrable (fun x => f x ^ q) μ) :
    Tendsto (fun k : ℕ => ((2 : ℝ) ^ q) ^ k * μ.real {x | (2 : ℝ) ^ k < f x}) atTop (𝓝 0) := by
  have hA : ∀ k : ℕ, MeasurableSet {x | (2 : ℝ) ^ k < f x} := fun k =>
    measurableSet_lt measurable_const hf
  have h1 := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (k : ℕ) x => ((2 : ℝ) ^ q) ^ k * ind {x | (2 : ℝ) ^ k < f x} x) (f := fun _ => 0)
    (fun x => f x ^ q)
    (fun k => ((isBdd_ind (hA k)).const_mul _).measurable.aestronglyMeasurable) hi
    (fun k => ae_of_all μ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (ind_nonneg _ _))]
      by_cases hx : x ∈ {x | (2 : ℝ) ^ k < f x}
      · rw [ind_of_mem hx, mul_one, ← two_pow_rpow]
        exact Real.rpow_le_rpow (by positivity) (le_of_lt hx) hq.le
      · rw [ind_of_notMem hx, mul_zero]
        exact Real.rpow_nonneg (hf0 x) q)
    (ae_of_all μ fun x => by
      have h2 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop (f x)
      refine tendsto_const_nhds.congr' (h2.mono fun k hk => ?_)
      have h3 : x ∉ {x | (2 : ℝ) ^ k < f x} := not_lt.2 hk
      have h4 : ((2 : ℝ) ^ q) ^ k * ind {x | (2 : ℝ) ^ k < f x} x = 0 := by
        rw [ind_of_notMem h3, mul_zero]
      exact h4.symm)
  simp only [integral_const_mul, integral_ind (hA _), integral_zero] at h1
  exact h1

end

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable H] {μ : Measure X} [IsProbabilityMeasure μ]
  [SMulInvariantMeasure G X μ] {S : Finset G} {T : Set H} {c : G → X → H} {δ : ℕ} {r : ℝ}

/-- **A section with a displacement in `L ^ p`**, for every `p < r`. -/
theorem exists_section (hsys : IsSystem S T c) (hδ : IsFourPointHyperbolic T δ) {K : ℝ}
    (hK : 0 ≤ K) (hgap : HasGap μ S K) (hn : IsNearlyFixed μ S T c r) {p p' : ℝ} (hp : 1 ≤ p)
    (hpp : p < p') (hpr : p' < r) :
    ∃ z : X → H, HasLevels z ∧ Integrable (fun x => (disp S T c z x : ℝ) ^ p) μ := by
  have h12 : (1 : ℝ) < 2 := one_lt_two
  have hr : 1 ≤ r := by linarith
  obtain ⟨q, hq0, hq1, z₀, hz₀, hi₀⟩ := exists_start hsys hr hn
  have ha1 : (1 : ℝ) ≤ 2 ^ p' := Real.one_le_rpow h12.le (by linarith)
  have hab : (2 : ℝ) ^ p' < 2 ^ r := Real.rpow_lt_rpow_of_exponent_lt h12 hpr
  obtain ⟨δ₀, hδ₀, hno⟩ :=
    exists_not_tame hsys hδ hK hgap hn (by linarith) ha1 hab hq0 hq1
  obtain ⟨z, hz, hzi, hmin⟩ := exists_minimal_section hsys hq0 hq1 hδ₀ hz₀ hi₀
  obtain ⟨k₀, hk₀⟩ := hno z hz hzi hmin
  have hDm := measurable_disp_real S T hsys.levels hz
  have hD0 : ∀ x, (0 : ℝ) ≤ disp S T c z x := fun x => Nat.cast_nonneg _
  have htail := le_of_not_tame (t := scale μ S T c z) (fun k => measureReal_nonneg)
    (fun k => measureReal_le_one) (Real.one_le_rpow h12.le hq0.le)
    (Real.rpow_le_rpow_of_exponent_le h12.le (by linarith : q ≤ p'))
    (tendsto_pow_mul_measureReal hDm hD0 hq0 hzi) hk₀
  have ha0 : (0 : ℝ) < 2 ^ p' := by positivity
  refine ⟨z, hz, integrable_rpow_of_tail (M := 1) (L := 2) (A := ((2 : ℝ) ^ p') ^ k₀)
    (θ := ((2 : ℝ) ^ p')⁻¹) hDm hD0 one_pos h12 (by linarith) (by positivity) (by positivity) ?_
    fun j => ?_⟩
  · rw [← div_eq_mul_inv, div_lt_one ha0]
    exact Real.rpow_lt_rpow_of_exponent_lt h12 hpp
  · rw [one_mul, inv_pow, ← div_eq_mul_inv]
    exact htail j

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
