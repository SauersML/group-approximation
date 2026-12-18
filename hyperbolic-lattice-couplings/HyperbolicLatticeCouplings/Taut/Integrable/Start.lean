/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Integrable.Change

/-!
# A section with a finite moment

`exists_start`: under the condition `IsNearlyFixed` there is a section `z` such that the
displacement of `z` has a finite moment of some small order `q > 0`.

The proof improves a section step by step. After `k` steps the displacement is at most `M * L ^ k`
outside of a set of measure `4 ^ (-k) / l`, where `L = l ^ 4`. In the next step the scale is
`l ^ 2 * M * L ^ k`. It is so large that the contribution of all smaller scales is small, and so
small that the improved section is moved by less than `M * L ^ (k + 1)`. The sections change on sets
of measure `C * 4 ^ (-k)`, so they converge, and the bounds hold for the limit.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open HyperbolicLatticeCouplings.Lib.WordMetric

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

/-- The sum over the smaller scales. -/
theorem sum_scales_le {L : ℝ} (hL : 16 ≤ L) (k : ℕ) :
    ∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ k * (1 / 4 : ℝ) ^ j ≤ 8 * (1 / 4) ^ k := by
  have hL0 : 0 < L := by linarith
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, div_self (pow_pos hL0 _).ne', one_mul]
    have h1 : ∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ (k + 1) * (1 / 4 : ℝ) ^ j =
        (∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ k * (1 / 4 : ℝ) ^ j) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ L k]
      field_simp
    have h2 : 0 < (1 / 4 : ℝ) ^ k := by positivity
    have h3 : (∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ k * (1 / 4 : ℝ) ^ j) / L ≤
        8 * (1 / 4) ^ k / 16 := by
      refine (div_le_div_of_nonneg_right ih hL0.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hL
    rw [h1, pow_succ]
    linarith

theorem exists_small_exponent {L : ℝ} (hL : 1 < L) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ L ^ q < 4 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 4)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
  have hn2 : 0 < (n : ℝ)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨(n : ℝ)⁻¹, hn2, inv_le_one_of_one_le₀ hn1, ?_⟩
  have h1 := Real.rpow_lt_rpow (by linarith) hn hn2
  rwa [Real.pow_rpow_inv_natCast (by norm_num) hn0] at h1

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable H] {μ : Measure X} [IsProbabilityMeasure μ]
  [SMulInvariantMeasure G X μ] {S : Finset G} {T : Set H} {c : G → X → H} {r : ℝ}

omit [SMulInvariantMeasure G X μ] in
/-- The scale `lam` and the number `ε` of the next step satisfy the hypotheses of
`IsNearlyFixed`. -/
theorem step_conditions (hsys : IsSystem S T c) (hr : 1 ≤ r) {C₀ κ A l M : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : A = 1 + 2 * ((S.card + 1) * C₀)) (hl : 16 * A ≤ l) (hlκ : l⁻¹ ≤ κ) (hM : 1 ≤ M)
    (k : ℕ) {z : X → H} (hz : HasLevels z)
    (hzk : ∀ j ≤ k, μ.real {x | M * (l ^ 4) ^ j < disp S T c z x} ≤
      ((1 / 4) ^ j + 2 * ((S.card + 1) * C₀) * ((1 / 4) ^ j - (1 / 4) ^ k)) / l) {lam ε : ℝ}
    (hlam : lam = l ^ 2 * (M * (l ^ 4) ^ k)) (hε : ε = (1 / 4) ^ k / l) :
    0 < lam ∧ 0 < ε ∧ ε ≤ κ ∧ lam⁻¹ ≤ κ ∧
      ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ 2 * ε ∧
      (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (S.card + 1) * C₀ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rw [← hm] at hA hzk
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hl16 : 16 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = l ^ 4 := ⟨_, rfl⟩
  rw [← hL] at hzk hlam
  have hl2 : (16 : ℝ) ≤ l ^ 2 := by nlinarith
  have hL2 : L = l ^ 2 * l ^ 2 := by rw [hL]; ring
  have hL16 : 16 ≤ L := by rw [hL2]; nlinarith
  have hL0 : 0 < L := by linarith
  have hLk : 0 < L ^ k := pow_pos hL0 k
  have h4k : 0 < (1 / 4 : ℝ) ^ k := by positivity
  have hLk4 : (1 / 4 : ℝ) ^ k * L ^ k ≥ 1 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hM0 : 0 < M := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have h4k1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεl : ε ≤ l⁻¹ := by
    rw [hε, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hl0.le) h4k1
  -- `1 / lam` is small compared with `ε / l`
  have hlamε : lam⁻¹ ≤ l⁻¹ * ε := by
    have h1 : l⁻¹ * ε = ((1 / 4) ^ k) / l ^ 2 := by
      rw [hε]
      field_simp
    rw [h1, inv_eq_one_div, div_le_div_iff₀ hlam0 (by positivity), hlam, one_mul]
    have h2 : 1 ≤ (1 / 4 : ℝ) ^ k * (M * L ^ k) := by
      calc (1 : ℝ) ≤ M * ((1 / 4 : ℝ) ^ k * L ^ k) := by nlinarith
        _ = (1 / 4 : ℝ) ^ k * (M * L ^ k) := by ring
    calc l ^ 2 = l ^ 2 * 1 := (mul_one _).symm
      _ ≤ l ^ 2 * ((1 / 4 : ℝ) ^ k * (M * L ^ k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 4) ^ k * (l ^ 2 * (M * L ^ k)) := by ring
  have hl1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hlaminv : lam⁻¹ ≤ l⁻¹ := by
    refine hlamε.trans (mul_le_of_le_one_right (inv_nonneg.2 hl0.le) (hεl.trans hl1))
  have hlam1 : 1 ≤ lam := by
    have := hlaminv.trans hl1
    rwa [inv_le_one₀ hlam0] at this
  have hrpow : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ^ r ≤ t := fun {t} h0 h1 => by
    calc t ^ r ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one hr
      _ = t := Real.rpow_one t
  -- the two conditions
  have hcond1 : ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ 2 * ε := by
    have h1 := integral_min_rpow_le (μ := μ) (measurable_disp_real S T hsys.levels hz)
      (fun x => Nat.cast_nonneg _) (s := fun j => M * L ^ j) (fun j => by positivity) hlam0
      (zero_le_one.trans hr) k
    have hs : ∀ j, M * L ^ j / lam = L ^ j / L ^ k / l ^ 2 := fun j => by
      rw [hlam]
      field_simp
    have hs1 : ∀ j ≤ k, (M * L ^ j / lam) ^ r ≤ L ^ j / L ^ k / l ^ 2 := by
      intro j hj
      rw [hs]
      refine hrpow (by positivity) ?_
      rw [div_div, div_le_one (by positivity)]
      have h2 : L ^ j ≤ L ^ k := pow_le_pow_right₀ (by linarith) hj
      nlinarith
    have h2 : (M * L ^ 0 / lam) ^ r ≤ ε / 16 := by
      refine (hs1 0 (Nat.zero_le k)).trans ?_
      have h3 : L ^ 0 / L ^ k / l ^ 2 ≤ l⁻¹ * ε := by
        rw [hε, pow_zero, div_div, ← div_eq_inv_mul, div_div, ← sq, one_div,
          inv_le_iff_one_le_mul₀ (by positivity)]
        calc (1 : ℝ) ≤ (1 / 4) ^ k * L ^ k := hLk4
          _ = (1 / 4) ^ k / l ^ 2 * (L ^ k * l ^ 2) := by field_simp
      refine h3.trans ?_
      have h4 : l⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hl16
      nlinarith
    have h3 : ∑ j ∈ Finset.range k, (M * L ^ (j + 1) / lam) ^ r *
        μ.real {x | M * L ^ j < disp S T c z x} ≤ ε / 2 := by
      calc _ ≤ ∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ k / l ^ 2 * (A * (1 / 4) ^ j / l) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjk : j < k := Finset.mem_range.1 hj
            refine mul_le_mul (hs1 (j + 1) hjk) ((hzk j hjk.le).trans ?_) measureReal_nonneg
              (by positivity)
            refine div_le_div_of_nonneg_right ?_ hl0.le
            rw [hA]
            nlinarith [mul_nonneg hm0 h4k.le]
        _ = A / l ^ 3 * ∑ j ∈ Finset.range k, L ^ (j + 1) / L ^ k * (1 / 4 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp
        _ ≤ A / l ^ 3 * (8 * (1 / 4) ^ k) :=
            mul_le_mul_of_nonneg_left (sum_scales_le hL16 k) (by positivity)
        _ = 8 * A / l ^ 2 * ε := by
            rw [hε]
            field_simp
        _ ≤ 1 / 2 * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε0.le
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = ε / 2 := by ring
    have h4 : μ.real {x | M * L ^ k < disp S T c z x} ≤ ε := by
      refine (hzk k le_rfl).trans (le_of_eq ?_)
      rw [hε, sub_self, mul_zero, add_zero]
    linarith
  have hcond2 : (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε := by
    have h1 : (lam ^ r)⁻¹ ≤ lam⁻¹ := by
      rw [← Real.inv_rpow hlam0.le]
      exact hrpow (inv_nonneg.2 hlam0.le) (hlaminv.trans hl1)
    calc (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ lam⁻¹ * 1 :=
          mul_le_mul h1 measureReal_le_one measureReal_nonneg (inv_nonneg.2 hlam0.le)
      _ = lam⁻¹ := mul_one _
      _ ≤ l⁻¹ * ε := hlamε
      _ ≤ κ * ε := mul_le_mul_of_nonneg_right hlκ hε0.le
  exact ⟨hlam0, hε0, hεl.trans hlκ, hlaminv.trans hlκ, hcond1, hcond2⟩

/-- One step. -/
theorem exists_step (hsys : IsSystem S T c) (hr : 1 ≤ r) {C₀ κ A l M : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : A = 1 + 2 * ((S.card + 1) * C₀)) (hl : 16 * A ≤ l) (hlκ : l⁻¹ ≤ κ) (hM : 1 ≤ M)
    (hstep : ∀ (z : X → H) (lam ε : ℝ), HasLevels z → 0 < lam → 0 < ε → ε ≤ κ → lam⁻¹ ≤ κ →
      ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ 2 * ε →
      (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε →
      ∃ o : X → H, HasLevels o ∧ μ.real {x | 1 / 8 * lam < disp S T c o x} ≤ 1 / 8 * ε ∧
        μ.real {x | lam / 16 < wordDist T (z x) (o x)} ≤ C₀ * ε)
    (k : ℕ) {z : X → H} (hz : HasLevels z)
    (hzk : ∀ j ≤ k, μ.real {x | M * (l ^ 4) ^ j < disp S T c z x} ≤
      ((1 / 4) ^ j + 2 * ((S.card + 1) * C₀) * ((1 / 4) ^ j - (1 / 4) ^ k)) / l) :
    ∃ z' : X → H, HasLevels z' ∧
      (∀ j ≤ k + 1, μ.real {x | M * (l ^ 4) ^ j < disp S T c z' x} ≤
        ((1 / 4) ^ j + 2 * ((S.card + 1) * C₀) * ((1 / 4) ^ j - (1 / 4) ^ (k + 1))) / l) ∧
      μ.real {x | z x ≠ z' x} ≤ C₀ / l * (1 / 4) ^ k := by
  classical
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 4) ^ k / l := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = l ^ 2 * (M * (l ^ 4) ^ k) := ⟨_, rfl⟩
  obtain ⟨hlam0, hε0, hεκ, hlamκ, hcond1, hcond2⟩ :=
    step_conditions hsys hr hC₀ hA hl hlκ hM k hz hzk hlam hε
  obtain ⟨o, ho, ho1, ho2⟩ := hstep z lam ε hz hlam0 hε0 hεκ hlamκ hcond1 hcond2
  clear hstep hcond1 hcond2 hεκ hlamκ
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (S.card + 1) * C₀ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  rw [← hm] at hA hzk ⊢
  have hl16 : 16 ≤ l := by linarith only [hl, hA, hm0]
  have hl0 : 0 < l := by linarith only [hl16]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = l ^ 4 := ⟨_, rfl⟩
  rw [← hL] at hzk hlam ⊢
  have hl2 : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ (by linarith)
  have hL2 : L = l ^ 2 * l ^ 2 := by rw [hL]; ring
  have h4k : 0 < (1 / 4 : ℝ) ^ k := by positivity
  -- the new section
  let E : Set X := {x | lam / 16 < wordDist T (z x) (o x)}
  have hE : MeasurableSet E := (hz.map₂ ho fun a b => wordDist T a b).preimage
    {n : ℕ | lam / 16 < n}
  let z' : X → H := fun x => if x ∈ E then o x else z x
  have hz' : HasLevels z' := ho.ite hz hE
  have hz'z : ∀ {x}, x ∉ E → z' x = z x := fun hx => ite_eq_right hx
  have hclose : ∀ x, (wordDist T (o x) (z' x) : ℝ) ≤ lam / 16 := by
    intro x
    by_cases hx : x ∈ E
    · have h1 : z' x = o x := ite_eq_left hx
      rw [h1, wordDist_self, Nat.cast_zero]
      positivity
    · rw [hz'z hx, wordDist_comm hsys.gen']
      exact not_lt.1 hx
  have hdisp : ∀ x, (disp S T c z' x : ℝ) ≤ disp S T c o x + lam / 8 := by
    intro x
    have h1 : ∀ y, wordDist T (o y) (z' y) ≤ ⌊lam / 16⌋₊ := fun y => Nat.le_floor (hclose y)
    have h2 := disp_le_add_of_close (S := S) (c := c) (x := x) hsys.gen' (h1 x)
      fun s _ => h1 (s • x)
    have h3 : ((⌊lam / 16⌋₊ : ℕ) : ℝ) ≤ lam / 16 := Nat.floor_le (by positivity)
    have h4 : (disp S T c z' x : ℝ) ≤ disp S T c o x + 2 * (⌊lam / 16⌋₊ : ℕ) := by
      exact_mod_cast h2
    linarith only [h3, h4]
  have hEε : μ.real E ≤ C₀ * ε := ho2
  refine ⟨z', hz', fun j hj => ?_, ?_⟩
  · rcases Nat.lt_or_ge k j with hkj | hjk
    · -- the newest scale
      have hj' : j = k + 1 := by omega
      subst hj'
      have h1 : {x | M * L ^ (k + 1) < disp S T c z' x} ⊆ {x | 1 / 8 * lam < disp S T c o x} := by
        intro x hx
        have h2 : M * L ^ (k + 1) < disp S T c z' x := hx
        have h3 := hdisp x
        have h4 : lam / 4 ≤ M * L ^ (k + 1) := by
          have h5 : M * L ^ (k + 1) = l ^ 2 * (l ^ 2 * (M * L ^ k)) := by
            linear_combination M * L ^ k * hL2
          have h6 : lam ≤ l ^ 2 * lam := le_mul_of_one_le_left hlam0.le hl2
          rw [h5, ← hlam]
          linarith only [h6, hlam0]
        show 1 / 8 * lam < disp S T c o x
        linarith only [h2, h3, h4]
      refine (measureReal_mono h1).trans (ho1.trans ?_)
      rw [hε, sub_self, mul_zero, add_zero, pow_succ, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hl0.le
      linarith only [h4k]
    · -- the older scales
      have h1 : {x | M * L ^ j < disp S T c z' x} ⊆
          {x | M * L ^ j < disp S T c z x} ∪ spread S E := by
        intro x hx
        by_cases hxE : x ∈ spread S E
        · exact Or.inr hxE
        · obtain ⟨h2, h3⟩ := notMem_spread hxE
          have h4 : disp S T c z' x = disp S T c z x :=
            disp_congr (hz'z h2) fun s hs => hz'z (h3 s hs)
          have h5 : M * L ^ j < disp S T c z' x := hx
          rw [h4] at h5
          exact Or.inl h5
      have h2 := measureReal_spread_le S μ hE
      calc _ ≤ _ := measureReal_mono h1
        _ ≤ _ := measureReal_union_le _ _
        _ ≤ ((1 / 4) ^ j + 2 * m * ((1 / 4) ^ j - (1 / 4) ^ k)) / l + m * ε := by
            refine add_le_add (hzk j hjk) (h2.trans ?_)
            rw [hm, mul_assoc]
            exact mul_le_mul_of_nonneg_left hEε (by positivity)
        _ = ((1 / 4) ^ j + 2 * m * ((1 / 4) ^ j - (1 / 4) ^ k) + m * (1 / 4) ^ k) / l := by
            rw [hε]
            ring
        _ ≤ _ := by
            refine div_le_div_of_nonneg_right ?_ hl0.le
            rw [pow_succ]
            linarith only [mul_nonneg hm0 h4k.le]
  · have h1 : {x | z x ≠ z' x} ⊆ E := by
      intro x hx
      by_contra hxE
      exact hx (hz'z hxE).symm
    refine (measureReal_mono h1).trans (hEε.trans (le_of_eq ?_))
    rw [hε]
    ring

/-- **A section with a finite moment.** -/
theorem exists_start (hsys : IsSystem S T c) (hr : 1 ≤ r) (hn : IsNearlyFixed μ S T c r) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ z : X → H, HasLevels z ∧
      Integrable (fun x => (disp S T c z x : ℝ) ^ q) μ := by
  obtain ⟨C₀', hC₀'⟩ := hn 2
  obtain ⟨κ, hκ0, hκ⟩ := hC₀' (1 / 8) (by norm_num)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max C₀' 0 := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; exact le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + 2 * ((S.card + 1) * C₀) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : 0 ≤ 2 * (((S.card : ℝ) + 1) * C₀) := by positivity
    linarith
  obtain ⟨l, hl, hlκ⟩ : ∃ l : ℝ, 16 * A ≤ l ∧ l⁻¹ ≤ κ := by
    refine ⟨max (16 * A) κ⁻¹, le_max_left _ _, ?_⟩
    exact inv_le_of_inv_le₀ hκ0 (le_max_right _ _)
  have hl0 : 0 < l := by linarith
  -- the first section
  let z₀ : X → H := fun _ => 1
  have hz₀ : HasLevels z₀ := fun h => by
    have h1 : MeasurableSet {_x : X | (1 : H) = h} := MeasurableSet.const _
    exact h1
  obtain ⟨N, hN⟩ := exists_measureReal_lt_le (μ := μ) (measurable_disp S T hsys.levels hz₀)
    (inv_pos.2 hl0)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = N + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hstep := exists_step (μ := μ) hsys hr hC₀0 hA hl hlκ hM1
    (fun z lam ε h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨o, ho, ho1, ho2⟩ := hκ z lam ε h1 h2 h3 h4 h5 h6 h7
      refine ⟨o, ho, ho1, ho2.trans (mul_le_mul_of_nonneg_right ?_ h3.le)⟩
      rw [hC₀]
      exact le_max_left _ _)
  -- the sequence of sections
  let P : ℕ → (X → H) → Prop := fun k z => HasLevels z ∧
    ∀ j ≤ k, μ.real {x | M * (l ^ 4) ^ j < disp S T c z x} ≤
      ((1 / 4) ^ j + 2 * ((S.card + 1) * C₀) * ((1 / 4) ^ j - (1 / 4) ^ k)) / l
  have hnext : ∀ (k : ℕ) (z : X → H), ∃ z' : X → H, P k z →
      P (k + 1) z' ∧ μ.real {x | z x ≠ z' x} ≤ C₀ / l * (1 / 4) ^ k := by
    intro k z
    by_cases h : P k z
    · obtain ⟨z', h1, h2, h3⟩ := hstep k h.1 h.2
      exact ⟨z', fun _ => ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨z, fun h' => absurd h' h⟩
  choose next hnext using hnext
  let z : ℕ → X → H := fun k => Nat.rec z₀ (fun k w => next k w) k
  have hP : ∀ k, P k (z k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hz₀, fun j hj => ?_⟩
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hj0
      have h1 : {x | M * (l ^ 4) ^ 0 < disp S T c z₀ x} ⊆ {x | N < disp S T c z₀ x} := by
        intro x hx
        have h2 : M * (l ^ 4) ^ 0 < disp S T c z₀ x := hx
        rw [pow_zero, mul_one, hM] at h2
        have h3 : (N : ℝ) < disp S T c z₀ x := by linarith
        exact Nat.cast_lt.1 h3
      refine (measureReal_mono h1).trans (hN.trans (le_of_eq ?_))
      rw [sub_self, mul_zero, add_zero, pow_zero, one_div]
    | succ k ih => exact (hnext k (z k) ih).1
  have hdiff : ∀ k, μ.real {x | z k x ≠ z (k + 1) x} ≤ C₀ / l * (1 / 4) ^ k := fun k =>
    (hnext k (z k) (hP k)).2
  obtain ⟨y, hy, hylim⟩ := exists_limit_of_geometric (μ := μ) z (fun k => (hP k).1)
    (by positivity) hdiff 1
  -- the tail of the limit
  have hL1 : 1 < l ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨q, hq0, hq1, hq⟩ := exists_small_exponent hL1
  refine ⟨q, hq0, hq1, y, hy, ?_⟩
  refine integrable_rpow_of_tail (M := M) (L := l ^ 4) (A := A / l) (θ := 1 / 4)
    (measurable_disp_real S T hsys.levels hy) (fun x => Nat.cast_nonneg _) (by linarith) hL1
    hq0.le (by positivity) (by norm_num) (by linarith) fun j => ?_
  have hne : MeasurableSet {x | z j x ≠ y x} := (hP j).1.ne hy
  have h1 : {x | M * (l ^ 4) ^ j < disp S T c y x} ⊆
      {x | M * (l ^ 4) ^ j < disp S T c (z j) x} ∪ spread S {x | z j x ≠ y x} := by
    intro x hx
    by_cases hxE : x ∈ spread S {x | z j x ≠ y x}
    · exact Or.inr hxE
    · obtain ⟨h2, h3⟩ := notMem_spread hxE
      have h4 : disp S T c y x = disp S T c (z j) x :=
        disp_congr (not_not.1 h2).symm fun s hs => (not_not.1 (h3 s hs)).symm
      have h5 : M * (l ^ 4) ^ j < disp S T c y x := hx
      rw [h4] at h5
      exact Or.inl h5
  calc _ ≤ _ := measureReal_mono h1
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (1 / 4) ^ j / l + (S.card + 1) * (2 * (C₀ / l) * (1 / 4) ^ j) := by
        refine add_le_add (((hP j).2 j le_rfl).trans (le_of_eq ?_))
          ((measureReal_spread_le S μ hne).trans
            (mul_le_mul_of_nonneg_left (hylim j) (by positivity)))
        rw [sub_self, mul_zero, add_zero]
    _ = A / l * (1 / 4) ^ j := by
        rw [hA]
        ring

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
