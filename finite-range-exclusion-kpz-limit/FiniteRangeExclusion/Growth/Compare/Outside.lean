/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Means

/-!
# The rings outside the block

The rings outside the block are independent of the block, and they let the density of the measure
grow at most at the rate `C`.  So in the time `δ` the integral of a nonnegative function grows at
most by the factor `exp (δ * C)` (`outer_le`).  And on the block the measure is uniform up to a
factor (`sum_winSum_le`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

section Series

variable {I : Type*} [Fintype I]

/-- The exponential series with the coefficients `coef`. -/
theorem tsum_coef_pow (ρ : I → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, coef ρ n * ENNReal.ofReal x ^ n =
      (silent ρ : ℝ≥0∞) * ENNReal.ofReal (Real.exp x) := by
  have h1 : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    (Real.summable_pow_div_factorial x), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [coef, ← ENNReal.ofReal_pow hx,
    ← ENNReal.ofReal_coe_nnreal (p := silent ρ / (n.factorial : ℝ≥0)),
    ← ENNReal.ofReal_coe_nnreal (p := silent ρ), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), NNReal.coe_div, NNReal.coe_natCast]
  congr 1
  ring

open Classical in
/-- Words in which all letters have the property `P`. -/
theorem wordSum_if (r : I → ℝ≥0) (P : I → Prop) (n : ℕ) (F : List I → ℝ≥0∞) :
    wordSum r n (fun v ↦ if ∀ i ∈ v, P i then F v else 0) = wordSum (onlyRate P r) n F := by
  induction n generalizing F with
  | zero => simp [wordSum]
  | succ n ih =>
    change ∑ i, (r i : ℝ≥0∞) *
        wordSum r n (fun v ↦ if ∀ j ∈ i :: v, P j then F (i :: v) else 0) =
      ∑ i, (onlyRate P r i : ℝ≥0∞) * wordSum (onlyRate P r) n fun v ↦ F (i :: v)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : P i
    · have h1 : onlyRate P r i = r i := if_pos hi
      have h2 : (fun v : List I ↦ if ∀ j ∈ i :: v, P j then F (i :: v) else 0) =
          fun v ↦ if ∀ j ∈ v, P j then F (i :: v) else 0 := by
        funext v
        by_cases hv : ∀ j ∈ v, P j
        · have h3 : ∀ j ∈ i :: v, P j := List.forall_mem_cons.2 ⟨hi, hv⟩
          rw [if_pos hv, if_pos h3]
        · have h3 : ¬ ∀ j ∈ i :: v, P j := fun h ↦ hv (List.forall_mem_cons.1 h).2
          rw [if_neg hv, if_neg h3]
      rw [h1, h2, ih fun v ↦ F (i :: v)]
    · have h1 : onlyRate P r i = 0 := if_neg hi
      have h2 : (fun v : List I ↦ if ∀ j ∈ i :: v, P j then F (i :: v) else 0) =
          fun v ↦ 0 * F v := by
        funext v
        have h3 : ¬ ∀ j ∈ i :: v, P j := fun h ↦ hi (h i List.mem_cons_self)
        rw [if_neg h3, zero_mul]
      rw [h1, h2, wordSum_mul_left, ENNReal.coe_zero, zero_mul, zero_mul, mul_zero]

/-- If one ring multiplies integrals at most by `a`, then `n` rings at most by `a ^ n`. -/
theorem wordSum_run_le {Ω : Type*} {R : Rings Ω I} (r : I → ℝ≥0) (ν : Ω → ℝ≥0∞) (a : ℝ≥0∞)
    (hg : ∀ φ : Ω → ℝ≥0∞,
      ∑' h, ν h * ∑ i, (r i : ℝ≥0∞) * φ (R.move i h) ≤ a * ∑' h, ν h * φ h)
    (φ : Ω → ℝ≥0∞) (n : ℕ) :
    ∑' h, ν h * wordSum r n (fun v ↦ φ (R.run h v)) ≤ a ^ n * ∑' h, ν h * φ h := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    calc ∑' h, ν h * wordSum r (n + 1) (fun v ↦ φ (R.run h v))
        ≤ a * ∑' h, ν h * wordSum r n (fun v ↦ φ (R.run h v)) :=
          hg fun h ↦ wordSum r n fun v ↦ φ (R.run h v)
      _ ≤ a * (a ^ n * ∑' h, ν h * φ h) := mul_le_mul_right ih _
      _ = a ^ (n + 1) * ∑' h, ν h * φ h := by rw [pow_succ', mul_assoc]

end Series

variable {V Ω I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {adj : V → V → Prop}
  {ht : Ω → V → ℤ} {R : Rings Ω I} {supp : I → Finset V} {adm : Finset V → Prop}
  {ν : Ω → ℝ≥0∞} {N : ℕ → ℝ≥0∞} {C δ : ℝ}

omit [Fintype V] in
open Classical in
/-- **The outside dynamics multiplies integrals at most by `exp (δ * C)`.** -/
theorem outer_le (hR : IsLocal adj ht R supp) (hν : BlockMeasure adj ht R supp adm ν N C)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) {B : Finset V} (hB : adm B) (φ : Ω → ℝ≥0∞) :
    ∑' h, ν h * ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ))
        (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then φ (R.run h v) else 0) ≤
      ENNReal.ofReal (Real.exp (δ * C)) *
        ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ))
          (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then 1 else 0) * ∑' h, ν h * φ h := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = onlyRate (fun i ↦ ¬ supp i ⊆ B) (hits R δ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = onlyRate (Outer adj supp B) ρ := ⟨_, rfl⟩
  have hr1 : ∀ i, Outer adj supp B i → (r i : ℝ) = δ * R.rate i := by
    intro i hi
    have h1 : ¬ supp i ⊆ B := by
      intro h
      obtain ⟨y, hy⟩ := hR.nonempty i
      exact (hi y hy).1 (h hy)
    have h2 : r i = ρ i := by
      rw [hr]
      exact if_pos hi
    have h3 : ρ i = hits R δ i := by
      rw [hρ]
      exact if_pos h1
    rw [h2, h3, coe_hits hR.nonneg hδ]
  have hr0 : ∀ i, ¬ Outer adj supp B i → r i = 0 := by
    intro i hi
    rw [hr]
    exact if_neg hi
  have hsum : ∑ i, (r i : ℝ) = δ * ∑ i, if Outer adj supp B i then R.rate i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : Outer adj supp B i
    · rw [if_pos hi, hr1 i hi]
    · rw [if_neg hi, hr0 i hi, mul_zero, NNReal.coe_zero]
  have hΛ : 0 ≤ ∑ i, (r i : ℝ) := Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg _
  have hg : ∀ ψ : Ω → ℝ≥0∞, ∑' h, ν h * ∑ i, (r i : ℝ≥0∞) * ψ (R.move i h) ≤
      ENNReal.ofReal (∑ i, (r i : ℝ) + δ * C) * ∑' h, ν h * ψ h := by
    intro ψ
    calc ∑' h, ν h * ∑ i, (r i : ℝ≥0∞) * ψ (R.move i h)
        = ENNReal.ofReal δ * ∑' h, ν h * ∑ i, (if Outer adj supp B i then
            ENNReal.ofReal (R.rate i) * ψ (R.move i h) else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun h ↦ ?_
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : Outer adj supp B i
          · rw [if_pos hi, ← mul_assoc, ← ENNReal.ofReal_mul hδ, ← hr1 i hi,
              ENNReal.ofReal_coe_nnreal]
          · rw [if_neg hi, hr0 i hi, ENNReal.coe_zero, zero_mul, mul_zero]
      _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal
            ((∑ i, if Outer adj supp B i then R.rate i else 0) + C) * ∑' h, ν h * ψ h) :=
          mul_le_mul_right (hν.growth B hB ψ) _
      _ = ENNReal.ofReal (∑ i, (r i : ℝ) + δ * C) * ∑' h, ν h * ψ h := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hδ, mul_add, ← hsum]
  have h1 : ∀ h, ringMean ρ (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then φ (R.run h v) else 0) =
      ∑' n, coef ρ n * wordSum r n fun v ↦ φ (R.run h v) := by
    intro h
    rw [ringMean_eq]
    refine tsum_congr fun n ↦ ?_
    rw [wordSum_if ρ (Outer adj supp B) n fun v ↦ φ (R.run h v), ← hr]
  have h2 : ringMean ρ (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then 1 else 0) =
      (silent ρ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (∑ i, (r i : ℝ))) := by
    rw [ringMean_eq, ← tsum_coef_pow ρ hΛ]
    refine tsum_congr fun n ↦ ?_
    rw [wordSum_if ρ (Outer adj supp B) n fun _ ↦ 1, ← hr, wordSum_length r n fun _ ↦ 1, one_mul,
      ← NNReal.coe_sum, ENNReal.ofReal_coe_nnreal]
  rw [← hρ, h2]
  calc ∑' h, ν h * ringMean ρ
          (fun v ↦ if ∀ i ∈ v, Outer adj supp B i then φ (R.run h v) else 0)
      = ∑' h, ∑' n, coef ρ n * (ν h * wordSum r n fun v ↦ φ (R.run h v)) := by
        refine tsum_congr fun h ↦ ?_
        rw [h1 h, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun n ↦ mul_left_comm _ _ _
    _ = ∑' n, coef ρ n * ∑' h, ν h * wordSum r n fun v ↦ φ (R.run h v) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n ↦ ENNReal.tsum_mul_left
    _ ≤ ∑' n, coef ρ n *
          (ENNReal.ofReal (∑ i, (r i : ℝ) + δ * C) ^ n * ∑' h, ν h * φ h) :=
        ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (wordSum_run_le r ν _ hg φ n) _
    _ = (∑' n, coef ρ n * ENNReal.ofReal (∑ i, (r i : ℝ) + δ * C) ^ n) * ∑' h, ν h * φ h := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun n ↦ (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (Real.exp (δ * C)) *
          ((silent ρ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (∑ i, (r i : ℝ)))) * ∑' h, ν h * φ h := by
        rw [tsum_coef_pow ρ (add_nonneg hΛ (mul_nonneg hδ hC)), Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

omit [Fintype V] in
open Classical in
/-- **On the block the measure is uniform up to a factor.** -/
theorem sum_winSum_le (hν : BlockMeasure adj ht R supp adm ν N C) {B : Finset V} (hB : adm B)
    (J : Flip ht → ℝ≥0∞) :
    ∑' h, ν h * winSum ht B h J ≤
      N B.card * ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω → ℝ≥0∞, ∀ g, φ g =
      ∑' e : Flip ht, if e.lo = g ∧ e.site ∈ B then J e else 0 := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ h, winSum ht B h J = ∑' g, if AgreeOff ht B h g then φ g else 0 := by
    intro h
    have h2 : ∀ g, (if AgreeOff ht B h g then φ g else 0) = ∑' e : Flip ht,
        if e.lo = g ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo) then J e else 0 := by
      intro g
      by_cases hg : AgreeOff ht B h g
      · rw [if_pos hg, hφ]
        refine tsum_congr fun e ↦ ?_
        by_cases he : e.lo = g ∧ e.site ∈ B
        · have h3 : e.lo = g ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo) :=
            ⟨he.1, he.2, by rw [he.1]; exact hg⟩
          rw [if_pos he, if_pos h3]
        · have h3 : ¬ (e.lo = g ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo)) :=
            fun h4 ↦ he ⟨h4.1, h4.2.1⟩
          rw [if_neg he, if_neg h3]
      · rw [if_neg hg]
        refine (ENNReal.tsum_eq_zero.2 fun e ↦ ?_).symm
        have h3 : ¬ (e.lo = g ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo)) := by
          rintro ⟨h4, -, h5⟩
          rw [h4] at h5
          exact hg h5
        rw [if_neg h3]
    rw [tsum_congr h2, ENNReal.tsum_comm, winSum]
    refine tsum_congr fun e ↦ ?_
    rw [tsum_eq_single e.lo]
    · by_cases he : e.site ∈ B ∧ AgreeOff ht B h e.lo
      · have h3 : e.lo = e.lo ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo) := ⟨rfl, he⟩
        rw [if_pos he, if_pos h3]
      · have h3 : ¬ (e.lo = e.lo ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo)) := fun h4 ↦ he h4.2
        rw [if_neg he, if_neg h3]
    · intro g hg
      have h3 : ¬ (e.lo = g ∧ (e.site ∈ B ∧ AgreeOff ht B h e.lo)) := fun h4 ↦ hg h4.1.symm
      rw [if_neg h3]
  calc ∑' h, ν h * winSum ht B h J
      = ∑' h, ν h * ∑' g, (if AgreeOff ht B h g then φ g else 0) :=
        tsum_congr fun h ↦ by rw [h1 h]
    _ ≤ N B.card * ∑' g, ν g * φ g := hν.uniform B hB φ
    _ = N B.card * ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0 := by
        congr 1
        calc ∑' g, ν g * φ g
            = ∑' g, ∑' e : Flip ht, ν g * if e.lo = g ∧ e.site ∈ B then J e else 0 :=
              tsum_congr fun g ↦ by rw [hφ g, ENNReal.tsum_mul_left]
          _ = ∑' e : Flip ht, ∑' g, ν g * if e.lo = g ∧ e.site ∈ B then J e else 0 :=
              ENNReal.tsum_comm
          _ = ∑' e : Flip ht, if e.site ∈ B then ν e.lo * J e else 0 := by
              refine tsum_congr fun e ↦ ?_
              rw [tsum_eq_single e.lo]
              · by_cases he : e.site ∈ B
                · have h3 : e.lo = e.lo ∧ e.site ∈ B := ⟨rfl, he⟩
                  rw [if_pos h3, if_pos he]
                · have h3 : ¬ (e.lo = e.lo ∧ e.site ∈ B) := fun h4 ↦ he h4.2
                  rw [if_neg h3, if_neg he, mul_zero]
              · intro g hg
                have h3 : ¬ (e.lo = g ∧ e.site ∈ B) := fun h4 ↦ hg h4.1.symm
                rw [if_neg h3, mul_zero]

end FiniteRangeExclusion.Growth.Compare
