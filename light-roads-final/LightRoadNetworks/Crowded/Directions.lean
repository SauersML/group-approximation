/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Cells
public import LightRoadNetworks.Report
/-!
# Counting directions

Unit vectors in `ℝ ^ d` with mutual distances at least `φ`: at most a constant times `φ ^ (-(d - 1))` in all, and at most a
constant times `(1 + ψ / φ) ^ (d - 1)` whose coordinates are within `ψ` of those of a given vector. On the part of the
sphere where one coordinate is away from `0`, this coordinate is a function of the others, so `d - 1` coordinates suffice to
tell the vectors apart.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

#report in theorem sum_sq_of_norm_eq_one {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) : ∑ i, w i ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq w
  rw [hw, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

#report in theorem abs_coord_le_one {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (i : Fin d) : |w i| ≤ 1 := by
  have h := PiLp.norm_apply_le w i
  rwa [hw, Real.norm_eq_abs] at h

#report in /-- If two unit vectors are close in all coordinates but one, and in that one both are away from `0` on the same side, then
they are close. -/
theorem dist_le_of_coord {w v : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (o : Fin d) {τ ρ : ℝ}
    (hτ : |τ| = 1) (hw' : 1 / (8 * d) ≤ τ * w o) (hv' : 1 / (8 * d) ≤ τ * v o) (hρ : 0 ≤ ρ)
    (h : ∀ i, i ≠ o → |w i - v i| ≤ ρ) : dist w v ≤ 9 * d ^ 2 * ρ := by
  classical
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos o)
  have hd0 : (0 : ℝ) < d := by linarith
  -- the special coordinate
  have h1 : (w o - v o) * (w o + v o) = ∑ i ∈ Finset.univ.erase o, (v i ^ 2 - w i ^ 2) := by
    have g1 := sum_sq_of_norm_eq_one hw
    have g2 := sum_sq_of_norm_eq_one hv
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o)] at g1 g2
    rw [Finset.sum_sub_distrib]
    linarith
  have h2 : ∀ i ∈ Finset.univ.erase o, |v i ^ 2 - w i ^ 2| ≤ 2 * ρ := by
    intro i hi
    have g1 := h i (Finset.ne_of_mem_erase hi)
    have g2 : |v i + w i| ≤ 2 := by
      have g4 := abs_le.1 (abs_coord_le_one hw i)
      have g5 := abs_le.1 (abs_coord_le_one hv i)
      exact abs_le.2 ⟨by linarith [g4.1, g5.1], by linarith [g4.2, g5.2]⟩
    have g3 : v i ^ 2 - w i ^ 2 = (v i + w i) * -(w i - v i) := by ring
    rw [g3, abs_mul, abs_neg]
    exact mul_le_mul g2 g1 (abs_nonneg _) (by norm_num)
  have hcard : ((Finset.univ.erase o : Finset (Fin d)).card : ℝ) ≤ d := by
    have g1 : (Finset.univ.erase o : Finset (Fin d)).card ≤ d := by
      refine (Finset.card_erase_le).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast g1
  have h3 : |(w o - v o) * (w o + v o)| ≤ d * (2 * ρ) := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by linarith)
  have h4 : 1 / (4 * d) ≤ |w o + v o| := by
    have g1 : 1 / (4 * d : ℝ) = 1 / (8 * d) + 1 / (8 * d) := by ring
    have g2 : τ * (w o + v o) ≤ |w o + v o| := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, hτ, one_mul]
    rw [g1]
    linarith
  have h5 : |w o - v o| ≤ 8 * d ^ 2 * ρ := by
    rw [abs_mul] at h3
    have g1 : |w o - v o| * (1 / (4 * d)) ≤ d * (2 * ρ) := (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans h3
    rw [mul_one_div, div_le_iff₀ (by positivity)] at g1
    linarith
  calc dist w v ≤ ∑ i, |w i - v i| := dist_le_sum_coord w v
    _ = |w o - v o| + ∑ i ∈ Finset.univ.erase o, |w i - v i| :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ |w i - v i|) (Finset.mem_univ o)).symm
    _ ≤ 8 * d ^ 2 * ρ + d * ρ := by
        refine add_le_add h5 ((Finset.sum_le_card_nsmul _ _ ρ fun i hi ↦ h i (Finset.ne_of_mem_erase hi)).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hρ
    _ ≤ 9 * d ^ 2 * ρ := by nlinarith [mul_nonneg hd0.le hρ]

#report in /-- **Directions near a given one.** -/
theorem card_directions_le (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : ∀ w ∈ S, ‖w‖ = 1) {φ : ℝ} (hφ : 0 < φ)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → φ ≤ dist v w) (o : Fin d) {τ : ℝ} (hτ : |τ| = 1)
    (hpos : ∀ w ∈ S, 1 / (8 * d) ≤ τ * w o) (v : EuclideanSpace ℝ (Fin d)) {ψ : ℝ} (hψ : 0 ≤ ψ)
    (hv : ∀ w ∈ S, ∀ i, |w i - v i| ≤ ψ) : (S.card : ℝ) ≤ 2 ^ d * (10 * d ^ 2 * ψ / φ + 1) ^ (d - 1) := by
  classical
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos o)
  have hρ : 0 < φ / (10 * d ^ 2) := by positivity
  have hq : 0 ≤ ψ / (φ / (10 * d ^ 2)) := div_nonneg hψ hρ.le
  have hle : ∀ i, (if i = o then (0 : ℝ) else -(ψ / (φ / (10 * d ^ 2)))) ≤
      if i = o then 0 else ψ / (φ / (10 * d ^ 2)) := by
    intro i
    by_cases hi : i = o
    · exact (ite_eq_left hi).le.trans (ite_eq_left hi).ge
    · rw [ite_eq_right hi, ite_eq_right hi]
      linarith
  have hlo : ∀ w ∈ S, ∀ i, (if i = o then (0 : ℝ) else -(ψ / (φ / (10 * d ^ 2)))) ≤
      if i = o then 0 else (w i - v i) / (φ / (10 * d ^ 2)) := by
    intro w hw i
    by_cases hi : i = o
    · exact (ite_eq_left hi).le.trans (ite_eq_left hi).ge
    · rw [ite_eq_right hi, ite_eq_right hi, ← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.1 (hv w hw i)).1 hρ.le
  have hhi : ∀ w ∈ S, ∀ i, (if i = o then (0 : ℝ) else (w i - v i) / (φ / (10 * d ^ 2))) ≤
      if i = o then 0 else ψ / (φ / (10 * d ^ 2)) := by
    intro w hw i
    by_cases hi : i = o
    · exact (ite_eq_left hi).le.trans (ite_eq_left hi).ge
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact div_le_div_of_nonneg_right (abs_le.1 (hv w hw i)).2 hρ.le
  have hinj : ∀ w ∈ S, ∀ u ∈ S, (∀ i, ⌊if i = o then (0 : ℝ) else (w i - v i) / (φ / (10 * d ^ 2))⌋ =
      ⌊if i = o then (0 : ℝ) else (u i - v i) / (φ / (10 * d ^ 2))⌋) → w = u := by
    intro w hw u hu hwu
    by_contra hne
    have h2 : ∀ i, i ≠ o → |w i - u i| ≤ φ / (10 * d ^ 2) := by
      intro i hi
      have h3 := hwu i
      rw [ite_eq_right hi, ite_eq_right hi] at h3
      have h4 := Int.abs_sub_lt_one_of_floor_eq_floor h3
      have h5 : (w i - v i) / (φ / (10 * d ^ 2)) - (u i - v i) / (φ / (10 * d ^ 2)) =
          (w i - u i) / (φ / (10 * d ^ 2)) := by
        rw [← sub_div]
        congr 1
        ring
      rw [h5, abs_div, abs_of_pos hρ, div_lt_one hρ] at h4
      exact h4.le
    have h6 := dist_le_of_coord (hS w hw) (hS u hu) o hτ (hpos w hw) (hpos u hu) hρ.le h2
    have h7 := hsep w hw u hu hne
    have h8 : 9 * (d : ℝ) ^ 2 * (φ / (10 * d ^ 2)) = 9 / 10 * (10 * d ^ 2 * (φ / (10 * d ^ 2))) := by ring
    rw [h8, mul_div_cancel₀ φ (by positivity)] at h6
    linarith
  have h1 : (S.card : ℝ) ≤ ∏ i, ((if i = o then (0 : ℝ) else ψ / (φ / (10 * d ^ 2))) -
      (if i = o then (0 : ℝ) else -(ψ / (φ / (10 * d ^ 2)))) + 2) :=
    card_le_prod_of_floor S (fun w i ↦ if i = o then 0 else (w i - v i) / (φ / (10 * d ^ 2)))
      (fun i ↦ if i = o then 0 else -(ψ / (φ / (10 * d ^ 2)))) (fun i ↦ if i = o then 0 else ψ / (φ / (10 * d ^ 2)))
      hle hlo hhi hinj
  refine h1.trans ?_
  have h2 : 10 * (d : ℝ) ^ 2 * ψ / φ = ψ / (φ / (10 * d ^ 2)) := by
    rw [div_div_eq_mul_div]
    ring
  rw [h2]
  refine prod_le_of_special o _ (fun i ↦ ?_) (by norm_num) ?_ fun i hi ↦ ?_
  · by_cases hi : i = o
    · rw [ite_eq_left hi, ite_eq_left hi]
      norm_num
    · rw [ite_eq_right hi, ite_eq_right hi]
      linarith
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hi, ite_eq_right hi]
    linarith

#report in /-- **All directions.** -/
theorem card_all_directions_le (hd : 1 ≤ d) (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : ∀ w ∈ V, ‖w‖ = 1) {φ : ℝ}
    (hφ : 0 < φ) (hφ2 : φ < 2) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w) :
    (V.card : ℝ) ≤ 2 * d * 2 ^ d * (10 * d ^ 2 + 2) ^ (d - 1) * (φ⁻¹) ^ (d - 1) := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let sg : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsg : ∀ b, |sg b| = 1 := by
    intro b
    cases b
    · change |(-1 : ℝ)| = 1
      rw [abs_neg, abs_one]
    · change |(1 : ℝ)| = 1
      exact abs_one
  -- each unit vector has a coordinate away from `0`
  have h1 : ∀ w ∈ V, ∃ r : Fin d × Bool, 1 / (8 * d) ≤ sg r.2 * w r.1 := by
    intro w hw
    by_contra hcon
    have h2 : ∀ i, w i ^ 2 ≤ (1 / (8 * d)) ^ 2 := by
      intro i
      refine sq_le_sq' ?_ ?_
      · have h3 := not_le.1 fun h ↦ hcon ⟨(i, false), h⟩
        have h4 : sg false * w i = -w i := neg_one_mul _
        change sg false * w i < _ at h3
        rw [h4] at h3
        linarith
      · have h3 := not_le.1 fun h ↦ hcon ⟨(i, true), h⟩
        have h4 : sg true * w i = w i := one_mul _
        change sg true * w i < _ at h3
        rw [h4] at h3
        exact h3.le
    have h5 := sum_sq_of_norm_eq_one (hV w hw)
    have h6 : ∑ i, w i ^ 2 ≤ d * (1 / (8 * d)) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h2 i).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h7 : (d : ℝ) * (1 / (8 * d)) ^ 2 < 1 := by
      have h8 : (d : ℝ) * (1 / (8 * d)) ^ 2 = 8 * d * (1 / (8 * d)) * (1 / (8 * d)) / 8 := by ring
      have h9 : 1 / (8 * d : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      rw [h8, mul_div_cancel₀ 1 (by positivity)]
      linarith
    linarith
  have h2 : V ⊆ (Finset.univ : Finset (Fin d × Bool)).biUnion fun r ↦ V.filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1 := by
    intro w hw
    obtain ⟨r, hr⟩ := h1 w hw
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, Finset.mem_filter.2 ⟨hw, hr⟩⟩
  have h3 : ∀ r : Fin d × Bool, ((V.filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1).card : ℝ) ≤
      2 ^ d * ((10 * d ^ 2 + 2) * φ⁻¹) ^ (d - 1) := by
    intro r
    have h4 := card_directions_le (V.filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1)
      (fun w hw ↦ hV w (Finset.mem_filter.1 hw).1) hφ
      (fun v hv w hw ↦ hsep v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1) r.1 (hsg r.2)
      (fun w hw ↦ (Finset.mem_filter.1 hw).2) 0 zero_le_one (fun w hw i ↦ by
        have h5 := abs_coord_le_one (hV w (Finset.mem_filter.1 hw).1) i
        rw [PiLp.zero_apply, sub_zero]
        exact h5)
    refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
    have h5 : 1 ≤ 2 * φ⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hφ]
      linarith
    have h6 : 10 * (d : ℝ) ^ 2 * 1 / φ = 10 * d ^ 2 * φ⁻¹ := by
      rw [mul_one, div_eq_mul_inv]
    rw [h6]
    linarith
  have h4 : V.card ≤ ∑ r : Fin d × Bool, (V.filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1).card :=
    (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h5 : (V.card : ℝ) ≤ ∑ r : Fin d × Bool, ((V.filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1).card : ℝ) := by
    exact_mod_cast h4
  refine h5.trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ h3 r).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_pow]
  push_cast
  ring

end LightRoadNetworks
