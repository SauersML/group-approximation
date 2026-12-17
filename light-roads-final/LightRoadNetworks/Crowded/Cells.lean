/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Counting with integer parts

A finite family that is told apart by the integer parts of finitely many bounded real functions has at most
`∏ (length of the range + 2)` members. In particular a set of points in a ball of `ℝ ^ d` with mutual distances at least
`r` has at most a constant times `(R / r) ^ d` members.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

#report in /-- Counting vectors of integers in a box. -/
theorem card_le_prod_int {ι : Type*} [Fintype ι] (T : Finset (ι → ℤ)) (lo hi : ι → ℝ) (hle : ∀ i, lo i ≤ hi i)
    (hlo : ∀ z ∈ T, ∀ i, ⌊lo i⌋ ≤ z i) (hhi : ∀ z ∈ T, ∀ i, z i ≤ ⌊hi i⌋) :
    (T.card : ℝ) ≤ ∏ i, (hi i - lo i + 2) := by
  classical
  have h1 : T.card ≤ (Fintype.piFinset fun i ↦ Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card := by
    refine Finset.card_le_card fun z hz ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ⟨hlo z hz i, hhi z hz i⟩
  have h2 : ((Fintype.piFinset fun i ↦ Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℝ) =
      ∏ i, ((Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
  calc (T.card : ℝ) ≤ ((Fintype.piFinset fun i ↦ Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℝ) := by exact_mod_cast h1
    _ = ∏ i, ((Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℝ) := h2
    _ ≤ ∏ i, (hi i - lo i + 2) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
        have h3 : ⌊lo i⌋ ≤ ⌊hi i⌋ := Int.floor_le_floor (hle i)
        have h4 : ((Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℤ) = ⌊hi i⌋ + 1 - ⌊lo i⌋ := by
          rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
        have h5 : ((Finset.Icc ⌊lo i⌋ ⌊hi i⌋).card : ℝ) = (⌊hi i⌋ : ℝ) + 1 - ⌊lo i⌋ := by exact_mod_cast h4
        have h6 := Int.floor_le (hi i)
        have h7 := Int.lt_floor_add_one (lo i)
        rw [h5]
        linarith

#report in /-- Counting with integer parts. -/
theorem card_le_prod_of_floor {α ι : Type*} [Fintype ι] (S : Finset α) (f : α → ι → ℝ) (lo hi : ι → ℝ)
    (hle : ∀ i, lo i ≤ hi i) (hlo : ∀ a ∈ S, ∀ i, lo i ≤ f a i) (hhi : ∀ a ∈ S, ∀ i, f a i ≤ hi i)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, (∀ i, ⌊f a i⌋ = ⌊f b i⌋) → a = b) :
    (S.card : ℝ) ≤ ∏ i, (hi i - lo i + 2) := by
  classical
  have h1 : Set.InjOn (fun a i ↦ ⌊f a i⌋) (S : Set α) := fun a ha b hb hab ↦ hinj a ha b hb fun i ↦ congrFun hab i
  rw [← Finset.card_image_of_injOn h1]
  refine card_le_prod_int _ lo hi hle (fun z hz i ↦ ?_) fun z hz i ↦ ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact Int.floor_le_floor (hlo a ha i)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact Int.floor_le_floor (hhi a ha i)

#report in /-- Counting along a map: at most `M` members over each value. -/
theorem card_le_card_image_mul {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) {M : ℝ}
    (h : ∀ b ∈ S.image f, ((S.filter fun a ↦ f a = b).card : ℝ) ≤ M) : (S.card : ℝ) ≤ (S.image f).card * M := by
  have h1 : (S.card : ℝ) = ∑ b ∈ S.image f, ((S.filter fun a ↦ f a = b).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun a ha ↦ Finset.mem_image_of_mem f ha
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]

#report in /-- A product over `Fin d` in which one factor is at most `K` and all others are at most `K * x`. -/
theorem prod_le_of_special {d : ℕ} (o : Fin d) (g : Fin d → ℝ) (h0 : ∀ i, 0 ≤ g i) {K x : ℝ} (hK : 0 ≤ K)
    (ho : g o ≤ K) (hi : ∀ i, i ≠ o → g i ≤ K * x) : ∏ i, g i ≤ K ^ d * x ^ (d - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ o)]
  have h1 : ∏ i ∈ Finset.univ.erase o, g i ≤ (K * x) ^ (d - 1) := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ h0 i) fun i h ↦ hi i (Finset.ne_of_mem_erase h)).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
  have h2 : 0 ≤ ∏ i ∈ Finset.univ.erase o, g i := Finset.prod_nonneg fun i _ ↦ h0 i
  have h3 : d - 1 + 1 = d := Nat.succ_pred_eq_of_pos (Fin.pos o)
  calc g o * ∏ i ∈ Finset.univ.erase o, g i ≤ K * (K * x) ^ (d - 1) := mul_le_mul ho h1 h2 hK
    _ = K ^ (d - 1 + 1) * x ^ (d - 1) := by
        rw [mul_pow, pow_succ]
        ring
    _ = K ^ d * x ^ (d - 1) := by rw [h3]

variable {d : ℕ}

#report in /-- The distance of two points is at most the sum of the distances of their coordinates. -/
theorem dist_le_sum_coord (x y : EuclideanSpace ℝ (Fin d)) : dist x y ≤ ∑ i, |x i - y i| := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin d ↦ |x i - y i|)
    (fun i _ ↦ abs_nonneg _)
  simpa only [Real.dist_eq] using h

#report in /-- A difference of coordinates is at most the distance. -/
theorem abs_coord_sub_le (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i - y i| ≤ dist x y := by
  have h := PiLp.norm_apply_le (x - y) i
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h

#report in /-- **Packing.** Points in a ball of radius `R` with mutual distances at least `r`. -/
theorem card_le_of_separated (S : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hS : ∀ y ∈ S, dist y x ≤ R) (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r ≤ dist y z) :
    (S.card : ℝ) ≤ (2 * R * (d + 1) / r + 2) ^ d := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hρ : 0 < r / (d + 1) := div_pos hr hd
  have hRρ : 0 ≤ R / (r / (d + 1)) := div_nonneg hR hρ.le
  have hlo : ∀ y ∈ S, ∀ i, -(R / (r / (d + 1))) ≤ (y i - x i) / (r / (d + 1)) := by
    intro y hy i
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.1 ((abs_coord_sub_le y x i).trans (hS y hy))).1 hρ.le
  have hhi : ∀ y ∈ S, ∀ i, (y i - x i) / (r / (d + 1)) ≤ R / (r / (d + 1)) := fun y hy i ↦
    div_le_div_of_nonneg_right (abs_le.1 ((abs_coord_sub_le y x i).trans (hS y hy))).2 hρ.le
  have hinj : ∀ y ∈ S, ∀ z ∈ S, (∀ i, ⌊(y i - x i) / (r / (d + 1))⌋ = ⌊(z i - x i) / (r / (d + 1))⌋) → y = z := by
    intro y hy z hz hyz
    by_contra hne
    have h1 := hsep y hy z hz hne
    have h2 : ∀ i, |y i - z i| ≤ r / (d + 1) := by
      intro i
      have h3 := Int.abs_sub_lt_one_of_floor_eq_floor (hyz i)
      have h4 : (y i - x i) / (r / (d + 1)) - (z i - x i) / (r / (d + 1)) = (y i - z i) / (r / (d + 1)) := by
        rw [← sub_div]
        congr 1
        ring
      rw [h4, abs_div, abs_of_pos hρ, div_lt_one hρ] at h3
      exact h3.le
    have h5 : dist y z ≤ d * (r / (d + 1)) := by
      refine (dist_le_sum_coord y z).trans ((Finset.sum_le_sum fun i _ ↦ h2 i).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 : d * (r / (d + 1)) < r := by
      rw [mul_div_assoc', div_lt_iff₀ hd]
      nlinarith
    linarith
  have h : (S.card : ℝ) ≤ ∏ _i : Fin d, (R / (r / (d + 1)) - -(R / (r / (d + 1))) + 2) :=
    card_le_prod_of_floor S (fun y i ↦ (y i - x i) / (r / (d + 1))) (fun _ ↦ -(R / (r / (d + 1))))
      (fun _ ↦ R / (r / (d + 1))) (fun _ ↦ (neg_nonpos.2 hRρ).trans hRρ) hlo hhi hinj
  have h2 : R / (r / (d + 1)) - -(R / (r / (d + 1))) + 2 = 2 * R * (d + 1) / r + 2 := by
    rw [div_div_eq_mul_div]
    ring
  rwa [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

end LightRoadNetworks
