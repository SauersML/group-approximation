/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Statement
public import LightRoadNetworks.Crowded.Directions
public import LightRoadNetworks.Report
/-!
# Boxes at the ends of pairs of points

Let `e`, `e'` be two points at a distance between `D` and `2 * D`, the first near `y₀`, the second near `y₁`. A direction `w`
that is nearly that from `e` to `e'`, and the box around `e` in the tiling that belongs to `w`, make a pair `(w, z)`. This
file counts such pairs, for given `y₀` and `y₁`.

The line through `e` with direction `w` meets a fixed hyperplane near `y₀` in a point, the foot. There are few cells of the
hyperplane in which the foot can be. If the cell is known, then `w` is known up to the size of the neighbourhood of `y₁`. If
the cell and `w` are known, then few boxes are left.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

#report in /-- **Boxes that meet a small set.** -/
theorem card_boxes_le (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {h s : ℝ} (hh : 0 < h)
    (hs : 0 < s) (y₀ : EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin d → ℤ)) {A B K x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hAK : 2 * A + 2 ≤ K) (hBK : 2 * B + 2 ≤ K * x)
    (hZ : ∀ z ∈ Z, ∃ e, z = boxIndex b o h s e ∧ |inner ℝ (b o) (e - y₀)| ≤ A * h ∧
      ∀ i, i ≠ o → |inner ℝ (b i) (e - y₀)| ≤ B * s) : (Z.card : ℝ) ≤ K ^ d * x ^ (d - 1) := by
  have hside : ∀ i, 0 < (if i = o then h else s) := by
    intro i
    by_cases hi : i = o
    · rw [ite_eq_left hi]
      exact hh
    · rw [ite_eq_right hi]
      exact hs
  have hAB : ∀ i, 0 ≤ (if i = o then A else B) := by
    intro i
    by_cases hi : i = o
    · rw [ite_eq_left hi]
      exact hA
    · rw [ite_eq_right hi]
      exact hB
  have key : ∀ z ∈ Z, ∀ i,
      ⌊inner ℝ (b i) y₀ / (if i = o then h else s) - (if i = o then A else B)⌋ ≤ z i ∧
        z i ≤ ⌊inner ℝ (b i) y₀ / (if i = o then h else s) + (if i = o then A else B)⌋ := by
    intro z hz i
    obtain ⟨e, hze, h1, h2⟩ := hZ z hz
    have h3 : |inner ℝ (b i) (e - y₀)| ≤ (if i = o then A else B) * (if i = o then h else s) := by
      by_cases hi : i = o
      · rw [ite_eq_left hi, ite_eq_left hi, hi]
        exact h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact h2 i hi
    have h4 : inner ℝ (b i) e / (if i = o then h else s) =
        inner ℝ (b i) y₀ / (if i = o then h else s) + inner ℝ (b i) (e - y₀) / (if i = o then h else s) := by
      rw [← add_div, inner_sub_right]
      congr 1
      ring
    have h5 : |inner ℝ (b i) (e - y₀) / (if i = o then h else s)| ≤ if i = o then A else B := by
      rw [abs_div, abs_of_pos (hside i), div_le_iff₀ (hside i)]
      exact h3
    have h6 := abs_le.1 h5
    have h7 : z i = ⌊inner ℝ (b i) e / (if i = o then h else s)⌋ := congrFun hze i
    rw [h7, h4]
    exact ⟨Int.floor_le_floor (by linarith [h6.1]), Int.floor_le_floor (by linarith [h6.2])⟩
  have hring : ∀ i, inner ℝ (b i) y₀ / (if i = o then h else s) + (if i = o then A else B) -
      (inner ℝ (b i) y₀ / (if i = o then h else s) - (if i = o then A else B)) + 2 =
      2 * (if i = o then A else B) + 2 := fun i ↦ by ring
  have h7 : (Z.card : ℝ) ≤ ∏ i, (2 * (if i = o then A else B) + 2) :=
    (card_le_prod_int Z (fun i ↦ inner ℝ (b i) y₀ / (if i = o then h else s) - (if i = o then A else B))
      (fun i ↦ inner ℝ (b i) y₀ / (if i = o then h else s) + (if i = o then A else B))
      (fun i ↦ (sub_le_self _ (hAB i)).trans (le_add_of_nonneg_right (hAB i)))
      (fun z hz i ↦ (key z hz i).1) (fun z hz i ↦ (key z hz i).2)).trans
      (le_of_eq (Finset.prod_congr rfl fun i _ ↦ hring i))
  refine h7.trans (prod_le_of_special o _ (fun i ↦ ?_) hK ?_ fun i hi ↦ ?_)
  · have h8 := hAB i
    linarith
  · rw [ite_eq_left rfl]
    exact hAK
  · rw [ite_eq_right hi]
    exact hBK

/-- The point in which the line through `e` with direction `w` meets the hyperplane on which the coordinate `a` is the same
as for `y₀`. -/
noncomputable def foot (a : Fin d) (y₀ w e : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  e - ((e a - y₀ a) / w a) • w

#report in theorem foot_apply (a : Fin d) (y₀ w e : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    foot a y₀ w e i = e i - (e a - y₀ a) / w a * w i := by
  unfold foot
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

#report in /-- The foot is near `y₀` if `e` is and if the direction is not nearly parallel to the hyperplane. -/
theorem foot_bounds {a : Fin d} {y₀ w e : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hw : ‖w‖ = 1)
    (ha : 1 / (8 * d) ≤ |w a|) (he : dist e y₀ ≤ ρ) :
    |(e a - y₀ a) / w a| ≤ 8 * d * ρ ∧ foot a y₀ w e a = y₀ a ∧ ∀ i, |foot a y₀ w e i - y₀ i| ≤ 9 * d * ρ := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos a)
  have hρ : 0 ≤ ρ := dist_nonneg.trans he
  have hwa : 0 < |w a| := lt_of_lt_of_le (by positivity) ha
  have h1 : 1 ≤ |w a| * (8 * d) := (div_le_iff₀ (by positivity)).1 ha
  have h2 : |(e a - y₀ a) / w a| ≤ 8 * d * ρ := by
    rw [abs_div, div_le_iff₀ hwa]
    refine ((abs_coord_sub_le e y₀ a).trans he).trans ?_
    have h3 := mul_le_mul_of_nonneg_left h1 hρ
    linarith
  refine ⟨h2, ?_, fun i ↦ ?_⟩
  · rw [foot_apply, div_mul_cancel₀ _ (abs_pos.1 hwa)]
    ring
  · have h3 : foot a y₀ w e i - y₀ i = (e i - y₀ i) - (e a - y₀ a) / w a * w i := by
      rw [foot_apply]
      ring
    have h4 : |(e a - y₀ a) / w a * w i| ≤ 8 * d * ρ := by
      rw [abs_mul]
      have h5 := mul_le_mul h2 (abs_coord_le_one hw i) (abs_nonneg _) (by positivity)
      rwa [mul_one] at h5
    rw [h3]
    have h5 := abs_le.1 ((abs_coord_sub_le e y₀ i).trans he)
    have h6 := mul_le_mul_of_nonneg_right hd hρ
    have h7 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith [h5.1, h7.2], by linarith [h5.2, h7.1]⟩

#report in /-- From the foot the point `y₁` is seen nearly in the direction `w`, or opposite to it. -/
theorem exists_norm_sub_foot_le {a : Fin d} {y₀ y₁ w e e' : EuclideanSpace ℝ (Fin d)} {D φ ρ' σ : ℝ} (hD : 0 < D)
    (hσ : |σ| = 1) (hl : |(e a - y₀ a) / w a| ≤ D / 2) (h1 : dist e' y₁ ≤ ρ') (h2 : D ≤ dist e e')
    (h3 : dist e e' ≤ 2 * D) (h4 : ‖σ • w - (dist e e')⁻¹ • (e' - e)‖ ≤ φ) :
    ∃ ν : ℝ, D / 2 ≤ ν ∧ ‖y₁ - foot a y₀ w e - (σ * ν) • w‖ ≤ ρ' + 2 * D * φ := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hδ : 0 < dist e e' := hD.trans_le h2
  refine ⟨dist e e' + σ * ((e a - y₀ a) / w a), ?_, ?_⟩
  · have h6 : |σ * ((e a - y₀ a) / w a)| ≤ D / 2 := by
      rw [abs_mul, hσ, one_mul]
      exact hl
    have h7 := (abs_le.1 h6).1
    linarith
  · have h6 : y₁ - foot a y₀ w e - (σ * (dist e e' + σ * ((e a - y₀ a) / w a))) • w =
        (y₁ - e') - dist e e' • (σ • w - (dist e e')⁻¹ • (e' - e)) := by
      have h7 : dist e e' • (σ • w - (dist e e')⁻¹ • (e' - e)) = (dist e e' * σ) • w - (e' - e) := by
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      have h8 : σ * (dist e e' + σ * ((e a - y₀ a) / w a)) = dist e e' * σ + (e a - y₀ a) / w a := by
        rw [mul_add, ← mul_assoc, hσ2, one_mul, mul_comm σ]
      rw [h7, h8, add_smul]
      unfold foot
      abel
    rw [h6]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm, dist_comm]
      exact h1
    · rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_mul h3 h4 (norm_nonneg _) (by linarith)

#report in /-- If two feet are close, then so are the directions. -/
theorem norm_sub_le_of_foot {a : Fin d} {y₀ y₁ w e e' w₀ e₀ e₀' : EuclideanSpace ℝ (Fin d)} {D φ ρ' σ δ : ℝ}
    (hD : 0 < D) (hσ : |σ| = 1) (hw : ‖w‖ = 1) (hw₀ : ‖w₀‖ = 1) (hl : |(e a - y₀ a) / w a| ≤ D / 2)
    (hl₀ : |(e₀ a - y₀ a) / w₀ a| ≤ D / 2) (h1 : dist e' y₁ ≤ ρ') (h1₀ : dist e₀' y₁ ≤ ρ') (h2 : D ≤ dist e e')
    (h2₀ : D ≤ dist e₀ e₀') (h3 : dist e e' ≤ 2 * D) (h3₀ : dist e₀ e₀' ≤ 2 * D)
    (h4 : ‖σ • w - (dist e e')⁻¹ • (e' - e)‖ ≤ φ) (h4₀ : ‖σ • w₀ - (dist e₀ e₀')⁻¹ • (e₀' - e₀)‖ ≤ φ)
    (h5 : dist (foot a y₀ w e) (foot a y₀ w₀ e₀) ≤ δ) : ‖w - w₀‖ ≤ 4 * (2 * ρ' + 4 * D * φ + δ) / D := by
  obtain ⟨ν, hν, h6⟩ := exists_norm_sub_foot_le hD hσ hl h1 h2 h3 h4
  obtain ⟨ν₀, hν₀, h7⟩ := exists_norm_sub_foot_le hD hσ hl₀ h1₀ h2₀ h3₀ h4₀
  have h8 : ‖(σ * ν) • w - (σ * ν₀) • w₀‖ ≤ 2 * ρ' + 4 * D * φ + δ := by
    have g1 : (σ * ν) • w - (σ * ν₀) • w₀ = (y₁ - foot a y₀ w₀ e₀ - (σ * ν₀) • w₀) -
        (y₁ - foot a y₀ w e - (σ * ν) • w) + (foot a y₀ w₀ e₀ - foot a y₀ w e) := by abel
    rw [g1]
    have g2 := norm_add_le (y₁ - foot a y₀ w₀ e₀ - (σ * ν₀) • w₀ - (y₁ - foot a y₀ w e - (σ * ν) • w))
      (foot a y₀ w₀ e₀ - foot a y₀ w e)
    have g3 := norm_sub_le (y₁ - foot a y₀ w₀ e₀ - (σ * ν₀) • w₀) (y₁ - foot a y₀ w e - (σ * ν) • w)
    have g4 : ‖foot a y₀ w₀ e₀ - foot a y₀ w e‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact h5
    linarith
  have hn : ∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin d)), 0 ≤ μ → ‖(σ * μ) • v‖ = μ * ‖v‖ := by
    intro μ v hμ
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hμ]
  have h9 : |ν - ν₀| ≤ 2 * ρ' + 4 * D * φ + δ := by
    have g1 := abs_norm_sub_norm_le ((σ * ν) • w) ((σ * ν₀) • w₀)
    rw [hn ν w (by linarith), hn ν₀ w₀ (by linarith), hw, hw₀, mul_one, mul_one] at g1
    exact g1.trans h8
  have h10 : ν * ‖w - w₀‖ ≤ 2 * (2 * ρ' + 4 * D * φ + δ) := by
    rw [← hn ν (w - w₀) (by linarith)]
    have g1 : (σ * ν) • (w - w₀) = ((σ * ν) • w - (σ * ν₀) • w₀) + (σ * ν₀ - σ * ν) • w₀ := by
      rw [smul_sub, sub_smul]
      abel
    have g2 : ‖(σ * ν₀ - σ * ν) • w₀‖ = |ν - ν₀| := by
      rw [norm_smul, hw₀, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul, hσ, one_mul, abs_sub_comm]
    rw [g1]
    refine (norm_add_le _ _).trans ?_
    rw [g2]
    linarith
  rw [le_div_iff₀ hD]
  have h11 := mul_le_mul_of_nonneg_right hν (norm_nonneg (w - w₀))
  linarith

/-- The constant in `card_pair_boxes_le`. -/
def pairConst (d : ℕ) : ℕ :=
  (18 * d * (d + 1) + 2) ^ d * (2 ^ d * (120 * d ^ 2 * (d + 2) + 1) ^ (d - 1) * (8 * (d + 1) + 2) ^ d)

#report in /-- **Boxes at the ends of pairs.** -/
theorem card_pair_boxes_le {V : Finset (EuclideanSpace ℝ (Fin d))} (hV : ∀ w ∈ V, ‖w‖ = 1) {φ : ℝ} (hφ : 0 < φ)
    (hφ1 : φ ≤ 1 / (16 * d)) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w)
    (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d)
    (hframe : ∀ w ∈ V, frame w o = w) {D h s : ℝ} (hD : 0 < D) (hh : 0 < h) (hhD : h ≤ D) (hs : s = φ * h)
    (y₀ y₁ : EuclideanSpace ℝ (Fin d)) {ρ ρ' A A' σ : ℝ} (hσ : |σ| = 1) (hA : 1 ≤ A) (hA' : 1 ≤ A') (hρ0 : 0 ≤ ρ)
    (hρ'0 : 0 ≤ ρ') (hρA : ρ ≤ (d + 1) * A * s) (hρA' : ρ' ≤ (d + 1) * A' * s) (hρh : ρ ≤ 2 * (d + 1) * h)
    (hρD : ρ + ρ' ≤ D / (16 * d)) (T : Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ)))
    (hT : ∀ t ∈ T, t.1 ∈ V ∧ ∃ e e' : EuclideanSpace ℝ (Fin d), dist e y₀ ≤ ρ ∧ dist e' y₁ ≤ ρ' ∧ D ≤ dist e e' ∧
      dist e e' ≤ 2 * D ∧ ‖σ • t.1 - (dist e e')⁻¹ • (e' - e)‖ ≤ φ ∧ t.2 = boxIndex (frame t.1) o h s e) :
    (T.card : ℝ) ≤ pairConst d * A ^ (d - 1) * A' ^ (d - 1) := by
  classical
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA'0 : 0 ≤ A' := zero_le_one.trans hA'
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos o)
  have hd0 : (0 : ℝ) < d := by linarith
  have hs0 : 0 < s := by
    rw [hs]
    exact mul_pos hφ hh
  have hsD : s ≤ φ * D := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left hhD hφ.le
  have hTV : ∀ t ∈ T, t.1 ∈ V := fun t ht ↦ (hT t ht).1
  have hT2 := fun t (ht : t ∈ T) ↦ (hT t ht).2
  choose! e e' he he' hD1 hD2 hdir hbox using hT2
  have hD16 : D / (16 * d) * (16 * d) = D := div_mul_cancel₀ _ (by positivity)
  have hρρ : (ρ + ρ') * (16 * d) ≤ D := by
    have g1 := mul_le_mul_of_nonneg_right hρD (by positivity : (0 : ℝ) ≤ 16 * d)
    rwa [hD16] at g1
  have hρ16 : 16 * d * ρ ≤ D := by
    have g1 : 0 ≤ ρ' * (16 * d) := mul_nonneg hρ'0 (by positivity)
    linarith
  -- a coordinate in which `y₀` and `y₁` are far from each other
  obtain ⟨a, τ, hτ, ha⟩ : ∃ (a : Fin d) (τ : ℝ), |τ| = 1 ∧ D / (2 * d) ≤ τ * (y₁ a - y₀ a) := by
    have g1 : ∃ a : Fin d, D / (2 * d) ≤ |y₁ a - y₀ a| := by
      by_contra hcon
      have g2 : ∀ i ∈ (Finset.univ : Finset (Fin d)), |y₁ i - y₀ i| ≤ D / (2 * d) := fun i _ ↦
        (not_le.1 fun g ↦ hcon ⟨i, g⟩).le
      have g3 := (dist_le_sum_coord y₁ y₀).trans (Finset.sum_le_card_nsmul _ _ _ g2)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g3
      have g4 : (d : ℝ) * (D / (2 * d)) = 2 * d * (D / (2 * d)) / 2 := by ring
      rw [g4, mul_div_cancel₀ D (by positivity)] at g3
      have g5 := dist_triangle4 (e t₁) y₀ y₁ (e' t₁)
      have g6 := he t₁ ht₁
      have g7 := he' t₁ ht₁
      have g8 := hD1 t₁ ht₁
      rw [dist_comm y₀ y₁, dist_comm y₁ (e' t₁)] at g5
      have g9 : (ρ + ρ') * 16 ≤ (ρ + ρ') * (16 * d) :=
        mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hρ0 hρ'0)
      linarith
    obtain ⟨a, g1⟩ := g1
    rcases le_total 0 (y₁ a - y₀ a) with g2 | g2
    · exact ⟨a, 1, abs_one, by rwa [one_mul, ← abs_of_nonneg g2]⟩
    · exact ⟨a, -1, by rw [abs_neg, abs_one], by rwa [neg_one_mul, ← abs_of_nonpos g2]⟩
  -- in this coordinate all directions are away from `0`
  have hτσ : |τ * σ| = 1 := by rw [abs_mul, hτ, hσ, one_mul]
  have hpos : ∀ t ∈ T, 1 / (8 * d) ≤ τ * σ * t.1 a := by
    intro t ht
    have hδ : 0 < dist (e t) (e' t) := hD.trans_le (hD1 t ht)
    have hτle : ∀ r : ℝ, -|r| ≤ τ * r := by
      intro r
      have g1 := neg_abs_le (τ * r)
      rwa [abs_mul, hτ, one_mul] at g1
    -- the coordinate of `e' - e`
    have g1 : 3 * D / (8 * d) ≤ τ * (e' t a - e t a) := by
      have g2 := hτle (e' t a - y₁ a)
      have g3 := hτle (y₀ a - e t a)
      have g4 := (abs_coord_sub_le (e' t) y₁ a).trans (he' t ht)
      have g5 := (abs_coord_sub_le y₀ (e t) a).trans (le_of_eq_of_le (dist_comm _ _) (he t ht))
      have g6 : D / (2 * d) - D / (16 * d) ≤ τ * (e' t a - e t a) := by
        have g7 : τ * (e' t a - e t a) = τ * (e' t a - y₁ a) + τ * (y₀ a - e t a) + τ * (y₁ a - y₀ a) := by ring
        rw [g7]
        linarith
      have g8 : D / (2 * d) - D / (16 * d) = 7 * D / (16 * d) := by ring
      have g9 : 3 * D / (8 * d) = 7 * D / (16 * d) - D / (16 * d) := by ring
      have g10 : 0 < D / (16 * d) := by positivity
      linarith
    have g2 : 3 / (16 * d) ≤ τ * ((dist (e t) (e' t))⁻¹ * (e' t a - e t a)) := by
      have g3 : τ * ((dist (e t) (e' t))⁻¹ * (e' t a - e t a)) = τ * (e' t a - e t a) / dist (e t) (e' t) := by
        rw [div_eq_mul_inv]
        ring
      rw [g3, le_div_iff₀ hδ]
      refine le_trans ?_ g1
      refine (mul_le_mul_of_nonneg_left (hD2 t ht) (by positivity)).trans (le_of_eq ?_)
      ring
    have g3 : |σ * t.1 a - (dist (e t) (e' t))⁻¹ * (e' t a - e t a)| ≤ φ := by
      refine le_trans ?_ (hdir t ht)
      have g4 := PiLp.norm_apply_le (σ • t.1 - (dist (e t) (e' t))⁻¹ • (e' t - e t)) a
      rwa [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, smul_eq_mul,
        Real.norm_eq_abs] at g4
    have g4 := hτle (σ * t.1 a - (dist (e t) (e' t))⁻¹ * (e' t a - e t a))
    have g5 : τ * σ * t.1 a = τ * (σ * t.1 a - (dist (e t) (e' t))⁻¹ * (e' t a - e t a)) +
        τ * ((dist (e t) (e' t))⁻¹ * (e' t a - e t a)) := by ring
    have g6 : (1 : ℝ) / (8 * d) = 3 / (16 * d) - 1 / (16 * d) := by ring
    rw [g5, g6]
    linarith
  have habs : ∀ t ∈ T, 1 / (8 * d) ≤ |t.1 a| := by
    intro t ht
    refine (hpos t ht).trans ((le_abs_self _).trans (le_of_eq ?_))
    rw [abs_mul, hτσ, one_mul]
  have hfoot := fun t (ht : t ∈ T) ↦ foot_bounds (hV t.1 (hTV t ht)) (habs t ht) (he t ht)
  have hl : ∀ t ∈ T, |(e t a - y₀ a) / t.1 a| ≤ D / 2 := by
    intro t ht
    have g1 := (hfoot t ht).1
    linarith
  -- the cell of the foot
  let cell : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) → Fin d → ℤ :=
    fun t i ↦ ⌊(foot a y₀ t.1 (e t) i - y₀ i) / s⌋
  have hcells : ((T.image cell).card : ℝ) ≤ (18 * d * (d + 1) + 2) ^ d * A ^ (d - 1) := by
    have hq : 0 ≤ 9 * d * ρ / s := by positivity
    have hq2 : 9 * d * ρ / s ≤ 9 * d * (d + 1) * A := by
      rw [div_le_iff₀ hs0]
      have g1 := mul_le_mul_of_nonneg_left hρA (by positivity : (0 : ℝ) ≤ 9 * d)
      linarith
    have key : ∀ z ∈ T.image cell, ∀ i, ⌊if i = a then (0 : ℝ) else -(9 * d * ρ / s)⌋ ≤ z i ∧
        z i ≤ ⌊if i = a then (0 : ℝ) else 9 * d * ρ / s⌋ := by
      intro z hz i
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨_, g2, g3⟩ := hfoot t ht
      change _ ≤ ⌊(foot a y₀ t.1 (e t) i - y₀ i) / s⌋ ∧ ⌊(foot a y₀ t.1 (e t) i - y₀ i) / s⌋ ≤ _
      by_cases hi : i = a
      · rw [ite_eq_left hi, ite_eq_left hi, hi, g2, sub_self, zero_div]
        exact ⟨le_rfl, le_rfl⟩
      · rw [ite_eq_right hi, ite_eq_right hi, ← neg_div]
        have g4 := abs_le.1 (g3 i)
        exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right g4.1 hs0.le),
          Int.floor_le_floor (div_le_div_of_nonneg_right g4.2 hs0.le)⟩
    have hle : ∀ i, (if i = a then (0 : ℝ) else -(9 * d * ρ / s)) ≤ if i = a then 0 else 9 * d * ρ / s := by
      intro i
      by_cases hi : i = a
      · exact (ite_eq_left hi).le.trans (ite_eq_left hi).ge
      · rw [ite_eq_right hi, ite_eq_right hi]
        linarith
    have hprod : ((T.image cell).card : ℝ) ≤ ∏ i, ((if i = a then (0 : ℝ) else 9 * d * ρ / s) -
        (if i = a then (0 : ℝ) else -(9 * d * ρ / s)) + 2) :=
      card_le_prod_int (T.image cell) (fun i ↦ if i = a then (0 : ℝ) else -(9 * d * ρ / s))
        (fun i ↦ if i = a then (0 : ℝ) else 9 * d * ρ / s) hle (fun z hz i ↦ (key z hz i).1)
        (fun z hz i ↦ (key z hz i).2)
    refine hprod.trans (prod_le_of_special a _ (fun i ↦ ?_) (by positivity) ?_ fun i hi ↦ ?_)
    · by_cases hi : i = a
      · rw [ite_eq_left hi, ite_eq_left hi]
        norm_num
      · rw [ite_eq_right hi, ite_eq_right hi]
        linarith
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      have g1 : (0 : ℝ) ≤ 18 * d * (d + 1) := by positivity
      linarith
    · rw [ite_eq_right hi, ite_eq_right hi]
      linarith
  -- the pairs that belong to one cell
  have hfib : ∀ c ∈ T.image cell, ((T.filter fun t ↦ cell t = c).card : ℝ) ≤
      2 ^ d * (120 * d ^ 2 * (d + 2) + 1) ^ (d - 1) * A' ^ (d - 1) * (8 * (d + 1) + 2) ^ d := by
    intro c hc
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 hc
    have hR : ∀ t ∈ T.filter fun t ↦ cell t = cell t₀, t ∈ T := fun t ht ↦ (Finset.mem_filter.1 ht).1
    -- feet in one cell are close
    have hclose : ∀ t ∈ T.filter fun t ↦ cell t = cell t₀, ∀ t' ∈ T.filter fun t ↦ cell t = cell t₀,
        dist (foot a y₀ t.1 (e t)) (foot a y₀ t'.1 (e t')) ≤ d * s := by
      intro t ht t' ht'
      have g1 : cell t = cell t' := (Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 ht').2.symm
      refine (dist_le_sum_coord _ _).trans ((Finset.sum_le_card_nsmul _ _ s fun i _ ↦ ?_).trans (le_of_eq ?_))
      · have g2 : ⌊(foot a y₀ t.1 (e t) i - y₀ i) / s⌋ = ⌊(foot a y₀ t'.1 (e t') i - y₀ i) / s⌋ := congrFun g1 i
        have g3 := Int.abs_sub_lt_one_of_floor_eq_floor g2
        have g4 : (foot a y₀ t.1 (e t) i - y₀ i) / s - (foot a y₀ t'.1 (e t') i - y₀ i) / s =
            (foot a y₀ t.1 (e t) i - foot a y₀ t'.1 (e t') i) / s := by
          rw [← sub_div]
          congr 1
          ring
        rw [g4, abs_div, abs_of_pos hs0, div_lt_one hs0] at g3
        exact g3.le
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- the directions
    have hdirs : (((T.filter fun t ↦ cell t = cell t₀).image fun t ↦ t.1).card : ℝ) ≤
        2 ^ d * (120 * d ^ 2 * (d + 2) + 1) ^ (d - 1) * A' ^ (d - 1) := by
      have hψ0 : 0 ≤ 4 * (2 * ρ' + 4 * D * φ + d * s) / D := by positivity
      have hψ1 : 4 * (2 * ρ' + 4 * D * φ + d * s) / D ≤ 12 * (d + 2) * A' * φ := by
        rw [div_le_iff₀ hD]
        have hφD : 0 ≤ φ * D := mul_nonneg hφ.le hD.le
        have g1 : (d + 1) * A' * s ≤ (d + 1) * A' * (φ * D) :=
          mul_le_mul_of_nonneg_left hsD (mul_nonneg (by linarith) hA'0)
        have g2 : d * s ≤ d * (φ * D) := mul_le_mul_of_nonneg_left hsD hd0.le
        have g3 : (d + 4) * (φ * D) ≤ (d + 4) * (φ * D) * A' :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) hφD) hA'
        linarith
      have g1 := card_directions_le ((T.filter fun t ↦ cell t = cell t₀).image fun t ↦ t.1)
        (fun w hw ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
          exact hV t.1 (hTV t (hR t ht))) hφ
        (fun v hv w hw ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hw
          exact hsep t.1 (hTV t (hR t ht)) t'.1 (hTV t' (hR t' ht'))) a hτσ
        (fun w hw ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
          exact hpos t (hR t ht)) t₀.1 hψ0
        (fun w hw i ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
          have ht' := hR t ht
          refine (abs_coord_sub_le t.1 t₀.1 i).trans ?_
          rw [dist_eq_norm]
          exact norm_sub_le_of_foot hD hσ (hV t.1 (hTV t ht')) (hV t₀.1 (hTV t₀ ht₀)) (hl t ht') (hl t₀ ht₀)
            (he' t ht') (he' t₀ ht₀) (hD1 t ht') (hD1 t₀ ht₀) (hD2 t ht') (hD2 t₀ ht₀) (hdir t ht') (hdir t₀ ht₀)
            (hclose t ht t₀ (Finset.mem_filter.2 ⟨ht₀, rfl⟩)))
      have g0 : (2 : ℝ) ^ d * (120 * d ^ 2 * (d + 2) + 1) ^ (d - 1) * A' ^ (d - 1) =
          2 ^ d * ((120 * d ^ 2 * (d + 2) + 1) * A') ^ (d - 1) := by
        rw [mul_pow, mul_assoc]
      refine g1.trans ?_
      rw [g0]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      have g2 : 10 * (d : ℝ) ^ 2 * (4 * (2 * ρ' + 4 * D * φ + d * s) / D) / φ ≤ 120 * d ^ 2 * (d + 2) * A' := by
        rw [div_le_iff₀ hφ]
        have g3 := mul_le_mul_of_nonneg_left hψ1 (by positivity : (0 : ℝ) ≤ 10 * (d : ℝ) ^ 2)
        linarith
      linarith
    -- the boxes for one direction
    refine (card_le_card_image_mul (T.filter fun t ↦ cell t = cell t₀) (fun t ↦ t.1) (M := (8 * (d + 1) + 2) ^ d)
      fun w hw ↦ ?_).trans (mul_le_mul_of_nonneg_right hdirs (by positivity))
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.1 hw
    have hinj : Set.InjOn (fun t : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) ↦ t.2)
        ((T.filter fun t ↦ cell t = cell t₀).filter fun t ↦ t.1 = t₂.1 :
          Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))) := by
      intro t ht t' ht' h2
      have g1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      have g2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
      exact Prod.ext (g1.trans g2.symm) h2
    rw [← Finset.card_image_of_injOn hinj]
    have g1 := card_boxes_le (frame t₂.1) o hh hs0 (e t₂)
      (((T.filter fun t ↦ cell t = cell t₀).filter fun t ↦ t.1 = t₂.1).image fun t ↦ t.2)
      (A := 4 * (d + 1)) (B := d) (K := 8 * (d + 1) + 2) (x := 1) (by positivity) (by positivity) (by positivity)
      (by linarith) (by linarith) (fun z hz ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨ht3, ht4⟩ := Finset.mem_filter.1 ht
        have ht5 := hR t ht3
        have hVt := hTV t₂ (hR t₂ ht₂)
        refine ⟨e t, by rw [hbox t ht5, ht4], ?_, fun i hi ↦ ?_⟩
        · refine (abs_real_inner_le_norm _ _).trans ?_
          rw [OrthonormalBasis.norm_eq_one, one_mul, ← dist_eq_norm]
          have g2 := dist_triangle_right (e t) (e t₂) y₀
          have g3 := he t ht5
          have g4 := he t₂ (hR t₂ ht₂)
          linarith
        · -- across `w` the points differ as their feet do
          have g2 : e t - e t₂ = (foot a y₀ t.1 (e t) - foot a y₀ t₂.1 (e t₂)) +
              ((e t a - y₀ a) / t.1 a - (e t₂ a - y₀ a) / t₂.1 a) • t₂.1 := by
            unfold foot
            rw [ht4, sub_smul]
            abel
          have g3 : inner ℝ (frame t₂.1 i) t₂.1 = (0 : ℝ) := by
            have g4 : inner ℝ (frame t₂.1 i) (frame t₂.1 o) = (0 : ℝ) := (frame t₂.1).orthonormal.2 hi
            rwa [hframe t₂.1 hVt] at g4
          rw [g2, inner_add_right, inner_smul_right, g3, mul_zero, add_zero]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [OrthonormalBasis.norm_eq_one, one_mul, ← dist_eq_norm]
          exact hclose t ht3 t₂ ht₂)
    rwa [one_pow, mul_one] at g1
  -- together
  refine (card_le_card_image_mul T cell hfib).trans ((mul_le_mul_of_nonneg_right hcells (by positivity)).trans
    (le_of_eq ?_))
  unfold pairConst
  push_cast
  ring

end LightRoadNetworks
