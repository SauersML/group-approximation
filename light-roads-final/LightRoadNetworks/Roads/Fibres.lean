/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Boxes
public import LightRoadNetworks.Report
/-!
# How many boxes of the next stage belong to one box

A road ends in a box that belongs to its direction. In the next stage the direction is known more exactly and the box is twice
as long. If the box and the direction in one stage are given, then only boundedly many boxes and directions are possible in the
next stage (`card_stage_le`). If the box of the starting point `a` of a road is given, then only boundedly many boxes are
possible for its end point `b` (`card_middle_le`).
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

#report in /-- Pairs of a direction and a box: finitely many directions, and for each of them the box is near a given one. -/
theorem card_dirs_index_le (T : Finset (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))) (W : Finset (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ t ∈ T, t.1 ∈ W) (n₀ : EuclideanSpace ℝ (Fin d) → Fin d → ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ t ∈ T, ∀ i, |(t.2 i : ℝ) - n₀ t.1 i| ≤ K) : (T.card : ℝ) ≤ W.card * (2 * K + 2) ^ d := by
  classical
  have h1 := card_le_card_image_mul T Prod.fst (M := (2 * K + 2) ^ d) (by
    intro w _
    have h2 := card_index_le ((T.filter fun t ↦ t.1 = w).image Prod.snd) (n₀ w) hK (by
      intro n hn i
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ht
      rw [← h4]
      exact hT t h3 i)
    rwa [Finset.card_image_of_injOn] at h2
    intro t ht t' ht' e
    have h5 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
    have h6 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
    exact Prod.ext (h5.trans h6.symm) e)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) d))
  have h2 : (T.image Prod.fst).card ≤ W.card := by
    refine Finset.card_le_card fun w hw ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
    exact hW t ht
  exact_mod_cast h2

variable {α : Type*} [DecidableEq (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))]
  (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d)
  (hframe : ∀ w, ‖w‖ = 1 → frame w o = w)

include hframe

#report in /-- **From one stage to the next.** The points `y p` lie in one box of length `h / 2` that belongs to the direction `w' p`, and
`w' p` is the same for all `p`. The directions `w' p` and `w p` are both close to `u p`. -/
theorem card_stage_le {C₁ : ℕ} (hC₁ : ∀ r : ℝ, 0 < r → ∀ (x : EuclideanSpace ℝ (Fin d))
      (S : Finset (EuclideanSpace ℝ (Fin d))), (∀ y ∈ S, dist y x ≤ 3 * r) → Sep S r → S.card ≤ C₁)
    {h φ : ℝ} (hh : 0 < h) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (V : Finset (EuclideanSpace ℝ (Fin d)))
    (hV1 : ∀ w ∈ V, ‖w‖ = 1) (hV : Sep V φ) (T : Finset α) (y u w w' : α → EuclideanSpace ℝ (Fin d))
    (hw : ∀ p ∈ T, w p ∈ V) (hwu : ∀ p ∈ T, ‖w p - u p‖ ≤ φ) (hw1 : ∀ p ∈ T, ‖w' p‖ = 1)
    (hwu' : ∀ p ∈ T, ‖w' p - u p‖ ≤ φ * (5 / 4)) (t' : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))
    (hT : ∀ p ∈ T, (w' p, boxIndex (frame (w' p)) o (h / 2) (φ * (5 / 4) * (h / 2)) (y p)) = t') :
    ((T.image fun p ↦ (w p, boxIndex (frame (w p)) o h (φ * h) (y p))).card : ℝ) ≤ C₁ * (2 * (2 + 2 * d + 1) + 2) ^ d := by
  classical
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases T.eq_empty_or_nonempty with hTe | ⟨p₀, hp₀⟩
  · rw [hTe, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hs : 0 < φ * h := mul_pos hφ hh
  have hs' : 0 < φ * (5 / 4) * (h / 2) := by positivity
  have hsh : φ * h ≤ h := by
    have h1 := mul_le_mul_of_nonneg_right hφ1 hh.le
    rwa [one_mul] at h1
  -- the directions that are possible
  have h1 : ((V.filter fun v ↦ dist v (w' p₀) ≤ 3 * φ).card : ℝ) ≤ C₁ := by
    have h2 := hC₁ φ hφ (w' p₀) (V.filter fun v ↦ dist v (w' p₀) ≤ 3 * φ) (fun v hv ↦ (Finset.mem_filter.1 hv).2)
      (fun v hv v' hv' ↦ hV v (Finset.mem_filter.1 hv).1 v' (Finset.mem_filter.1 hv').1)
    exact_mod_cast h2
  have key : ∀ p ∈ T, w' p = w' p₀ ∧ dist (w' p₀) (w p) ≤ 9 / 4 * φ ∧
      ∃ (τ : ℝ) (g : EuclideanSpace ℝ (Fin d)), y p - y p₀ = τ • w' p₀ + g ∧ |τ| ≤ h / 2 ∧
        ‖g‖ ≤ 2 * (d * (φ * (5 / 4) * (h / 2))) := by
    intro p hp
    have e := (hT p hp).trans (hT p₀ hp₀).symm
    have e1 : w' p = w' p₀ := congrArg Prod.fst e
    have e2 : boxIndex (frame (w' p)) o (h / 2) (φ * (5 / 4) * (h / 2)) (y p) =
        boxIndex (frame (w' p₀)) o (h / 2) (φ * (5 / 4) * (h / 2)) (y p₀) := congrArg Prod.snd e
    rw [e1] at e2
    refine ⟨e1, ?_, ?_⟩
    · have h3 := hwu' p hp
      rw [e1] at h3
      rw [dist_eq_norm]
      have h4 : w' p₀ - w p = (w' p₀ - u p) - (w p - u p) := by abel
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      linarith [hwu p hp]
    · obtain ⟨τ, g, h5, h6, h7⟩ := sub_spec (frame (w' p₀)) o (half_pos hh) hs' e2
      rw [hframe _ (hw1 p₀ hp₀)] at h5
      exact ⟨τ, g, h5, h6, h7⟩
  have h2 := card_dirs_index_le (T.image fun p ↦ (w p, boxIndex (frame (w p)) o h (φ * h) (y p)))
    (V.filter fun v ↦ dist v (w' p₀) ≤ 3 * φ)
    (fun t ht ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, h3, -⟩ := key p hp
      refine Finset.mem_filter.2 ⟨hw p hp, ?_⟩
      change dist (w p) (w' p₀) ≤ 3 * φ
      rw [dist_comm]
      linarith)
    (fun v ↦ boxIndex (frame v) o h (φ * h) (y p₀)) (K := 2 + 2 * d + 1) (by linarith)
    (fun t ht i ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, h3, τ, g, h4, h5, h6⟩ := key p hp
      have hfw : frame (w p) o = w p := hframe _ (hV1 _ (hw p hp))
      have h7 : 2 * (d * (φ * (5 / 4) * (h / 2))) = 5 / 4 * (d * (φ * h)) := by ring
      have h8 : 0 ≤ d * (φ * h) := mul_nonneg hd hs.le
      have h9 : d * (φ * h) ≤ d * h := mul_le_mul_of_nonneg_left hsh hd
      rw [h7] at h6
      change |((boxIndex (frame (w p)) o h (φ * h) (y p) i : ℤ) : ℝ) - boxIndex (frame (w p)) o h (φ * h) (y p₀) i| ≤ _
      refine abs_index_sub_le (frame (w p)) o hh hs (y p) (y p₀) (K := 2 + 2 * d) ?_ ?_ i
      · refine (abs_inner_le_norm _ _ _).trans ?_
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hw1 p₀ hp₀, mul_one, Real.norm_eq_abs]
        have h10 : (2 + 2 * (d : ℝ)) * h = 2 * h + 2 * (d * h) := by ring
        rw [h10]
        have h11 : 0 ≤ d * h := mul_nonneg hd hh.le
        linarith
      · intro i' hi'
        rw [h4]
        refine (abs_inner_le (frame (w p)) o hi' (w' p₀) g τ).trans ?_
        rw [hfw]
        have h10 : |τ| * dist (w' p₀) (w p) ≤ h / 2 * (9 / 4 * φ) :=
          mul_le_mul h5 h3 dist_nonneg (by linarith)
        have h11 : h / 2 * (9 / 4 * φ) = 9 / 8 * (φ * h) := by ring
        have h12 : (2 + 2 * (d : ℝ)) * (φ * h) = 2 * (φ * h) + 2 * (d * (φ * h)) := by ring
        rw [h11] at h10
        rw [h12]
        linarith)
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

#report in /-- **From one end of a road to the other.** The points `a p` lie in one box that belongs to the direction `w p`, which is the
same for all `p` and is close to the direction from `a p` to `b p`. The length of the box is `c * D`, and `dist (a p) (b p)` is
between `D` and `2 * D`. -/
theorem card_middle_le {c D φ : ℝ} (hc : 0 < c) (hD : 0 < D) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (T : Finset α)
    (a b w : α → EuclideanSpace ℝ (Fin d)) (hw1 : ∀ p ∈ T, ‖w p‖ = 1) (h1 : ∀ p ∈ T, D ≤ dist (a p) (b p))
    (h2 : ∀ p ∈ T, dist (a p) (b p) < 2 * D)
    (hwu : ∀ p ∈ T, ‖w p - (dist (a p) (b p))⁻¹ • (b p - a p)‖ ≤ φ) (t' : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))
    (hT : ∀ p ∈ T, (w p, boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (a p)) = t') :
    ((T.image fun p ↦ (w p, boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (b p))).card : ℝ) ≤
      (2 * (1 + 2 * d + 5 / c + 1) + 2) ^ d := by
  classical
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc5 : 0 < 5 / c := by positivity
  rcases T.eq_empty_or_nonempty with hTe | ⟨p₀, hp₀⟩
  · rw [hTe, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hh : 0 < c * D := mul_pos hc hD
  have hs : 0 < φ * (c * D) := mul_pos hφ hh
  have hsh : φ * (c * D) ≤ c * D := by
    have h3 := mul_le_mul_of_nonneg_right hφ1 hh.le
    rwa [one_mul] at h3
  have hDc : D = 1 / c * (c * D) := by
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hc.ne', one_mul]
  -- the difference of two end points is almost a multiple of the direction
  have key : ∀ p ∈ T, w p = w p₀ ∧ ∃ (τ : ℝ) (g : EuclideanSpace ℝ (Fin d)), b p - b p₀ = τ • w p₀ + g ∧
      |τ| ≤ c * D + D ∧ ‖g‖ ≤ 2 * (d * (φ * (c * D))) + 4 * (D * φ) := by
    intro p hp
    have e := (hT p hp).trans (hT p₀ hp₀).symm
    have e1 : w p = w p₀ := congrArg Prod.fst e
    have e2 : boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (a p) =
        boxIndex (frame (w p₀)) o (c * D) (φ * (c * D)) (a p₀) := congrArg Prod.snd e
    rw [e1] at e2
    obtain ⟨τ, g, h5, h6, h7⟩ := sub_spec (frame (w p₀)) o hh hs e2
    rw [hframe _ (hw1 p₀ hp₀)] at h5
    have hu := hwu p hp
    rw [e1] at hu
    have hu₀ := hwu p₀ hp₀
    have hl := h1 p hp
    have hl' := h2 p hp
    have hl₀ := h1 p₀ hp₀
    have hl₀' := h2 p₀ hp₀
    -- `r • (w - u)` is small, for the two distances `r`
    have hr : ∀ p, D ≤ dist (a p) (b p) → dist (a p) (b p) < 2 * D →
        ‖w p₀ - (dist (a p) (b p))⁻¹ • (b p - a p)‖ ≤ φ →
        ‖dist (a p) (b p) • w p₀ - (b p - a p)‖ ≤ 2 * (D * φ) := by
      intro p h8 h9 h10
      have h11 : 0 < dist (a p) (b p) := hD.trans_le h8
      have h12 : dist (a p) (b p) • w p₀ - (b p - a p) =
          dist (a p) (b p) • (w p₀ - (dist (a p) (b p))⁻¹ • (b p - a p)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ h11.ne', one_smul]
      rw [h12, norm_smul, Real.norm_of_nonneg h11.le]
      calc dist (a p) (b p) * ‖w p₀ - (dist (a p) (b p))⁻¹ • (b p - a p)‖ ≤ 2 * D * φ :=
            mul_le_mul h9.le h10 (norm_nonneg _) (by linarith)
        _ = 2 * (D * φ) := by ring
    have h13 := hr p hl hl' hu
    have h14 := hr p₀ hl₀ hl₀' hu₀
    refine ⟨e1, τ + (dist (a p) (b p) - dist (a p₀) (b p₀)),
      g - (dist (a p) (b p) • w p₀ - (b p - a p)) + (dist (a p₀) (b p₀) • w p₀ - (b p₀ - a p₀)), ?_, ?_, ?_⟩
    · have h15 : b p - b p₀ = (a p - a p₀) + (b p - a p) - (b p₀ - a p₀) := by abel
      rw [h15, h5, add_smul, sub_smul]
      abel
    · have h16 : |dist (a p) (b p) - dist (a p₀) (b p₀)| ≤ D := by
        rw [abs_le]
        constructor <;> linarith
      exact (abs_add_le _ _).trans (by linarith)
    · refine (norm_add_le _ _).trans ?_
      have h17 := norm_sub_le g (dist (a p) (b p) • w p₀ - (b p - a p))
      linarith
  have h3 := card_dirs_index_le (T.image fun p ↦ (w p, boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (b p))) {w p₀}
    (fun t ht ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_singleton.2 (key p hp).1)
    (fun v ↦ boxIndex (frame v) o (c * D) (φ * (c * D)) (b p₀)) (K := 1 + 2 * d + 5 / c + 1) (by linarith)
    (fun t ht i ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨e1, τ, g, h4, h5, h6⟩ := key p hp
      have hfw : frame (w p) o = w p₀ := by rw [hframe _ (hw1 p hp), e1]
      have h7 : 4 * (D * φ) = 4 / c * (φ * (c * D)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hc.ne']
        ring
      have h8 : 0 ≤ d * (φ * (c * D)) := mul_nonneg hd hs.le
      have h9 : 0 < 1 / c * (φ * (c * D)) := by positivity
      have h10 : (1 + 2 * (d : ℝ) + 5 / c) * (φ * (c * D)) = φ * (c * D) + 2 * (d * (φ * (c * D))) +
          4 / c * (φ * (c * D)) + 1 / c * (φ * (c * D)) := by ring
      rw [h7] at h6
      change |((boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (b p) i : ℤ) : ℝ) -
        boxIndex (frame (w p)) o (c * D) (φ * (c * D)) (b p₀) i| ≤ _
      refine abs_index_sub_le (frame (w p)) o hh hs (b p) (b p₀) (K := 1 + 2 * d + 5 / c) ?_ ?_ i
      · refine (abs_inner_le_norm _ _ _).trans ?_
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hw1 p₀ hp₀, mul_one, Real.norm_eq_abs]
        have h11 : (1 + 2 * (d : ℝ) + 5 / c) * (c * D) = c * D + 2 * (d * (c * D)) + 4 / c * (c * D) + 1 / c * (c * D) := by
          ring
        have h12 : d * (φ * (c * D)) ≤ d * (c * D) := mul_le_mul_of_nonneg_left hsh hd
        have h13 : 4 / c * (φ * (c * D)) ≤ 4 / c * (c * D) := mul_le_mul_of_nonneg_left hsh (by positivity)
        rw [h11, ← hDc]
        linarith
      · intro i' hi'
        rw [h4]
        refine (abs_inner_le (frame (w p)) o hi' (w p₀) g τ).trans ?_
        rw [hfw, dist_self, mul_zero, zero_add, h10]
        linarith)
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at h3
  exact h3

end LightRoadNetworks
