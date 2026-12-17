/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Places.Statement
public import LightRoadNetworks.Roads.Stages
public import LightRoadNetworks.Report
/-!
# From pairs of net points to all pairs

* `exists_place`: a choice of a place for each pair of net points.
* `HopRoute.hasWay`: a chain of hops is a way in the network, if each hop is.
* `hasWay_of_pairs`: if all pairs of net points are joined by short ways, then all pairs of points of `P` are. Take a pair
  of least distance for which this fails, and net points near its two points. The two pairs of a point and its net point are
  closer to each other, so they have short ways.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))}

#report in /-- The class of a pair is determined by its distance. -/
theorem IsPair.class_eq {m j j' : ℤ} {a b : EuclideanSpace ℝ (Fin d)} (h : IsPair N m j a b) (h' : IsPair N m j' a b) :
    j = j' := by
  have h1 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (h.le_dist.trans_lt h'.dist_lt)
  have h2 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (h'.le_dist.trans_lt h.dist_lt)
  exact le_antisymm (Int.lt_add_one_iff.1 h1) (Int.lt_add_one_iff.1 h2)

#report in /-- **A place for each pair.** -/
theorem exists_place (hN : IsNet P N) (m : ℤ) :
    ∃ q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ j x y, IsPair N m j x y → q x y ∈ N j ∧ dist x (q x y) ≤ 2 * 2 ^ j := by
  have key : ∀ x y : EuclideanSpace ℝ (Fin d), ∃ q : EuclideanSpace ℝ (Fin d),
      ∀ j, IsPair N m j x y → q ∈ N j ∧ dist x q ≤ 2 * 2 ^ j := by
    intro x y
    by_cases h : ∃ j, IsPair N m j x y
    · obtain ⟨j, hj⟩ := h
      obtain ⟨q, hq, hxq⟩ := hN.dense j x (hN.subset _ hj.left_mem)
      refine ⟨q, fun j' hj' ↦ ?_⟩
      rw [← hj.class_eq hj']
      refine ⟨hq, hxq.trans (le_of_eq ?_)⟩
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    · exact ⟨0, fun j hj ↦ absurd ⟨j, hj⟩ h⟩
  choose q hq using key
  exact ⟨q, fun j x y h ↦ hq x y j h⟩

#report in /-- **A chain of hops is a way.** -/
theorem HopRoute.hasWay {m : ℤ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Finset (ℤ × EuclideanSpace ℝ (Fin d))} {S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))} {c : ℝ}
    (hS : ∀ j a b, IsPair N m j a b → (j, q a b) ∈ I → HasWay S a b (c * dist a b)) {a b : EuclideanSpace ℝ (Fin d)}
    {l : ℝ} (h : HopRoute N m q I a b l) : HasWay S a b (c * l) := by
  induction h with
  | hop h hI => exact hS _ _ _ h hI
  | trans _ _ ih ih' =>
    rw [mul_add]
    exact ih.trans ih'

#report in /-- **From pairs of net points to all pairs.** -/
theorem hasWay_of_pairs (hN : IsNet P N) {S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))} {ε C : ℝ} {m : ℤ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hC : 0 ≤ C) (hm : (2 : ℝ) ^ (-m) ≤ ε / 8)
    (hS : ∀ j a b, IsPair N m j a b → HasWay S a b ((1 + C * ε) * dist a b)) {a b : EuclideanSpace ℝ (Fin d)} (ha : a ∈ P)
    (hb : b ∈ P) : HasWay S a b ((1 + (4 + 4 * C) * ε) * dist a b) := by
  classical
  by_contra hcon
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
    ((P ×ˢ P).filter fun p ↦ ¬ HasWay S p.1 p.2 ((1 + (4 + 4 * C) * ε) * dist p.1 p.2)) (fun p ↦ dist p.1 p.2)
    ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hcon⟩⟩
  obtain ⟨h1, hbad⟩ := Finset.mem_filter.1 hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
  obtain ⟨x, y⟩ := p
  simp only at hx hy hbad hmin
  have hgood : ∀ a ∈ P, ∀ b ∈ P, dist a b < dist x y → HasWay S a b ((1 + (4 + 4 * C) * ε) * dist a b) := by
    intro a ha b hb hab
    by_contra h2
    exact absurd (hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, h2⟩)) (not_le.2 hab)
  have hxy : x ≠ y := by
    rintro rfl
    refine hbad ?_
    rw [dist_self, mul_zero]
    exact HasWay.refl S _
  have hδ : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow hδ one_lt_two
  -- net points near `x` and `y`
  obtain ⟨x', hx', hxx⟩ := hN.dense (j + 1 - m) x hx
  obtain ⟨y', hy', hyy⟩ := hN.dense (j + 1 - m) y hy
  have hsmall : (2 : ℝ) ^ (j + 1 - m + 1) ≤ ε / 2 * dist x y := by
    have h2 : (2 : ℝ) ^ (j + 1 - m + 1) = 4 * 2 ^ (-m) * 2 ^ j := by
      have h3 : j + 1 - m + 1 = 2 + (-m) + j := by ring
      rw [h3, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
      norm_num
    rw [h2]
    have h3 : 4 * (2 : ℝ) ^ (-m) ≤ ε / 2 := by linarith
    exact mul_le_mul h3 hj (by positivity) (by positivity)
  have hxx' := hxx.trans hsmall
  have hyy' := hyy.trans hsmall
  have hεδ : ε * dist x y ≤ 1 / 2 * dist x y := mul_le_mul_of_nonneg_right hε1 hδ.le
  have hx'P := hN.subset _ hx'
  have hy'P := hN.subset _ hy'
  have h2 := dist_triangle4 x x' y' y
  have h3 := dist_triangle4 x' x y y'
  rw [dist_comm y' y] at h2
  rw [dist_comm x' x] at h3
  have hlow : 1 / 2 * dist x y ≤ dist x' y' := by linarith
  have hupp : dist x' y' ≤ (1 + ε) * dist x y := by linarith
  -- the pair of net points has a class
  obtain ⟨i, hi, hi'⟩ := exists_mem_Ico_zpow (show 0 < dist x' y' by linarith) one_lt_two
  have hij : i ≤ j + 1 := by
    have h4 : (2 : ℝ) ^ i < 2 ^ (j + 2) := by
      have h5 : (2 : ℝ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by
        have h6 : j + 2 = 1 + (j + 1) := by ring
        rw [h6, zpow_add₀ two_ne_zero, zpow_one]
      rw [h5]
      linarith
    have h5 := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h4
    linarith [Int.lt_add_one_iff.1 (show i < j + 1 + 1 by linarith)]
  have hpair : IsPair N m i x' y' := ⟨hN.anti _ _ (by linarith) hx', hN.anti _ _ (by linarith) hy', hi, hi'⟩
  have hw1 := hgood x hx x' hx'P (by linarith)
  have hw2 := hgood y hy y' hy'P (by linarith)
  have hw := (hw1.trans (hS i x' y' hpair)).trans hw2.symm
  refine hbad (hw.le ?_)
  -- the lengths
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = dist x y := ⟨_, rfl⟩
  rw [← hδ'] at hxx' hyy' hupp hδ ⊢
  have hA : 0 ≤ 1 + (4 + 4 * C) * ε := by positivity
  have hB : 0 ≤ 1 + C * ε := by positivity
  have h4 := mul_le_mul_of_nonneg_left hxx' hA
  have h5 := mul_le_mul_of_nonneg_left hyy' hA
  have h6 := mul_le_mul_of_nonneg_left hupp hB
  have h7 : (1 + (4 + 4 * C) * ε) * (ε / 2 * δ) + (1 + C * ε) * ((1 + ε) * δ) + (1 + (4 + 4 * C) * ε) * (ε / 2 * δ) =
      δ + (2 + C) * (ε * δ) + (4 + 5 * C) * (ε * (ε * δ)) := by ring
  have h8 : ε * (ε * δ) ≤ 1 / 2 * (ε * δ) := mul_le_mul_of_nonneg_right hε1 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 + 5 * C by positivity)
  have h10 : 0 ≤ C * (ε * δ) := by positivity
  have h11 : (1 + (4 + 4 * C) * ε) * δ = δ + (4 + 4 * C) * (ε * δ) := by ring
  rw [h11]
  linarith

end LightRoadNetworks
