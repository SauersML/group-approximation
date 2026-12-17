/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Weights on a finite set with a tower of partitions

A finite set `Y` is divided into cells, and at each further level the cells become larger. Each cell of level `α` may carry
at most the weight `cap α`. Then there are weights on `Y` that respect all these bounds, and disjoint cells, of different
levels, that cover `Y` and carry exactly as much as they may. This is an argument of O. Frostman, for a finite set.

The cells that cover `Y` are given by a function `κ`: the point `y` belongs to its cell of level `κ y`.
-/

@[expose] public section

namespace LightRoadNetworks

#report in open Classical in
/-- **Weights and full cells.** -/
theorem exists_weights {β γ : Type*} (Y : Finset β) (c : ℕ → β → γ)
    (hc : ∀ a b : ℕ, a ≤ b → ∀ y z, c a y = c a z → c b y = c b z) (cap : ℕ → ℝ) (hcap0 : cap 0 = 1)
    (hcap : ∀ a, 0 < cap a) (A : ℕ) :
    ∃ (p : β → ℝ) (κ : β → ℕ), (∀ y, 0 ≤ p y) ∧ (∀ y, p y ≤ 1) ∧
      (∀ a ≤ A, ∀ y ∈ Y, ∑ z ∈ Y with c a z = c a y, p z ≤ cap a) ∧ (∀ y ∈ Y, κ y ≤ A) ∧
      (∀ y ∈ Y, ∀ z ∈ Y, c (κ y) z = c (κ y) y → κ z = κ y) ∧
      ∀ y ∈ Y, cap (κ y) ≤ ∑ z ∈ Y with c (κ y) z = c (κ y) y, p z := by
  induction A with
  | zero =>
    -- equal weights in each cell of level `0`
    have hsum : ∀ y ∈ Y, ∑ z ∈ Y with c 0 z = c 0 y, ((Y.filter fun w ↦ c 0 w = c 0 z).card : ℝ)⁻¹ = 1 := by
      intro y hy
      have h1 : ∀ z ∈ Y.filter fun z ↦ c 0 z = c 0 y, ((Y.filter fun w ↦ c 0 w = c 0 z).card : ℝ)⁻¹ =
          ((Y.filter fun w ↦ c 0 w = c 0 y).card : ℝ)⁻¹ := by
        intro z hz
        rw [(Finset.mem_filter.1 hz).2]
      have h2 : (0 : ℝ) < (Y.filter fun w ↦ c 0 w = c 0 y).card := by
        have h3 : 0 < (Y.filter fun w ↦ c 0 w = c 0 y).card :=
          Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, rfl⟩⟩
        exact_mod_cast h3
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h2.ne']
    refine ⟨fun y ↦ ((Y.filter fun w ↦ c 0 w = c 0 y).card : ℝ)⁻¹, fun _ ↦ 0,
      fun y ↦ inv_nonneg.2 (Nat.cast_nonneg _), fun y ↦ ?_, ?_,
      fun y _ ↦ le_refl 0, fun y _ z _ _ ↦ rfl, fun y hy ↦ ?_⟩
    · exact Nat.cast_inv_le_one _
    · intro a ha y hy
      rw [Nat.le_zero.1 ha, hcap0]
      exact (hsum y hy).le
    · exact hcap0.le.trans (hsum y hy).ge
  | succ A ih =>
    obtain ⟨p, κ, h1, h2, h3, h4, h5, h6⟩ := ih
    -- the weight in the cell of level `A + 1`
    let t : β → ℝ := fun y ↦ ∑ z ∈ Y with c (A + 1) z = c (A + 1) y, p z
    have ht : ∀ y z, c (A + 1) y = c (A + 1) z → t y = t z := by
      intro y z hyz
      change (∑ w ∈ Y with c (A + 1) w = c (A + 1) y, p w) = ∑ w ∈ Y with c (A + 1) w = c (A + 1) z, p w
      rw [hyz]
    let p' : β → ℝ := fun y ↦ if t y ≤ cap (A + 1) then p y else p y * (cap (A + 1) / t y)
    let κ' : β → ℕ := fun y ↦ if t y ≤ cap (A + 1) then κ y else A + 1
    have hlt : ∀ y, ¬ t y ≤ cap (A + 1) → 0 < t y := fun y hy ↦ (hcap (A + 1)).trans (not_le.1 hy)
    have hpp : ∀ y, p' y ≤ p y := by
      intro y
      by_cases hy : t y ≤ cap (A + 1)
      · exact le_of_eq (ite_eq_left hy)
      · have h7 : p' y = p y * (cap (A + 1) / t y) := ite_eq_right hy
        rw [h7]
        exact mul_le_of_le_one_right (h1 y) ((div_le_one (hlt y hy)).2 (not_le.1 hy).le)
    have hp0 : ∀ y, 0 ≤ p' y := by
      intro y
      by_cases hy : t y ≤ cap (A + 1)
      · have h7 : p' y = p y := ite_eq_left hy
        rw [h7]
        exact h1 y
      · have h7 : p' y = p y * (cap (A + 1) / t y) := ite_eq_right hy
        rw [h7]
        exact mul_nonneg (h1 y) (div_nonneg (hcap _).le (hlt y hy).le)
    -- in a cell of level `A + 1` with too much weight the new weight is exact
    have hfull : ∀ y, ¬ t y ≤ cap (A + 1) → ∑ z ∈ Y with c (A + 1) z = c (A + 1) y, p' z = cap (A + 1) := by
      intro y hy
      have h7 : ∀ z ∈ Y.filter fun z ↦ c (A + 1) z = c (A + 1) y, p' z = p z * (cap (A + 1) / t y) := by
        intro z hz
        have h8 := ht z y (Finset.mem_filter.1 hz).2
        have h9 : p' z = p z * (cap (A + 1) / t z) := ite_eq_right (by rw [h8]; exact hy)
        rw [h9, h8]
      rw [Finset.sum_congr rfl h7, ← Finset.sum_mul]
      change t y * (cap (A + 1) / t y) = cap (A + 1)
      exact mul_div_cancel₀ _ (hlt y hy).ne'
    -- in the other cells of level `A + 1` nothing has changed
    have hkeep : ∀ y, t y ≤ cap (A + 1) → ∀ a ≤ A + 1, ∑ z ∈ Y with c a z = c a y, p' z = ∑ z ∈ Y with c a z = c a y, p z := by
      intro y hy a ha
      refine Finset.sum_congr rfl fun z hz ↦ ite_eq_left ?_
      rw [ht z y (hc a (A + 1) ha z y (Finset.mem_filter.1 hz).2)]
      exact hy
    refine ⟨p', κ', hp0, fun y ↦ (hpp y).trans (h2 y), ?_, ?_, ?_, ?_⟩
    · intro a ha y hy
      rcases Nat.le_succ_iff.1 ha with h | h
      · exact (Finset.sum_le_sum fun z _ ↦ hpp z).trans (h3 a h y hy)
      · rw [h]
        by_cases hy' : t y ≤ cap (A + 1)
        · rw [hkeep y hy' (A + 1) le_rfl]
          exact hy'
        · exact (hfull y hy').le
    · intro y hy
      by_cases hy' : t y ≤ cap (A + 1)
      · have h7 : κ' y = κ y := ite_eq_left hy'
        rw [h7]
        exact (h4 y hy).trans (Nat.le_succ A)
      · exact le_of_eq (ite_eq_right hy')
    · intro y hy z hz hyz
      by_cases hy' : t y ≤ cap (A + 1)
      · have h7 : κ' y = κ y := ite_eq_left hy'
        rw [h7] at hyz ⊢
        have h8 : t z ≤ cap (A + 1) := by
          rw [ht z y (hc (κ y) (A + 1) ((h4 y hy).trans (Nat.le_succ A)) z y hyz)]
          exact hy'
        have h9 : κ' z = κ z := ite_eq_left h8
        rw [h9]
        exact h5 y hy z hz hyz
      · have h7 : κ' y = A + 1 := ite_eq_right hy'
        rw [h7] at hyz ⊢
        exact ite_eq_right (by rw [ht z y hyz]; exact hy')
    · intro y hy
      by_cases hy' : t y ≤ cap (A + 1)
      · have h7 : κ' y = κ y := ite_eq_left hy'
        rw [h7, hkeep y hy' (κ y) ((h4 y hy).trans (Nat.le_succ A))]
        exact h6 y hy
      · have h7 : κ' y = A + 1 := ite_eq_right hy'
        rw [h7]
        exact (hfull y hy').ge

#report in open Classical in
/-- The bounds of the full cells add up to at most the sum of the weights. -/
theorem sum_cap_le {β γ : Type*} (Y : Finset β) (c : ℕ → β → γ) (cap : ℕ → ℝ) (p : β → ℝ) (κ : β → ℕ)
    (h5 : ∀ y ∈ Y, ∀ z ∈ Y, c (κ y) z = c (κ y) y → κ z = κ y)
    (h6 : ∀ y ∈ Y, cap (κ y) ≤ ∑ z ∈ Y with c (κ y) z = c (κ y) y, p z) :
    ∑ r ∈ Y.image fun y ↦ (κ y, c (κ y) y), cap r.1 ≤ ∑ y ∈ Y, p y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y ↦ (κ y, c (κ y) y))
    (fun y hy ↦ Finset.mem_image_of_mem _ hy) p]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
  refine (h6 y hy).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
  ext z
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hz, h7⟩
    have h8 := h5 y hy z hz h7
    exact ⟨hz, Prod.ext h8 (by change c (κ z) z = c (κ y) y; rw [h8, h7])⟩
  · rintro ⟨hz, h7⟩
    have h8 : κ z = κ y := congrArg Prod.fst h7
    have h9 : c (κ z) z = c (κ y) y := congrArg Prod.snd h7
    rw [h8] at h9
    exact ⟨hz, h9⟩

open Classical in
/-- The weights `p` on `Y` and the levels `κ` belong to each other as in `exists_weights`: every cell of a level `a ≤ A`
carries at most `cap a`, and the cell of level `κ y` around `y` carries exactly that. -/
structure FullCells {β γ : Type*} (Y : Finset β) (c : ℕ → β → γ) (cap : ℕ → ℝ) (A : ℕ) (p : β → ℝ) (κ : β → ℕ) :
    Prop where
  nonneg : ∀ y, 0 ≤ p y
  le_one : ∀ y, p y ≤ 1
  sum_le : ∀ a ≤ A, ∀ y ∈ Y, ∑ z ∈ Y with c a z = c a y, p z ≤ cap a
  level : ∀ y ∈ Y, κ y ≤ A
  same : ∀ y ∈ Y, ∀ z ∈ Y, c (κ y) z = c (κ y) y → κ z = κ y
  full : ∀ y ∈ Y, cap (κ y) ≤ ∑ z ∈ Y with c (κ y) z = c (κ y) y, p z

#report in theorem exists_fullCells {β γ : Type*} (Y : Finset β) (c : ℕ → β → γ)
    (hc : ∀ a b : ℕ, a ≤ b → ∀ y z, c a y = c a z → c b y = c b z) (cap : ℕ → ℝ) (hcap0 : cap 0 = 1)
    (hcap : ∀ a, 0 < cap a) (A : ℕ) : ∃ (p : β → ℝ) (κ : β → ℕ), FullCells Y c cap A p κ := by
  obtain ⟨p, κ, h1, h2, h3, h4, h5, h6⟩ := exists_weights Y c hc cap hcap0 hcap A
  exact ⟨p, κ, ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace FullCells

variable {β γ : Type*} {Y : Finset β} {c : ℕ → β → γ} {cap : ℕ → ℝ} {A : ℕ} {p : β → ℝ} {κ : β → ℕ}

#report in open Classical in
theorem cap_le_sum (H : FullCells Y c cap A p κ) {y : β} (hy : y ∈ Y) : cap (κ y) ≤ ∑ z ∈ Y, p z :=
  (H.full y hy).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦ H.nonneg z)

#report in /-- A part of `Y` that meets few cells of one level has little weight. -/
theorem sum_le_card [DecidableEq γ] (H : FullCells Y c cap A p κ) {a : ℕ} (ha : a ≤ A) {Z : Finset β} (hZ : Z ⊆ Y) :
    ∑ z ∈ Z, p z ≤ (Z.image (c a)).card * cap a := by
  have hsum : ∀ y ∈ Y, ∑ z ∈ Y with c a z = c a y, p z ≤ cap a := by
    intro y hy
    convert H.sum_le a ha y hy
  rw [← Finset.sum_fiberwise_of_maps_to (g := c a) (fun z hz ↦ Finset.mem_image_of_mem _ hz) p]
  refine (Finset.sum_le_card_nsmul _ _ (cap a) fun r hr ↦ ?_).trans (le_of_eq (nsmul_eq_mul _ _))
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦ H.nonneg z) (hsum y (hZ hy))
  intro z hz
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  exact Finset.mem_filter.2 ⟨hZ h1, h2⟩

#report in open Classical in
/-- One point from each full cell: their bounds add up to at most the sum of the weights. -/
theorem exists_representatives (H : FullCells Y c cap A p κ) :
    ∃ R ⊆ Y, (∀ y ∈ Y, ∃ r ∈ R, κ y = κ r ∧ c (κ r) y = c (κ r) r) ∧ ∑ r ∈ R, cap (κ r) ≤ ∑ y ∈ Y, p y := by
  rcases Y.eq_empty_or_nonempty with hY | ⟨y0, _⟩
  · refine ⟨∅, Finset.empty_subset Y, fun y hy ↦ ?_, ?_⟩
    · rw [hY] at hy
      exact absurd hy (Finset.notMem_empty y)
    · rw [Finset.sum_empty]
      exact Finset.sum_nonneg fun y _ ↦ H.nonneg y
  have : Nonempty β := ⟨y0⟩
  have h1 := sum_cap_le Y c cap p κ H.same H.full
  have h2 : ∀ r ∈ Y.image fun y ↦ (κ y, c (κ y) y), ∃ y, y ∈ Y ∧ (κ y, c (κ y) y) = r := fun r hr ↦
    Finset.mem_image.1 hr
  choose! rep h3 h4 using h2
  refine ⟨(Y.image fun y ↦ (κ y, c (κ y) y)).image rep, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact h3 r hr
  · intro y hy
    have h5 : (κ y, c (κ y) y) ∈ Y.image fun y ↦ (κ y, c (κ y) y) := Finset.mem_image_of_mem _ hy
    have h6 := h4 _ h5
    have h7 : κ (rep (κ y, c (κ y) y)) = κ y := congrArg Prod.fst h6
    have h8 : c (κ (rep (κ y, c (κ y) y))) (rep (κ y, c (κ y) y)) = c (κ y) y := congrArg Prod.snd h6
    refine ⟨rep (κ y, c (κ y) y), Finset.mem_image_of_mem rep h5, h7.symm, ?_⟩
    rw [h8, h7]
  · have hinj : Set.InjOn rep (↑(Y.image fun y ↦ (κ y, c (κ y) y)) : Set (ℕ × γ)) := by
      intro r hr r' hr' h
      have h5 := h4 r (Finset.mem_coe.1 hr)
      rw [h, h4 r' (Finset.mem_coe.1 hr')] at h5
      exact h5.symm
    rw [Finset.sum_image hinj]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r hr ↦ ?_)) h1
    have h5 : κ (rep r) = r.1 := congrArg Prod.fst (h4 r hr)
    rw [h5]

end FullCells

end LightRoadNetworks
