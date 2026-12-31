/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaConfig
public import ColdIsingBox.ClusterExpansion.LinkedSets

/-!
# The clusters with one foot are small

* `gap_le_card`: two cells of a linked foot `F` are at distance at most `#F`.
* `abs_fval_le`: the sum of the clusters with the foot `F` is at most the number of plaquettes
  over the cells next to `F` times `exp (-β * #F / 4)`.
* `load_le_of_two`: if a foot comes near two objects that are far from each other, then over the
  cells next to it lie only polynomially many plaquettes.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond bd spins contours mem_contours near)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder)
open Compare (visible)

variable {k : ℕ}

/-- The cells of the foot are connected through steps of length at most one. -/
def FootLinked (F : Finset (Site k)) : Prop :=
  LinkedSets.Linked (fun u ↦ Groups.cube u 1) F

theorem exists_coord_eq {F : Finset (Site k)} (hF : FootLinked F) {x y : Site k} (hx : x ∈ F)
    (hy : y ∈ F) (j : Fin k) {c : ℤ} (h₁ : x j ≤ c) (h₂ : c ≤ y j) : ∃ z ∈ F, z j = c := by
  by_contra hcon
  obtain ⟨a, ha, b, hb, hab⟩ := hF (F.filter fun z ↦ z j ≤ c) (filter_subset _ _)
    ⟨x, mem_filter.2 ⟨hx, h₁⟩⟩ ⟨y, mem_sdiff.2 ⟨hy, fun h ↦ by
      have h' := (mem_filter.1 h).2
      exact hcon ⟨y, hy, le_antisymm h' h₂⟩⟩⟩
  obtain ⟨ha, ha'⟩ := mem_sdiff.1 ha
  obtain ⟨hb, hbc⟩ := mem_filter.1 hb
  have h₃ := Groups.natAbs_le_gap a b j
  have h₄ := Groups.mem_cube.1 hab
  have h₅ : ¬ a j ≤ c := fun h ↦ ha' (mem_filter.2 ⟨ha, h⟩)
  refine hcon ⟨b, hb, ?_⟩
  omega

theorem coord_sub_le_card {F : Finset (Site k)} (hF : FootLinked F) {x y : Site k} (hx : x ∈ F)
    (hy : y ∈ F) (j : Fin k) : y j - x j < F.card := by
  rcases le_total (x j) (y j) with h | h
  · have h₁ : Finset.Icc (x j) (y j) ⊆ F.image fun z ↦ z j := by
      intro c hc
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_Icc.1 hc
      obtain ⟨z, hz, e⟩ := exists_coord_eq hF hx hy j hc₁ hc₂
      exact mem_image.2 ⟨z, hz, e⟩
    have h₂ := (card_le_card h₁).trans card_image_le
    rw [Int.card_Icc] at h₂
    omega
  · have h₁ : 0 < F.card := card_pos.2 ⟨x, hx⟩
    omega

theorem gap_le_card {F : Finset (Site k)} (hF : FootLinked F) {x y : Site k} (hx : x ∈ F)
    (hy : y ∈ F) : Groups.gap x y ≤ F.card := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have h₁ := coord_sub_le_card hF hx hy j
  have h₂ := coord_sub_le_card hF hy hx j
  omega

/-- The cells next to the foot. -/
noncomputable def grow (F : Finset (Site k)) : Finset (Site k) :=
  F.biUnion fun u ↦ Groups.cube u 1

theorem card_grow_le (F : Finset (Site k)) : (grow F).card ≤ F.card * 3 ^ k := by
  refine card_biUnion_le_card_mul _ _ _ fun u _ ↦ ?_
  have h := Groups.card_cube u 1
  norm_num at h
  exact h.le

theorem near_tail {a b : Bond (k + 1)} (h : b ∈ near a) :
    Groups.gap (Fin.tail a.1 : Site k) (Fin.tail b.1) ≤ 1 := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have h₁ := ColdIsing.TrueLaw.height_near j.succ h
  have h₂ := ColdIsing.TrueLaw.height_near j.succ (Contours.near_symm a b h)
  change (a.1 j.succ - b.1 j.succ).natAbs ≤ 1
  omega

theorem gap_triangle (x y z : Site k) : Groups.gap x z ≤ Groups.gap x y + Groups.gap y z := by
  refine Groups.gap_le_iff.2 fun j ↦ ?_
  have h₁ := Groups.natAbs_le_gap x y j
  have h₂ := Groups.natAbs_le_gap y z j
  omega

/-- **The clusters with one foot.** -/
theorem abs_fval_le (hk : 2 ≤ k) {g : Cell k → ℤ} {b₀ : Cell k → Col}
    {W : Finset (Cell k → Col)} (hF : IsFamily g b₀ W) {β : ℝ} (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    (Λ : Finset (Site (k + 1))) (n : ℕ) (F : Finset (Site k)) {M : ℕ}
    (hM : ∀ v ∈ grow F, Groups.load Groups.plaqs (insert b₀ W) v ≤ M) :
    |fval β Λ n (spinsOf (compose b₀ W)) F| ≤
      16 * ((k + 1 : ℕ) : ℝ) * ((F.card * 3 ^ k : ℕ) * (1 + M : ℝ)) *
        Real.exp (-β / 4 * F.card) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Site (k + 1) → ZMod 2, τ = spinsOf (compose b₀ W) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Bond (k + 1) → ℝ, ∀ b, E b =
      if (Fin.tail b.1 : Site k) ∈ grow F then Real.exp (-β / 4 * F.card) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hE₀ : ∀ b, 0 ≤ E b := fun b ↦ by
    rw [hE]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hβ₀ : 0 ≤ β := le_trans (by positivity) hβ
  have h₁ : cutAbs β (contours Λ) n τ (fun K ↦ foot K = F) ≤
      16 * ((k + 1 : ℕ) : ℝ) * ∑ b ∈ visible Λ τ, E b := by
    refine cutAbs_le (by omega) hβ hE₀ fun K _ hK a ha b hb ↦ ?_
    have h₂ : (Fin.tail a.1 : Site k) ∈ F := by
      rw [← hK]
      exact mem_image_of_mem _ ha
    have h₃ : (Fin.tail b.1 : Site k) ∈ grow F :=
      mem_biUnion.2 ⟨_, h₂, Groups.mem_cube.2 (near_tail hb)⟩
    have h₄ : F.card ≤ (K.biUnion id).card := by
      rw [← hK]
      exact card_image_le
    rw [hE, if_pos h₃]
    refine Real.exp_le_exp.2 ?_
    have h₅ : (F.card : ℝ) ≤ ((K.biUnion id).card : ℝ) := Nat.cast_le.2 h₄
    exact mul_le_mul_of_nonpos_left h₅ (by linarith)
  have h₂ : ∑ b ∈ visible Λ τ, E b ≤
      ((F.card * 3 ^ k : ℕ) * (1 + M : ℝ)) * Real.exp (-β / 4 * F.card) := by
    rw [sum_congr rfl fun b _ ↦ hE b, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h₃ : ((visible Λ τ).filter fun b ↦ (Fin.tail b.1 : Site k) ∈ grow F).card ≤
        (grow F).card * (1 + M) := by
      have h₄ : ((visible Λ τ).filter fun b ↦ (Fin.tail b.1 : Site k) ∈ grow F) =
          (grow F).biUnion fun v ↦ (visible Λ τ).filter fun b ↦ Fin.tail b.1 = v := by
        ext b
        simp only [mem_filter, mem_biUnion]
        constructor
        · rintro ⟨hb, hg⟩
          exact ⟨_, hg, hb, rfl⟩
        · rintro ⟨v, hv, hb, rfl⟩
          exact ⟨hb, hv⟩
      rw [h₄]
      refine card_biUnion_le_card_mul _ _ _ fun v hv ↦ ?_
      have h₅ := card_visible_family (Λ := Λ) hk hF v
      rw [← hτ] at h₅
      have h₆ := hM v hv
      omega
    have h₄ := h₃.trans (Nat.mul_le_mul_right _ (card_grow_le F))
    exact_mod_cast h₄
  unfold fval
  rw [← hτ]
  refine abs_cutSum_le.trans (h₁.trans ?_)
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_)
  ring

/-! ## Loads near a foot that sees two objects -/

/-- The object `X` has a cell next to the foot. -/
def Sees2 (X : Finset (Cell k → Col)) (F : Finset (Site k)) : Prop :=
  ∃ b ∈ X, ∃ y, Groups.plaqs b y ≠ 0 ∧ ∃ x ∈ F, Groups.gap x y ≤ 2

theorem exists_of_load_ne {X : Finset (Cell k → Col)} {v : Site k}
    (h : Groups.load Groups.plaqs X v ≠ 0) : ∃ b ∈ X, Groups.plaqs b v ≠ 0 :=
  GroupGas.exists_of_load h

/-- Over the cells next to a foot that comes near two objects far from each other, each of the two,
and every third one far from them, has few plaquettes. -/
theorem load_le_of_two (hk : 2 ≤ k) {𝒜 : Finset (Finset (Cell k → Col))}
    (hfar : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → Groups.FarApart Groups.plaqs (Groups.root k) X Y)
    {F : Finset (Site k)} (hF : FootLinked F) {Y₁ Y₂ : Finset (Cell k → Col)} (h₁ : Y₁ ∈ 𝒜)
    (h₂ : Y₂ ∈ 𝒜) (hne : Y₁ ≠ Y₂) (s₁ : Sees2 Y₁ F) (s₂ : Sees2 Y₂ F)
    {X : Finset (Cell k → Col)} (hX : X ∈ 𝒜) {v : Site k} (hv : v ∈ grow F) :
    Groups.load Groups.plaqs X v ≤ (F.card + 4) ^ k := by
  by_cases h0 : Groups.load Groups.plaqs X v = 0
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨b, hb, hbv⟩ := exists_of_load_ne h0
  obtain ⟨Y, hY, hXY, c, hc, y, hcy, x, hx, hxy⟩ :
      ∃ Y ∈ 𝒜, X ≠ Y ∧ Sees2 Y F := by
    by_cases h : X = Y₁
    · exact ⟨Y₂, h₂, by rw [h]; exact hne, s₂⟩
    · exact ⟨Y₁, h₁, h, s₁⟩
  obtain ⟨x₀, hx₀, hv₀⟩ := mem_biUnion.1 hv
  have hgap : Groups.gap v y ≤ F.card + 3 := by
    have a₁ := gap_triangle v x₀ y
    have a₂ := gap_triangle x₀ x y
    have a₃ := gap_le_card hF hx₀ hx
    have a₄ := Groups.mem_cube.1 hv₀
    rw [Groups.gap_comm] at a₄
    omega
  have h₃ := hfar X hX Y hY hXY b hb c hc v y hbv hcy
  rw [Groups.dist_eq_gap] at h₃
  have h₄ : 0 ≤ Groups.root k (Groups.load Groups.plaqs Y y) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₅ : Groups.root k (Groups.load Groups.plaqs X v) < ((F.card + 4 : ℕ) : ℝ) := by
    have h₆ : (Groups.gap v y : ℝ) < ((F.card + 4 : ℕ) : ℝ) := Nat.cast_lt.2 (by omega)
    linarith
  have h₆ : ((Groups.load Groups.plaqs X v : ℝ) ^ ((k : ℝ)⁻¹)) ^ k <
      (((F.card + 4 : ℕ)) : ℝ) ^ k :=
    pow_lt_pow_left₀ h₅ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by omega)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at h₆
  have h₇ : Groups.load Groups.plaqs X v < (F.card + 4) ^ k := by exact_mod_cast h₆
  exact h₇.le

/-- At a cell, at most one of objects far from each other has plaquettes. -/
theorem load_biUnion_le (hk : 2 ≤ k) {𝒜 : Finset (Finset (Cell k → Col))}
    (hfar : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → Groups.FarApart Groups.plaqs (Groups.root k) X Y)
    {v : Site k} {M : ℕ} (h : ∀ X ∈ 𝒜, Groups.load Groups.plaqs X v ≤ M) :
    Groups.load Groups.plaqs (𝒜.biUnion id) v ≤ M := by
  by_cases h0 : Groups.load Groups.plaqs (𝒜.biUnion id) v = 0
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨b, hb, hbv⟩ := exists_of_load_ne h0
  obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 hb
  refine le_trans (le_of_eq ?_) (h X hX)
  refine (sum_subset (subset_biUnion_of_mem id hX) fun c hc hcX ↦ ?_).symm
  obtain ⟨Y, hY, hcY⟩ := mem_biUnion.1 hc
  have hXY : X ≠ Y := fun e ↦ hcX (by rw [e]; exact hcY)
  by_contra hcv
  have h₁ := hfar X hX Y hY hXY b hbX c hcY v v hbv hcv
  rw [dist_self] at h₁
  have h₂ : ∀ m : ℕ, 0 ≤ Groups.root k m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith [h₂ (Groups.load Groups.plaqs X v), h₂ (Groups.load Groups.plaqs Y v)]

end ColdIsing.Stepped
