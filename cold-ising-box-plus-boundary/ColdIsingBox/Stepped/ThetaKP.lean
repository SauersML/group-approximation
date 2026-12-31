/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Theta

/-!
# The second polymer expansion converges

The activities of the groups and the factors of the feet are small (`abs_act_le`, `abs_rest_le`),
and the particles and feet that contain a cell have a small total weight (`exists_sum_le`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site Bond bd spins cost contours mem_contours Escapes)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {T : Finset (Finset (Cell k → Col))}
  {G : Finset (Cell k → Col)} {β : ℝ}

theorem mem_pool_iff (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) :
    G ∈ pool g Q H M b₀ S ↔ IsAllowed Q M G ∧
      Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G := by
  constructor
  · intro hG
    have hA : Admissible Q M b₀ S {G} := (admissible_iff hk h).2 ⟨singleton_subset_iff.2 hG,
      fun a ha b hb hne ↦ absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hne⟩
    exact ⟨hA.allowed G (mem_singleton_self G), hA.special G (mem_singleton_self G)⟩
  · rintro ⟨hG, hf⟩
    have hA : Admissible Q M b₀ S {G} := by
      refine ⟨fun a ha ↦ ?_, fun a ha b hb hne ↦
        absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hne, fun a ha ↦ ?_⟩
      · rw [mem_singleton.1 ha]
        exact hG
      · rw [mem_singleton.1 ha]
        exact hf
    exact ((admissible_iff hk h).1 hA).1 (mem_singleton_self G)

theorem allowed_walls (hG : IsAllowed Q M G) :
    ∀ b ∈ G, IsStandard b ∧ IsInterface b :=
  fun b hb ↦ ⟨hG.separate.1 b hb, hG.connected b hb⟩

theorem nonempty_of_allowed (hG : IsAllowed Q M G) : G.Nonempty := by
  obtain ⟨b, hb, -⟩ := hG.std
  exact ⟨b, hb⟩

theorem one_le_groupExcess (hk : 2 ≤ k) (hG : IsAllowed Q M G) : 1 ≤ groupExcess G := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData (k := k) hk
  obtain ⟨b, hb⟩ := nonempty_of_allowed hG
  have h₁ : ∀ c ∈ G, 1 ≤ Walls.excess c := by
    intro c hc
    have h₂ := Groups.two_mul_size_le (allowed_walls hG c hc).1.config
    have h₃ : (1 : ℤ) ≤ (Walls.size c : ℤ) := by
      exact_mod_cast hd.one_le_size c (allowed_walls hG c hc)
    omega
  unfold groupExcess
  exact (h₁ b hb).trans (single_le_sum (f := fun c ↦ Walls.excess c)
    (fun c hc ↦ zero_le_one.trans (h₁ c hc)) hb)

theorem thick_eq_fat (G : Finset (Cell k → Col)) : thick G = GroupGas.fat G := rfl

/-- Groups that are far from each other have disjoint neighbourhoods. -/
theorem thick_disjoint (hk : 2 ≤ k) {A B : Finset (Cell k → Col)}
    (hA : ∀ b ∈ A, IsConfig 0 b) (hB : ∀ b ∈ B, IsConfig 0 b)
    (h : Groups.FarApart Groups.plaqs (Groups.root k) A B) : Disjoint (thick A) (thick B) := by
  refine disjoint_left.2 fun y hy hy' ↦ ?_
  obtain ⟨u, hu, huy⟩ := mem_biUnion.1 hy
  obtain ⟨u', hu', huy'⟩ := mem_biUnion.1 hy'
  obtain ⟨b, hb, hbu⟩ := mem_biUnion.1 hu
  obtain ⟨b', hb', hbu'⟩ := mem_biUnion.1 hu'
  have p₁ : Groups.plaqs b u ≠ 0 :=
    (Groups.plaqs_ne_zero (hA b hb)).2 ((Groups.mem_support (hA b hb)).1 hbu)
  have p₂ : Groups.plaqs b' u' ≠ 0 :=
    (Groups.plaqs_ne_zero (hB b' hb')).2 ((Groups.mem_support (hB b' hb')).1 hbu')
  have h₁ := h b hb b' hb' u u' p₁ p₂
  have hgap : Groups.gap u u' ≤ 2 := by
    have h₂ := gap_triangle u y u'
    have h₃ := Groups.mem_cube.1 huy
    have h₄ := Groups.mem_cube.1 huy'
    rw [Groups.gap_comm y u'] at h₂
    omega
  have hr : ∀ (X : Finset (Cell k → Col)) (c : Cell k → Col), c ∈ X → ∀ v,
      Groups.plaqs c v ≠ 0 → 1 ≤ Groups.root k (Groups.load Groups.plaqs X v) :=
    fun X c hc v hv ↦ Groups.one_le_root hk _
      (Nat.one_le_iff_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (Groups.one_le_load hc hv)))
  have h₅ := hr A b hb u p₁
  have h₆ := hr B b' hb' u' p₂
  rw [Groups.dist_eq_gap] at h₁
  have h₇ : (Groups.gap u u' : ℝ) ≤ 2 := by exact_mod_cast hgap
  linarith

/-! ## The activities of the groups -/

/-- The interactions of one group alone are smaller than its excess. -/
theorem exists_abs_DC_le (hk : 2 ≤ k) : ∃ β₀ : ℝ, 64 * ((k + 1 : ℕ) : ℝ) ≤ β₀ ∧ ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → ∀ G ∈ pool g Q H M b₀ S,
      |∑ F ∈ Phi Q H, DC H Q β F G| ≤ (groupExcess G : ℝ) := by
  have P := facts_of_two_le hk
  obtain ⟨D, hD0, hover⟩ := exists_over_std hk
  refine ⟨max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (2 * D)), le_max_left _ _,
    fun β hβ g Q H L M Rm b₀ S h G hG ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (2 * D) ≤ β := (le_max_right _ _).trans hβ
  have hA := allowed_of_pool hk h hG
  have h0 := flat_env hk h
  obtain ⟨V, -, hV, hb, hw, hsp, -, -⟩ := exists_interface hk h0 (admissible_flat_single hA)
  have hG' : G ∈ stdGroups (fun _ ↦ 0) V := by
    rw [hV]
    exact mem_singleton_self G
  have hm : (0 : ℝ) ≤ (groupExcess G : ℝ) := by
    have := one_le_groupExcess hk hA
    exact_mod_cast (by omega : (0 : ℤ) ≤ groupExcess G)
  -- one configuration
  have key : ∀ A : Finset (Cell k → Col),
      ∑ F ∈ (Phi Q H).filter (fun F ↦ Meets F G),
          |fval β (cylinder Q H H) (H / 4) (spins (ground (fun _ : Cell k ↦ (0 : ℤ)))
            (removeW (fun _ ↦ 0) V A)) F| ≤
        D * Real.exp (-(β / 8)) * (groupExcess G : ℝ) := by
    intro A
    refine le_trans ?_ (hover β hβ₁ (fun _ ↦ 0) V G A (cylinder Q H H) (H / 4) h0.data.tame hG')
    unfold fval cutSum cutAbs
    refine le_trans (sum_le_sum fun F _ ↦ abs_sum_le_sum_abs _ _) ?_
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg (fun K hK ↦ ?_) fun _ _ _ ↦ abs_nonneg _
      obtain ⟨F, hF, hK⟩ := mem_biUnion.1 hK
      obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_cut.1 hK
      refine mem_cut.2 ⟨h₁, h₂, h₃, (over_iff_foot _ K).2 ?_⟩
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (mem_filter.1 hF).2
      rw [h₄]
      exact ⟨x, hx, mem_coe.2 hx'⟩
    · intro F _ F' _ hne
      refine disjoint_left.2 fun K hK hK' ↦ hne ?_
      rw [← (mem_cut.1 hK).2.2.2, ← (mem_cut.1 hK').2.2.2]
  have e₁ : spins (ground (fun _ : Cell k ↦ (0 : ℤ))) (removeW (fun _ ↦ 0) V ∅) =
      spinC (flatB : Cell k → Col) ∅ {G} := by
    rw [removeW_empty hk h0.data.tame, hsp]
  have e₀ : spins (ground (fun _ : Cell k ↦ (0 : ℤ))) (removeW (fun _ ↦ 0) V G) =
      spinC (flatB : Cell k → Col) ∅ ∅ := by
    rw [spins_removeW hk h0.data.tame, hb, hw]
    unfold spinC
    rw [singleton_biUnion, biUnion_empty, union_empty, empty_union, id_eq, sdiff_self]
    rfl
  have h₁ := key ∅
  have h₂ := key G
  rw [e₁] at h₁
  rw [e₀] at h₂
  have hsum : ∑ F ∈ Phi Q H, DC H Q β F G =
      ∑ F ∈ (Phi Q H).filter (fun F ↦ Meets F G), DC H Q β F G := by
    refine (sum_subset (filter_subset _ _) fun F hF hF' ↦ ?_).symm
    exact DC_eq_zero hk h hG fun hm ↦ hF' (mem_filter.2 ⟨hF, hm⟩)
  have h₃ : D * Real.exp (-(β / 8)) * (groupExcess G : ℝ) * 2 ≤ (groupExcess G : ℝ) := by
    have h₄ := mul_exp_neg_le_one (D := 2 * D) (x := β / 8) (by linarith)
    have h₅ := mul_le_mul_of_nonneg_right h₄ hm
    nlinarith [h₅]
  rw [hsum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_sum fun F _ ↦ abs_sub _ _) ?_
  rw [sum_add_distrib]
  unfold fC
  linarith

end ColdIsing.Stepped
