/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.ClusterExpansion.Gas
public import ColdIsingBox.ClusterExpansion.LinkedSets

/-!
# Particles with an interaction of many bodies, as a polymer gas

There is a finite set `P` of *particles*, some pairs of which are *close*, and a finite set `Φ` of
*feet*.  A set of particles, no two close, has the weight
`∏ G ∈ B, z G * exp (-∑ F ∈ Φ, f F B)`, where `f F B` depends only on the particles of `B` that
the foot `F` meets.

* `sum_eq_Z`: the sum of these weights is `exp (-∑ F, f F ∅)` times the partition function of a gas
  with a hard core.  Its polymers are the connected sets of particles and feet.
* `sum_linked_prod_le`: the sum over connected sets with a product weight (Kotecky and Preiss).
* `gas_expansion`: if the particles and feet have small weights, the partition function is positive
  and the sum of its clusters converges, with an exponential factor in the size of their support.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace PolymerGas

open Finset LinkedSets

/-! ## 1. Connected sets with a product weight -/

section Trees

variable {V : Type*} [DecidableEq V] {nb : V → Finset V}

theorem prod_one_add_mono {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) {A B : Finset V} (h : A ⊆ B) :
    ∏ v ∈ A, (1 + y v) ≤ ∏ v ∈ B, (1 + y v) := by
  rw [← prod_sdiff h]
  refine le_mul_of_one_le_left (prod_nonneg fun v _ ↦ add_nonneg zero_le_one (hy v)) ?_
  calc (1 : ℝ) = ∏ _v ∈ B \ A, (1 : ℝ) := prod_const_one.symm
    _ ≤ ∏ v ∈ B \ A, (1 + y v) :=
      prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ le_add_of_nonneg_right (hy v)

theorem sum_reached_prod_le {σ y : V → ℝ} (hσ : ∀ v, 0 ≤ σ v) (hy : ∀ v, 0 ≤ y v)
    (S : Finset V) (h : ∀ u ∈ S, σ u * ∏ v ∈ nb u, (1 + y v) ≤ y u) :
    ∀ U : Finset V,
      ∑ A ∈ S.powerset.filter (Reached nb U), ∏ a ∈ A, σ a ≤ ∏ u ∈ U, (1 + y u) := by
  have h1 : ∀ v, 0 ≤ 1 + y v := fun v ↦ add_nonneg zero_le_one (hy v)
  induction S using Finset.strongInduction with
  | H S ih =>
    intro U
    by_cases hU : ∀ u ∈ U, u ∉ S
    · have h₁ : ∑ A ∈ S.powerset.filter (Reached nb U), ∏ a ∈ A, σ a ≤
          ∑ A ∈ ({∅} : Finset (Finset V)), ∏ a ∈ A, σ a := by
        refine sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦
          prod_nonneg fun a _ ↦ hσ a
        have hA' := mem_filter.1 hA
        exact mem_singleton.2 (hA'.2.eq_empty (mem_powerset.1 hA'.1) hU)
      rw [sum_singleton, prod_empty] at h₁
      refine h₁.trans ?_
      have h₂ := prod_one_add_mono hy (empty_subset U)
      rwa [prod_empty] at h₂
    · obtain ⟨u, huU, huS⟩ : ∃ u ∈ U, u ∈ S := by
        by_contra hcon
        exact hU fun u hu hu' ↦ hcon ⟨u, hu, hu'⟩
      have hss : S.erase u ⊂ S := erase_ssubset huS
      have hu : ∀ A ∈ (S.erase u).powerset, u ∉ A := fun A hA h ↦
        notMem_erase u S (mem_powerset.1 hA h)
      have ih' := ih _ hss fun v hv ↦ h v (mem_of_mem_erase hv)
      have h₁ : ∑ A ∈ S.powerset.filter (Reached nb U), ∏ a ∈ A, σ a =
          ∑ A ∈ (S.erase u).powerset.filter (Reached nb U), ∏ a ∈ A, σ a +
            σ u * ∑ A ∈ (S.erase u).powerset.filter (fun A ↦ Reached nb U (insert u A)),
              ∏ a ∈ A, σ a := by
        have e : S.powerset = (insert u (S.erase u)).powerset := by rw [insert_erase huS]
        rw [sum_filter, e, sum_powerset_insert (notMem_erase u S), sum_filter, sum_filter, mul_sum]
        congr 1
        refine sum_congr rfl fun A hA ↦ ?_
        rw [prod_insert (hu A hA), mul_ite, mul_zero]
      have h₂ : ∑ A ∈ (S.erase u).powerset.filter (Reached nb U), ∏ a ∈ A, σ a ≤
          ∏ v ∈ U.erase u, (1 + y v) := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦
          prod_nonneg fun a _ ↦ hσ a) (ih' (U.erase u))
        have hA' := mem_filter.1 hA
        exact mem_filter.2 ⟨hA'.1, hA'.2.erase (hu A hA'.1)⟩
      have h₃ : ∑ A ∈ (S.erase u).powerset.filter (fun A ↦ Reached nb U (insert u A)),
          ∏ a ∈ A, σ a ≤ (∏ v ∈ U.erase u, (1 + y v)) * ∏ v ∈ nb u, (1 + y v) := by
        have h₄ : ∑ A ∈ (S.erase u).powerset.filter (fun A ↦ Reached nb U (insert u A)),
            ∏ a ∈ A, σ a ≤ ∏ v ∈ U.erase u ∪ nb u, (1 + y v) := by
          refine le_trans (sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦
            prod_nonneg fun a _ ↦ hσ a) (ih' (U.erase u ∪ nb u))
          have hA' := mem_filter.1 hA
          exact mem_filter.2 ⟨hA'.1, hA'.2.of_insert (hu A hA'.1)⟩
        refine h₄.trans ?_
        rw [← prod_union_inter]
        refine le_mul_of_one_le_right (prod_nonneg fun v _ ↦ h1 v) ?_
        have h₅ := prod_one_add_mono hy (empty_subset (U.erase u ∩ nb u))
        rwa [prod_empty] at h₅
      have h₆ : ∏ v ∈ U, (1 + y v) = (∏ v ∈ U.erase u, (1 + y v)) * (1 + y u) :=
        (prod_erase_mul U (fun v ↦ 1 + y v) huU).symm
      rw [h₁, h₆]
      have hP : 0 ≤ ∏ v ∈ U.erase u, (1 + y v) := prod_nonneg fun v _ ↦ h1 v
      calc _ ≤ (∏ v ∈ U.erase u, (1 + y v)) +
            σ u * ((∏ v ∈ U.erase u, (1 + y v)) * ∏ v ∈ nb u, (1 + y v)) :=
            add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ (hσ u))
        _ = (∏ v ∈ U.erase u, (1 + y v)) +
            (∏ v ∈ U.erase u, (1 + y v)) * (σ u * ∏ v ∈ nb u, (1 + y v)) := by ring
        _ ≤ (∏ v ∈ U.erase u, (1 + y v)) + (∏ v ∈ U.erase u, (1 + y v)) * y u :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (h u huS) hP)
        _ = (∏ v ∈ U.erase u, (1 + y v)) * (1 + y u) := by ring

/-- **The sum over the connected sets that contain `v`.** -/
theorem sum_linked_prod_le {σ y : V → ℝ} (hσ : ∀ v, 0 ≤ σ v) (hy : ∀ v, 0 ≤ y v)
    (S : Finset V) (h : ∀ u ∈ S, σ u * ∏ v ∈ nb u, (1 + y v) ≤ y u) {v : V} (hv : v ∈ S) :
    ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), ∏ a ∈ A, σ a ≤ y v := by
  have h₁ : ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), ∏ a ∈ A, σ a ≤
      σ v * ∑ A ∈ (S.erase v).powerset.filter (Reached nb (nb v)), ∏ a ∈ A, σ a := by
    have hinj : Set.InjOn (fun A : Finset V ↦ A.erase v)
        (S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A)) := by
      intro A hA B hB e
      have hA' := (mem_filter.1 (mem_coe.1 hA)).2.1
      have hB' := (mem_filter.1 (mem_coe.1 hB)).2.1
      have e' : A.erase v = B.erase v := e
      rw [← insert_erase hA', e', insert_erase hB']
    have h₂ : ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), ∏ a ∈ A, σ a =
        σ v * ∑ A ∈ S.powerset.filter (fun A ↦ v ∈ A ∧ Linked nb A), ∏ a ∈ A.erase v, σ a := by
      rw [mul_sum]
      exact sum_congr rfl fun A hA ↦ (mul_prod_erase A σ (mem_filter.1 hA).2.1).symm
    rw [h₂, ← sum_image (f := fun B : Finset V ↦ ∏ a ∈ B, σ a) hinj]
    refine mul_le_mul_of_nonneg_left ?_ (hσ v)
    refine sum_le_sum_of_subset_of_nonneg (fun B hB ↦ ?_) fun B _ _ ↦ prod_nonneg fun a _ ↦ hσ a
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    have hA' := mem_filter.1 hA
    have h₃ : Linked nb (insert v (A.erase v)) := by
      rw [insert_erase hA'.2.1]
      exact hA'.2.2
    exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase v (mem_powerset.1 hA'.1)),
      h₃.reached (notMem_erase v A)⟩
  refine h₁.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (hσ v)) (h v hv))
  exact sum_reached_prod_le hσ hy _ (fun u hu ↦ h u (mem_of_mem_erase hu)) (nb v)

end Trees

/-! ## 2. Particles and feet -/

namespace Interaction

variable {α φ : Type*} [DecidableEq α] [DecidableEq φ]
  (P : Finset α) (Φ : Finset φ) (close : α → α → Prop) (meets : φ → α → Prop)

/-- Neighbours in the graph of particles and feet. -/
noncomputable def nbr : α ⊕ φ → Finset (α ⊕ φ) :=
  Sum.elim
    (fun G ↦ insert (.inl G) (if G ∈ P then (Φ.filter fun F ↦ meets F G).image .inr else ∅))
    (fun F ↦ insert (.inr F) (if F ∈ Φ then (P.filter fun G ↦ meets F G).image .inl else ∅))

/-- No two particles are close. -/
def Spread (B : Finset α) : Prop := ∀ G ∈ B, ∀ G' ∈ B, G ≠ G' → ¬ close G G'

/-- A set of particles and feet: no two particles close, and each foot meets one of them. -/
def Valid (B : Finset (α ⊕ φ)) : Prop :=
  Spread close B.toLeft ∧ ∀ F ∈ B.toRight, ∃ G ∈ B.toLeft, meets F G

/-- The polymers: connected valid sets. -/
noncomputable def polys : Finset (Finset (α ⊕ φ)) :=
  (P.disjSum Φ).powerset.filter fun A ↦
    A.Nonempty ∧ Linked (nbr P Φ meets) A ∧ Valid close meets A

/-- Two elements that may not be in different polymers. -/
def Bad : α ⊕ φ → α ⊕ φ → Prop :=
  Sum.elim (fun G ↦ Sum.elim (fun G' ↦ G = G' ∨ close G G') (fun F ↦ meets F G))
    (fun F ↦ Sum.elim (fun G ↦ meets F G) (fun F' ↦ F = F'))

/-- Incompatible polymers. -/
def Inc (A A' : Finset (α ⊕ φ)) : Prop := ∃ u ∈ A, ∃ v ∈ A', Bad close meets u v

/-- The factor of one element of a polymer. -/
noncomputable def vw (a : α → ℝ) (h : φ → Finset α → ℝ) (B : Finset (α ⊕ φ)) : α ⊕ φ → ℝ :=
  Sum.elim a fun F ↦ h F (B.toLeft.filter fun G ↦ meets F G)

/-- The weight of a polymer. -/
noncomputable def wgt (a : α → ℝ) (h : φ → Finset α → ℝ) (B : Finset (α ⊕ φ)) : ℝ :=
  ∏ v ∈ B, vw meets a h B v

variable {P Φ close meets}

theorem self_mem_nbr (u : α ⊕ φ) : u ∈ nbr P Φ meets u := by
  cases u with
  | inl G => exact mem_insert_self _ _
  | inr F => exact mem_insert_self _ _

theorem inr_mem_nbr_inl {F : φ} {G : α} :
    (.inr F : α ⊕ φ) ∈ nbr P Φ meets (.inl G) ↔ G ∈ P ∧ F ∈ Φ ∧ meets F G := by
  unfold nbr
  rw [Sum.elim_inl, mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd h Sum.inr_ne_inl
    · split_ifs at h with hG
      · obtain ⟨F', hF', e⟩ := mem_image.1 h
        cases e
        exact ⟨hG, (mem_filter.1 hF').1, (mem_filter.1 hF').2⟩
      · exact absurd h (notMem_empty _)
  · rintro ⟨hG, hF, hm⟩
    rw [if_pos hG]
    exact Or.inr (mem_image_of_mem _ (mem_filter.2 ⟨hF, hm⟩))

theorem inl_mem_nbr_inr {F : φ} {G : α} :
    (.inl G : α ⊕ φ) ∈ nbr P Φ meets (.inr F) ↔ G ∈ P ∧ F ∈ Φ ∧ meets F G := by
  unfold nbr
  rw [Sum.elim_inr, mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd h Sum.inl_ne_inr
    · split_ifs at h with hF
      · obtain ⟨G', hG', e⟩ := mem_image.1 h
        cases e
        exact ⟨(mem_filter.1 hG').1, hF, (mem_filter.1 hG').2⟩
      · exact absurd h (notMem_empty _)
  · rintro ⟨hG, hF, hm⟩
    rw [if_pos hF]
    exact Or.inr (mem_image_of_mem _ (mem_filter.2 ⟨hG, hm⟩))

theorem inl_mem_nbr_inl {G G' : α} (h : (.inl G' : α ⊕ φ) ∈ nbr P Φ meets (.inl G)) : G' = G := by
  unfold nbr at h
  rw [Sum.elim_inl, mem_insert] at h
  rcases h with h | h
  · exact Sum.inl_injective h
  · split_ifs at h
    · obtain ⟨F, -, e⟩ := mem_image.1 h
      exact absurd e Sum.inr_ne_inl
    · exact absurd h (notMem_empty _)

theorem inr_mem_nbr_inr {F F' : φ} (h : (.inr F' : α ⊕ φ) ∈ nbr P Φ meets (.inr F)) : F' = F := by
  unfold nbr at h
  rw [Sum.elim_inr, mem_insert] at h
  rcases h with h | h
  · exact Sum.inr_injective h
  · split_ifs at h
    · obtain ⟨G, -, e⟩ := mem_image.1 h
      exact absurd e Sum.inl_ne_inr
    · exact absurd h (notMem_empty _)

theorem nbr_symm (u v : α ⊕ φ) (h : v ∈ nbr P Φ meets u) : u ∈ nbr P Φ meets v := by
  cases u with
  | inl G =>
    cases v with
    | inl G' =>
      rw [inl_mem_nbr_inl h]
      exact self_mem_nbr _
    | inr F => exact inl_mem_nbr_inr.2 (inr_mem_nbr_inl.1 h)
  | inr F =>
    cases v with
    | inl G => exact inr_mem_nbr_inl.2 (inl_mem_nbr_inr.1 h)
    | inr F' =>
      rw [inr_mem_nbr_inr h]
      exact self_mem_nbr _

theorem bad_of_mem_nbr {u v : α ⊕ φ} (h : v ∈ nbr P Φ meets u) : Bad close meets u v := by
  cases u with
  | inl G =>
    cases v with
    | inl G' => exact Or.inl (inl_mem_nbr_inl h).symm
    | inr F => exact (inr_mem_nbr_inl.1 h).2.2
  | inr F =>
    cases v with
    | inl G => exact (inl_mem_nbr_inr.1 h).2.2
    | inr F' => exact (inr_mem_nbr_inr h).symm

theorem bad_symm (hs : ∀ G G', close G G' → close G' G) {u v : α ⊕ φ}
    (h : Bad close meets u v) : Bad close meets v u := by
  cases u with
  | inl G =>
    cases v with
    | inl G' => exact Or.imp Eq.symm (hs _ _) h
    | inr F => exact h
  | inr F =>
    cases v with
    | inl G => exact h
    | inr F' => exact Eq.symm h

theorem inc_symm (hs : ∀ G G', close G G' → close G' G) (A A' : Finset (α ⊕ φ))
    (h : Inc close meets A A') : Inc close meets A' A := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  exact ⟨v, hv, u, hu, bad_symm hs huv⟩

theorem mem_polys {A : Finset (α ⊕ φ)} : A ∈ polys P Φ close meets ↔
    A ⊆ P.disjSum Φ ∧ A.Nonempty ∧ Linked (nbr P Φ meets) A ∧ Valid close meets A := by
  unfold polys
  rw [mem_filter, mem_powerset]

/-- In a component of a valid set, a foot meets the same particles as in the whole set. -/
theorem filter_part {B A : Finset (α ⊕ φ)} (hB : B ⊆ P.disjSum Φ)
    (hA : A ∈ parts (nbr P Φ meets) B) {F : φ} (hF : F ∈ A.toRight) :
    (A.toLeft.filter fun G ↦ meets F G) = B.toLeft.filter fun G ↦ meets F G := by
  have h := mem_parts.1 hA
  ext G
  simp only [mem_filter, mem_toLeft]
  refine and_congr_left fun hm ↦ ⟨fun hG ↦ h.1 hG, fun hG ↦ ?_⟩
  by_contra hGA
  have hFA := mem_toRight.1 hF
  have hGP : G ∈ P := inl_mem_disjSum.1 (hB hG)
  have hFΦ : F ∈ Φ := inr_mem_disjSum.1 (hB (h.1 hFA))
  exact h.2.2.2 _ hFA _ (mem_sdiff.2 ⟨hG, hGA⟩) (inl_mem_nbr_inr.2 ⟨hGP, hFΦ, hm⟩)

theorem part_mem_polys {B A : Finset (α ⊕ φ)} (hB : B ⊆ P.disjSum Φ)
    (hv : Valid close meets B) (hA : A ∈ parts (nbr P Φ meets) B) :
    A ∈ polys P Φ close meets := by
  have h := mem_parts.1 hA
  have hL : A.toLeft ⊆ B.toLeft := fun G hG ↦ mem_toLeft.2 (h.1 (mem_toLeft.1 hG))
  refine mem_polys.2 ⟨h.1.trans hB, h.2.1, h.2.2.1,
    fun G hG G' hG' ↦ hv.1 G (hL hG) G' (hL hG'), fun F hF ↦ ?_⟩
  obtain ⟨G, hG, hm⟩ := hv.2 F (mem_toRight.2 (h.1 (mem_toRight.1 hF)))
  have hG' : G ∈ A.toLeft.filter fun G ↦ meets F G := by
    rw [filter_part hB hA hF]
    exact mem_filter.2 ⟨hG, hm⟩
  exact ⟨G, (mem_filter.1 hG').1, hm⟩

theorem prod_parts_wgt {B : Finset (α ⊕ φ)} (hB : B ⊆ P.disjSum Φ) (a : α → ℝ)
    (h : φ → Finset α → ℝ) :
    ∏ A ∈ parts (nbr P Φ meets) B, wgt meets a h A = wgt meets a h B := by
  have h₁ : ∀ A ∈ parts (nbr P Φ meets) B,
      wgt meets a h A = ∏ v ∈ A, vw meets a h B v := by
    intro A hA
    refine prod_congr rfl fun v hv ↦ ?_
    cases v with
    | inl G => rfl
    | inr F => exact congrArg (h F) (filter_part hB hA (mem_toRight.2 hv))
  have hd : Set.PairwiseDisjoint (↑(parts (nbr P Φ meets) B) : Set (Finset (α ⊕ φ))) id := by
    intro A hA A' hA' hne
    refine disjoint_left.2 fun v hv hv' ↦ ?_
    exact parts_apart nbr_symm hA hA' hne v hv v hv' (self_mem_nbr v)
  rw [prod_congr rfl h₁]
  have h₂ := prod_biUnion (f := vw meets a h B) hd
  rw [biUnion_parts nbr_symm] at h₂
  exact h₂.symm

/-- The partition function as a sum over the valid sets. -/
theorem Z_eq_sum_valid (a : α → ℝ) (h : φ → Finset α → ℝ) :
    Z (Inc close meets) (wgt meets a h) (polys P Φ close meets) =
      ∑ B ∈ (P.disjSum Φ).powerset.filter (Valid close meets), wgt meets a h B := by
  unfold Z wt
  rw [← sum_filter]
  symm
  refine sum_bij (fun B _ ↦ parts (nbr P Φ meets) B) (fun B hB ↦ ?_) (fun B _ B' _ e ↦ ?_)
    (fun X hX ↦ ?_) fun B hB ↦ ?_
  · obtain ⟨hB₁, hv⟩ := mem_filter.1 hB
    have hB₂ := mem_powerset.1 hB₁
    refine mem_filter.2 ⟨mem_powerset.2 fun A hA ↦ part_mem_polys hB₂ hv hA,
      fun A hA A' hA' hne ⟨u, hu, w, hw, huw⟩ ↦ ?_⟩
    have hap := parts_apart nbr_symm hA hA' hne
    have hsub := (mem_parts.1 hA).1
    have hsub' := (mem_parts.1 hA').1
    have huP := hB₂ (hsub hu)
    have hwP := hB₂ (hsub' hw)
    have hneq : u ≠ w := fun e ↦ hap u hu w hw (e ▸ self_mem_nbr u)
    cases u with
    | inl G =>
      cases w with
      | inl G' =>
        have hne' : G ≠ G' := fun e ↦ hneq (by rw [e])
        rcases huw with e | hc
        · exact hne' e
        · exact hv.1 G (mem_toLeft.2 (hsub hu)) G' (mem_toLeft.2 (hsub' hw)) hne' hc
      | inr F =>
        exact hap _ hu _ hw (inr_mem_nbr_inl.2
          ⟨inl_mem_disjSum.1 huP, inr_mem_disjSum.1 hwP, huw⟩)
    | inr F =>
      cases w with
      | inl G =>
        exact hap _ hu _ hw (inl_mem_nbr_inr.2
          ⟨inl_mem_disjSum.1 hwP, inr_mem_disjSum.1 huP, huw⟩)
      | inr F' => exact hneq (congrArg Sum.inr huw)
  · have h' := congrArg (fun X : Finset (Finset (α ⊕ φ)) ↦ X.biUnion id) e
    simpa only [biUnion_parts nbr_symm] using h'
  · obtain ⟨hX₁, hc⟩ := mem_filter.1 hX
    have hX₂ := mem_powerset.1 hX₁
    have hpart : parts (nbr P Φ meets) (X.biUnion id) = X := by
      refine parts_biUnion nbr_symm self_mem_nbr X (fun A hA ↦ ?_) fun A hA A' hA' hne u hu v hv h ↦
        hc A hA A' hA' hne ⟨u, hu, v, hv, bad_of_mem_nbr h⟩
      exact ⟨(mem_polys.1 (hX₂ hA)).2.1, (mem_polys.1 (hX₂ hA)).2.2.1⟩
    refine ⟨X.biUnion id, mem_filter.2 ⟨mem_powerset.2 (biUnion_subset.2 fun A hA ↦
      (mem_polys.1 (hX₂ hA)).1), fun G hG G' hG' hne hcl ↦ ?_, fun F hF ↦ ?_⟩, hpart⟩
    · obtain ⟨A, hA, hGA⟩ := mem_biUnion.1 (mem_toLeft.1 hG)
      obtain ⟨A', hA', hGA'⟩ := mem_biUnion.1 (mem_toLeft.1 hG')
      by_cases hAA : A = A'
      · subst hAA
        exact (mem_polys.1 (hX₂ hA)).2.2.2.1 G (mem_toLeft.2 hGA) G' (mem_toLeft.2 hGA') hne hcl
      · exact hc A hA A' hA' hAA ⟨_, hGA, _, hGA', Or.inr hcl⟩
    · obtain ⟨A, hA, hFA⟩ := mem_biUnion.1 (mem_toRight.1 hF)
      obtain ⟨G, hG, hm⟩ := (mem_polys.1 (hX₂ hA)).2.2.2.2 F (mem_toRight.2 hFA)
      exact ⟨G, mem_toLeft.2 (mem_biUnion.2 ⟨A, hA, mem_toLeft.1 hG⟩), hm⟩
  · exact (prod_parts_wgt (mem_powerset.1 (mem_filter.1 hB).1) a h).symm

theorem wgt_disjSum (a : α → ℝ) (h : φ → Finset α → ℝ) (B : Finset α) (E : Finset φ) :
    wgt meets a h (B.disjSum E) =
      (∏ G ∈ B, a G) * ∏ F ∈ E, h F (B.filter fun G ↦ meets F G) := by
  unfold wgt
  rw [prod_disjSum]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun F _ ↦ ?_)
  change h F ((B.disjSum E).toLeft.filter fun G ↦ meets F G) = _
  rw [toLeft_disjSum]

/-- **The partition function as a sum over sets of particles.** -/
theorem Z_polys (a : α → ℝ) (h : φ → Finset α → ℝ) (h0 : ∀ F ∈ Φ, h F ∅ = 0) :
    Z (Inc close meets) (wgt meets a h) (polys P Φ close meets) =
      ∑ B ∈ P.powerset.filter (Spread close),
        (∏ G ∈ B, a G) * ∏ F ∈ Φ, (1 + h F (B.filter fun G ↦ meets F G)) := by
  rw [Z_eq_sum_valid]
  have e : ∀ B ∈ P.powerset.filter (Spread close),
      (∏ G ∈ B, a G) * ∏ F ∈ Φ, (1 + h F (B.filter fun G ↦ meets F G)) =
        ∑ E ∈ Φ.powerset.filter (fun E ↦ ∀ F ∈ E, ∃ G ∈ B, meets F G),
          wgt meets a h (B.disjSum E) := by
    intro B _
    rw [prod_one_add, mul_sum]
    symm
    rw [sum_congr rfl fun E _ ↦ wgt_disjSum (meets := meets) a h B E]
    refine sum_subset (filter_subset _ _) fun E hE hE' ↦ ?_
    obtain ⟨F, hF, hn⟩ : ∃ F ∈ E, ¬ ∃ G ∈ B, meets F G := by
      by_contra hcon
      exact hE' (mem_filter.2 ⟨hE, fun F hF ↦ by
        by_contra h'
        exact hcon ⟨F, hF, h'⟩⟩)
    have e₀ : B.filter (fun G ↦ meets F G) = ∅ :=
      filter_eq_empty_iff.2 fun G hG hm ↦ hn ⟨G, hG, hm⟩
    rw [prod_eq_zero (f := fun F ↦ h F (B.filter fun G ↦ meets F G)) hF
      (by rw [e₀]; exact h0 F (mem_powerset.1 hE hF)), mul_zero]
  rw [sum_congr rfl e, sum_sigma']
  refine sum_bij' (fun B _ ↦ ⟨B.toLeft, B.toRight⟩) (fun p _ ↦ p.1.disjSum p.2)
    (fun B hB ↦ ?_) (fun p hp ↦ ?_) (fun B _ ↦ toLeft_disjSum_toRight) (fun p _ ↦ ?_)
    (fun B _ ↦ ?_)
  · obtain ⟨hB₁, hv⟩ := mem_filter.1 hB
    have hB₂ := mem_powerset.1 hB₁
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_powerset.2 fun G hG ↦
      inl_mem_disjSum.1 (hB₂ (mem_toLeft.1 hG)), hv.1⟩, mem_filter.2 ⟨mem_powerset.2 fun F hF ↦
      inr_mem_disjSum.1 (hB₂ (mem_toRight.1 hF)), hv.2⟩⟩
  · obtain ⟨h₁, h₂⟩ := mem_sigma.1 hp
    obtain ⟨h₁, hs⟩ := mem_filter.1 h₁
    obtain ⟨h₂, hm⟩ := mem_filter.1 h₂
    refine mem_filter.2 ⟨mem_powerset.2 (disjSum_mono (mem_powerset.1 h₁) (mem_powerset.1 h₂)),
      ?_, ?_⟩
    · rwa [toLeft_disjSum]
    · rwa [toLeft_disjSum, toRight_disjSum]
  · obtain ⟨x, y⟩ := p
    simp only [toLeft_disjSum, toRight_disjSum]
  · change wgt meets a h B = wgt meets a h (B.toLeft.disjSum B.toRight)
    rw [toLeft_disjSum_toRight]

/-- The weight of a foot: what is left of its interaction after the parts of single particles. -/
noncomputable def rest (f : φ → Finset α → ℝ) (Δ : φ → α → ℝ) (F : φ) (B : Finset α) : ℝ :=
  Real.exp (-(f F B - f F ∅ - ∑ G ∈ B, Δ F G)) - 1

theorem rest_empty (f : φ → Finset α → ℝ) (Δ : φ → α → ℝ) (F : φ) : rest f Δ F ∅ = 0 := by
  unfold rest
  rw [sum_empty, sub_zero, sub_self, neg_zero, Real.exp_zero, sub_self]

/-- The activity of a particle. -/
noncomputable def act (Φ : Finset φ) (z : α → ℝ) (Δ : φ → α → ℝ) (G : α) : ℝ :=
  z G * Real.exp (-∑ F ∈ Φ, Δ F G)

/-- **The particles with their interaction are a gas with a hard core.** -/
theorem sum_eq_Z (z : α → ℝ) (f : φ → Finset α → ℝ) (Δ : φ → α → ℝ)
    (hΔ : ∀ F ∈ Φ, ∀ G ∈ P, ¬ meets F G → Δ F G = 0)
    (hf : ∀ B ⊆ P, Spread close B → ∀ F ∈ Φ, f F B = f F (B.filter fun G ↦ meets F G)) :
    ∑ B ∈ P.powerset.filter (Spread close), (∏ G ∈ B, z G) * Real.exp (-∑ F ∈ Φ, f F B) =
      Real.exp (-∑ F ∈ Φ, f F ∅) *
        Z (Inc close meets) (wgt meets (act Φ z Δ) (rest f Δ)) (polys P Φ close meets) := by
  rw [Z_polys _ _ fun F _ ↦ rest_empty f Δ F, mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  obtain ⟨hB₁, hs⟩ := mem_filter.1 hB
  have hBP := mem_powerset.1 hB₁
  have e₁ : ∀ F ∈ Φ, 1 + rest f Δ F (B.filter fun G ↦ meets F G) =
      Real.exp (-(f F B - f F ∅ - ∑ G ∈ B, Δ F G)) := by
    intro F hF
    have e₂ : ∑ G ∈ B.filter (fun G ↦ meets F G), Δ F G = ∑ G ∈ B, Δ F G := by
      refine sum_subset (filter_subset _ _) fun G hG hG' ↦ hΔ F hF G (hBP hG) fun hm ↦
        hG' (mem_filter.2 ⟨hG, hm⟩)
    unfold rest
    rw [← hf B hBP hs F hF, e₂, add_sub_cancel]
  rw [prod_congr rfl e₁, ← Real.exp_sum]
  unfold act
  rw [prod_mul_distrib, ← Real.exp_sum]
  have e₃ : Real.exp (-∑ F ∈ Φ, f F B) = Real.exp (-∑ F ∈ Φ, f F ∅) *
      (Real.exp (∑ G ∈ B, -∑ F ∈ Φ, Δ F G) *
        Real.exp (∑ F ∈ Φ, -(f F B - f F ∅ - ∑ G ∈ B, Δ F G))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    simp only [sum_neg_distrib, sum_sub_distrib]
    rw [sum_comm (s := B) (t := Φ)]
    ring
  rw [e₃]
  ring

/-! ## 3. Convergence -/

variable {X : Type*} [DecidableEq X] (supp : α ⊕ φ → Finset X)

/-- The cells of a polymer. -/
def psupp (A : Finset (α ⊕ φ)) : Finset X := A.biUnion supp

/-- The cells of a cluster. -/
def csupp (K : Finset (Finset (α ⊕ φ))) : Finset X := K.biUnion (psupp supp)

theorem isWeight_csupp {c : ℝ} (hc : 0 ≤ c) :
    IsWeight fun K : Finset (Finset (α ⊕ φ)) ↦ Real.exp (c * (csupp supp K).card) where
  pos _ := Real.exp_pos _
  empty := by
    change Real.exp (c * ((csupp supp ∅).card : ℝ)) = 1
    rw [csupp, biUnion_empty, card_empty, Nat.cast_zero, mul_zero, Real.exp_zero]
  union K L := by
    rw [← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
    have e : csupp supp (K ∪ L) = csupp supp K ∪ csupp supp L := union_biUnion
    rw [e, ← Nat.cast_add]
    exact Nat.cast_le.2 (card_union_le _ _)

/-- The total weight of the polymers through a cell is small, for any activities bounded by the
product of the factors. -/
theorem sum_polys_le (ρ : α ⊕ φ → ℝ) (hρ0 : ∀ v, 0 ≤ ρ v)
    (W : Finset (α ⊕ φ) → ℝ) (hW : ∀ A ∈ polys P Φ close meets, |W A| ≤ ∏ v ∈ A, ρ v)
    (hbad : ∀ u ∈ P.disjSum Φ, ∀ v ∈ P.disjSum Φ, Bad close meets u v →
      ¬ Disjoint (supp u) (supp v))
    {c : ℝ} (hc : 0 ≤ c)
    (hsum : ∀ x : X, ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ supp v),
      ρ v * Real.exp ((c + 2) * (supp v).card) ≤ 1 / 2) :
    ∀ x : X, ∑ A ∈ (polys P Φ close meets).filter (fun A ↦ x ∈ psupp supp A),
      |W A| * Real.exp ((c + 1) * (psupp supp A).card) ≤ 1 / 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : α ⊕ φ → ℝ, ∀ v, σ v = ρ v * Real.exp ((c + 1) * (supp v).card) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : α ⊕ φ → ℝ, ∀ v, y v = ρ v * Real.exp ((c + 2) * (supp v).card) :=
    ⟨_, fun _ ↦ rfl⟩
  have hσ0 : ∀ v, 0 ≤ σ v := fun v ↦ by
    rw [hσ]
    exact mul_nonneg (hρ0 v) (Real.exp_pos _).le
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by
    rw [hy]
    exact mul_nonneg (hρ0 v) (Real.exp_pos _).le
  have hy' : ∀ x : X, ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ supp v), y v ≤ 1 / 2 := by
    intro x
    rw [sum_congr rfl fun v _ ↦ hy v]
    exact hsum x
  have htree : ∀ u ∈ P.disjSum Φ, σ u * ∏ v ∈ nbr P Φ meets u ∩ P.disjSum Φ, (1 + y v) ≤ y u := by
    intro u hu
    have h₁ : ∑ v ∈ nbr P Φ meets u ∩ P.disjSum Φ, y v ≤ ((supp u).card : ℝ) := by
      have h₂ : ∀ v ∈ nbr P Φ meets u ∩ P.disjSum Φ,
          y v ≤ ∑ x ∈ supp u, if x ∈ supp v then y v else 0 := by
        intro v hv
        obtain ⟨hv₁, hv₂⟩ := mem_inter.1 hv
        obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (hbad u hu v hv₂ (bad_of_mem_nbr hv₁))
        have h₃ := single_le_sum (f := fun x ↦ if x ∈ supp v then y v else 0)
          (fun z _ ↦ by
            split_ifs
            · exact hy0 v
            · exact le_rfl) hx
        rwa [if_pos hx'] at h₃
      refine (sum_le_sum h₂).trans ?_
      rw [sum_comm]
      have h₄ : ∀ x ∈ supp u, (∑ v ∈ nbr P Φ meets u ∩ P.disjSum Φ,
          if x ∈ supp v then y v else 0) ≤ 1 := by
        intro x _
        rw [← sum_filter]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) fun v _ _ ↦ hy0 v)
          ((hy' x).trans (by norm_num))
        obtain ⟨hv₁, hv₂⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨(mem_inter.1 hv₁).2, hv₂⟩
      refine (sum_le_sum h₄).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
    have h₅ : ∏ v ∈ nbr P Φ meets u ∩ P.disjSum Φ, (1 + y v) ≤ Real.exp (supp u).card := by
      refine le_trans (prod_le_prod₀ (fun v _ ↦ add_nonneg zero_le_one (hy0 v)) fun v _ ↦ ?_)
        (le_of_eq_of_le (Real.exp_sum _ _).symm (Real.exp_le_exp.2 h₁))
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (mul_le_mul_of_nonneg_left h₅ (hσ0 u)).trans (le_of_eq ?_)
    rw [hσ, hy, mul_assoc, ← Real.exp_add]
    exact congrArg (fun t ↦ ρ u * Real.exp t) (by ring)
  -- the graph inside the universe
  obtain ⟨nb', hnb'⟩ : ∃ nb' : α ⊕ φ → Finset (α ⊕ φ),
      ∀ u, nb' u = nbr P Φ meets u ∩ P.disjSum Φ := ⟨_, fun _ ↦ rfl⟩
  have hlinked : ∀ A ⊆ P.disjSum Φ, Linked (nbr P Φ meets) A → Linked nb' A := by
    intro A hA hl B hB hB₁ hB₂
    obtain ⟨u, hu, v, hv, huv⟩ := hl B hB hB₁ hB₂
    refine ⟨u, hu, v, hv, ?_⟩
    rw [hnb']
    exact mem_inter.2 ⟨huv, hA (hB hv)⟩
  have htree' : ∀ u ∈ P.disjSum Φ, σ u * ∏ v ∈ nb' u, (1 + y v) ≤ y u := fun u hu ↦ by
    rw [hnb']
    exact htree u hu
  intro x
  have h₁ : ∀ A ∈ (polys P Φ close meets).filter (fun A ↦ x ∈ psupp supp A),
      |W A| * Real.exp ((c + 1) * (psupp supp A).card) ≤
        ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ supp v),
          if v ∈ A then ∏ w ∈ A, σ w else 0 := by
    intro A hA
    obtain ⟨hA, hx⟩ := mem_filter.1 hA
    have hsub := (mem_polys.1 hA).1
    have h₂ : |W A| * Real.exp ((c + 1) * (psupp supp A).card) ≤ ∏ w ∈ A, σ w := by
      have h₃ : ((psupp supp A).card : ℝ) ≤ ∑ w ∈ A, ((supp w).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.2 card_biUnion_le
      have h₄ : |W A| ≤ ∏ w ∈ A, ρ w := hW A hA
      have h₅ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ c + 1))
      rw [mul_sum, Real.exp_sum] at h₅
      refine (mul_le_mul h₄ h₅ (Real.exp_pos _).le (prod_nonneg fun w _ ↦ hρ0 w)).trans
        (le_of_eq ?_)
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun w _ ↦ (hσ w).symm
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 hx
    refine h₂.trans ?_
    have h₆ := single_le_sum (f := fun v ↦ if v ∈ A then ∏ w ∈ A, σ w else 0)
      (s := (P.disjSum Φ).filter (fun v ↦ x ∈ supp v)) (fun w _ ↦ by
        split_ifs
        · exact prod_nonneg fun w _ ↦ hσ0 w
        · exact le_rfl) (mem_filter.2 ⟨hsub hv, hxv⟩)
    rwa [if_pos hv] at h₆
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun v hv ↦ ?_) (hy' x)
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦
    prod_nonneg fun w _ ↦ hσ0 w)
    (sum_linked_prod_le (nb := nb') hσ0 hy0 (P.disjSum Φ) htree' (mem_filter.1 hv).1)
  obtain ⟨hA, hvA⟩ := mem_filter.1 hA
  have hA' := mem_polys.1 (mem_filter.1 hA).1
  exact mem_filter.2 ⟨mem_powerset.2 hA'.1, hvA, hlinked A hA'.1 hA'.2.2.1⟩

/-- **The expansion converges** for any activities bounded by the product of the factors. -/
theorem gas_expansion_weight (hs : ∀ G G', close G G' → close G' G) (ρ : α ⊕ φ → ℝ)
    (hρ0 : ∀ v, 0 ≤ ρ v)
    (W : Finset (α ⊕ φ) → ℝ) (hW : ∀ A ∈ polys P Φ close meets, |W A| ≤ ∏ v ∈ A, ρ v)
    (hne : ∀ v ∈ P.disjSum Φ, (supp v).Nonempty)
    (hbad : ∀ u ∈ P.disjSum Φ, ∀ v ∈ P.disjSum Φ, Bad close meets u v →
      ¬ Disjoint (supp u) (supp v))
    {c : ℝ} (hc : 0 ≤ c)
    (hsum : ∀ x : X, ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ supp v),
      ρ v * Real.exp ((c + 2) * (supp v).card) ≤ 1 / 2) :
    (∀ V ⊆ polys P Φ close meets, 0 < Z (Inc close meets) W V) ∧
      ∀ x : X, ∑ K ∈ (polys P Φ close meets).powerset.filter (fun K ↦ x ∈ csupp supp K),
        |cluster (Inc close meets) W K| * Real.exp (c * (csupp supp K).card) ≤ 1 := by
  have hpoly := sum_polys_le (P := P) (Φ := Φ) (close := close) (meets := meets) supp ρ hρ0 W hW
    hbad hc hsum
  have hθ := isWeight_csupp (α := α) (φ := φ) supp hc
  have hsingle : ∀ A : Finset (α ⊕ φ), csupp supp {A} = psupp supp A :=
    fun A ↦ singleton_biUnion
  have henl : ∀ A : Finset (α ⊕ φ),
      |W A| * Real.exp ((psupp supp A).card) *
          Real.exp (c * (csupp supp {A}).card) =
        |W A| * Real.exp ((c + 1) * (psupp supp A).card) := by
    intro A
    rw [hsingle, mul_assoc, ← Real.exp_add]
    exact congrArg (fun t ↦ |W A| * Real.exp t) (by ring)
  have hnonempty : ∀ A ∈ polys P Φ close meets, (psupp supp A).Nonempty := by
    intro A hA
    obtain ⟨v, hv⟩ := (mem_polys.1 hA).2.1
    obtain ⟨x, hx⟩ := hne v ((mem_polys.1 hA).1 hv)
    exact ⟨x, mem_biUnion.2 ⟨v, hv, hx⟩⟩
  have hex : ∀ V ⊆ polys P Φ close meets, _ := fun V hV ↦ expansion (inc := Inc close meets)
    (w := W) (inc_symm hs) hθ (fun A ↦ ((psupp supp A).card : ℝ)) V
    (fun A hA' ↦ by
      have hA := hV hA'
      rw [henl]
      obtain ⟨x, hx⟩ := hnonempty A hA
      refine le_trans ?_ (hpoly x)
      exact single_le_sum (f := fun A ↦ |W A| *
        Real.exp ((c + 1) * (psupp supp A).card))
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (mem_filter.2 ⟨hA, hx⟩))
    (fun A hA' ↦ by
      have hA := hV hA'
      rw [sum_congr rfl fun B _ ↦ by rw [henl B]]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hV) fun B _ _ ↦
        mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) ?_
      have h₁ : ∀ B ∈ (polys P Φ close meets).filter (fun B ↦ B ≠ A ∧ Inc close meets A B),
          2 * (|W B| * Real.exp ((c + 1) * (psupp supp B).card)) ≤
            ∑ x ∈ psupp supp A, if x ∈ psupp supp B then
              2 * (|W B| * Real.exp ((c + 1) * (psupp supp B).card)) else 0 := by
        intro B hB
        obtain ⟨hB, -, u, hu, v, hv, huv⟩ := mem_filter.1 hB
        obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1
          (hbad u ((mem_polys.1 hA).1 hu) v ((mem_polys.1 hB).1 hv) huv)
        have h₂ := single_le_sum (f := fun x ↦ if x ∈ psupp supp B then
            2 * (|W B| * Real.exp ((c + 1) * (psupp supp B).card)) else 0)
          (s := psupp supp A) (fun z _ ↦ by
            split_ifs
            · exact mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            · exact le_rfl) (mem_biUnion.2 ⟨u, hu, hx⟩)
        rwa [if_pos (show x ∈ psupp supp B from mem_biUnion.2 ⟨v, hv, hx'⟩)] at h₂
      refine (sum_le_sum h₁).trans ?_
      rw [sum_comm]
      have h₃ : ∀ x ∈ psupp supp A,
          (∑ B ∈ (polys P Φ close meets).filter (fun B ↦ B ≠ A ∧ Inc close meets A B),
            if x ∈ psupp supp B then
              2 * (|W B| * Real.exp ((c + 1) * (psupp supp B).card)) else 0) ≤ 1 := by
        intro x _
        rw [← sum_filter]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (t := (polys P Φ close meets).filter
          (fun B ↦ x ∈ psupp supp B)) (fun B hB ↦ ?_) fun B _ _ ↦
            mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)) ?_
        · obtain ⟨hB₁, hB₂⟩ := mem_filter.1 hB
          exact mem_filter.2 ⟨(mem_filter.1 hB₁).1, hB₂⟩
        · rw [← mul_sum]
          linarith [hpoly x]
      refine (sum_le_sum h₃).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one])
  refine ⟨fun V hV ↦ (hex V hV).1, fun x ↦ ?_⟩
  have h₁ : ∀ K ∈ (polys P Φ close meets).powerset.filter (fun K ↦ x ∈ csupp supp K),
      |cluster (Inc close meets) (W) K| * Real.exp (c * (csupp supp K).card) ≤
        ∑ A ∈ (polys P Φ close meets).filter (fun A ↦ x ∈ psupp supp A),
          if A ∈ K then |cluster (Inc close meets) (W) K| *
            Real.exp (c * (csupp supp K).card) else 0 := by
    intro K hK
    obtain ⟨hK, hx⟩ := mem_filter.1 hK
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hx
    have h₂ := single_le_sum (f := fun A ↦ if A ∈ K then
        |cluster (Inc close meets) (W) K| *
          Real.exp (c * (csupp supp K).card) else 0)
      (s := (polys P Φ close meets).filter (fun A ↦ x ∈ psupp supp A)) (fun _ _ ↦ by
        split_ifs
        · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        · exact le_rfl) (mem_filter.2 ⟨mem_powerset.1 hK hA, hxA⟩)
    rwa [if_pos hA] at h₂
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  have h₃ : ∀ A ∈ (polys P Φ close meets).filter (fun A ↦ x ∈ psupp supp A),
      (∑ K ∈ (polys P Φ close meets).powerset.filter (fun K ↦ x ∈ csupp supp K),
        if A ∈ K then |cluster (Inc close meets) (W) K| *
          Real.exp (c * (csupp supp K).card) else 0) ≤
        2 * (|W A| * Real.exp ((c + 1) * (psupp supp A).card)) := by
    intro A hA
    have h₄ := (hex _ Subset.rfl).2 A (mem_filter.1 hA).1
    rw [henl] at h₄
    rw [← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun K hK ↦ ?_) fun K _ _ ↦
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) h₄
    obtain ⟨hK, hAK⟩ := mem_filter.1 hK
    exact mem_filter.2 ⟨(mem_filter.1 hK).1, hAK⟩
  refine (sum_le_sum h₃).trans ?_
  rw [← mul_sum]
  linarith [hpoly x]

/-- **The expansion converges**, if the particles and feet that contain a cell have a small total
weight.  `ρ` bounds the factors. -/
theorem gas_expansion (hs : ∀ G G', close G G' → close G' G) (a : α → ℝ)
    (h : φ → Finset α → ℝ) (ρ : α ⊕ φ → ℝ) (hρ0 : ∀ v, 0 ≤ ρ v)
    (hρ : ∀ A ∈ polys P Φ close meets, ∀ v ∈ A, |vw meets a h A v| ≤ ρ v)
    (hne : ∀ v ∈ P.disjSum Φ, (supp v).Nonempty)
    (hbad : ∀ u ∈ P.disjSum Φ, ∀ v ∈ P.disjSum Φ, Bad close meets u v →
      ¬ Disjoint (supp u) (supp v))
    {c : ℝ} (hc : 0 ≤ c)
    (hsum : ∀ x : X, ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ supp v),
      ρ v * Real.exp ((c + 2) * (supp v).card) ≤ 1 / 2) :
    (∀ W ⊆ polys P Φ close meets, 0 < Z (Inc close meets) (wgt meets a h) W) ∧
      ∀ x : X, ∑ K ∈ (polys P Φ close meets).powerset.filter (fun K ↦ x ∈ csupp supp K),
        |cluster (Inc close meets) (wgt meets a h) K| * Real.exp (c * (csupp supp K).card) ≤ 1 := by
  refine gas_expansion_weight supp hs ρ hρ0 (wgt meets a h) (fun A hA ↦ ?_) hne hbad hc hsum
  unfold wgt
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun w hw ↦ hρ A hA w hw

end Interaction

end PolymerGas
