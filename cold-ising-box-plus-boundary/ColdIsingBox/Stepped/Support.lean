/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaSum

/-!
# `Θ_R` lives on connected sets

Lemma L2 of `DESIGN-P7.md`: `Theta g Q H M β b₀ S R = 0` unless `R` is nonempty and connected.
The groups that may occur have connected fat sets, the polymers are connected, and so are the
cells of a cluster whose term is not zero.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site)
open ColdIsing.Frame (IsAllowed)

variable {k H L M Rm : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ}

/-- A union of connected sets, no part of which is apart from the rest, is connected. -/
theorem footLinked_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset (Site k))
    (h₁ : ∀ i ∈ s, FootLinked (f i))
    (h₂ : ∀ B ⊆ s, B.Nonempty → (s \ B).Nonempty → ∃ a ∈ s \ B, ∃ b ∈ B, ¬ Disjoint (f a) (f b)) :
    FootLinked (s.biUnion f) := by
  have hsymm : ∀ u v : Site k, v ∈ Groups.cube u 1 → u ∈ Groups.cube v 1 := by
    intro u v h
    rw [Groups.mem_cube, Groups.gap_comm]
    exact Groups.mem_cube.1 h
  unfold FootLinked
  rw [LinkedSets.linked_iff hsymm]
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
  obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
  have inside : ∀ i ∈ s, ∀ a ∈ f i, ∀ b ∈ f i,
      Relation.ReflTransGen (fun u v ↦ v ∈ s.biUnion f ∧ v ∈ Groups.cube u 1) a b := by
    intro i hi a ha b hb
    have h := (LinkedSets.linked_iff hsymm _).1 (h₁ i hi) a ha b hb
    clear hb
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨mem_biUnion.2 ⟨i, hi, h.1⟩, h.2⟩
  by_contra hc
  set B := s.filter fun j ↦ ∀ z ∈ f j,
    Relation.ReflTransGen (fun u v ↦ v ∈ s.biUnion f ∧ v ∈ Groups.cube u 1) x z with hB
  have hiB : i ∈ B := mem_filter.2 ⟨hi, fun z hz ↦ inside i hi x hxi z hz⟩
  have hjB : j ∈ s \ B := mem_sdiff.2 ⟨hj, fun h ↦ hc ((mem_filter.1 h).2 y hyj)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h₂ B (filter_subset _ _) ⟨i, hiB⟩ ⟨j, hjB⟩
  obtain ⟨z, hza, hzb⟩ := not_disjoint_iff.1 hab
  have haS := (mem_sdiff.1 ha).1
  exact (mem_sdiff.1 ha).2 (mem_filter.2 ⟨haS, fun w hw ↦
    ((mem_filter.1 hb).2 z hzb).trans (inside a haS z hza w hw)⟩)

/-- The fat set of an allowed group is connected. -/
theorem footLinked_fat (hk : 2 ≤ k) {G : Finset (Cell k → Col)} (hG : IsAllowed Q M G) :
    FootLinked (Groups.fat Groups.plaqs (Groups.root k) Groups.support G) := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData (k := k) hk
  exact Groups.linked_fat (fun b hb ↦ hd.mem_S b (allowed_walls hG b hb))
    (fun b hb ↦ hd.connected b (allowed_walls hG b hb)) hG.std

/-- **The cells of a cluster with a nonzero term are connected.** -/
theorem footLinked_csupp (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hpos : ∀ W ⊆ polyC g Q H M b₀ S, 0 < Z (Inc Close Meets) (wC H Q β b₀ S) W)
    {K : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k)))}
    (hK : K ⊆ polyC g Q H M b₀ S) (h0 : cluster (Inc Close Meets) (wC H Q β b₀ S) K ≠ 0) :
    (csupp suppC K).Nonempty ∧ FootLinked (csupp suppC K) := by
  have hP : ∀ G ∈ pool g Q H M b₀ S, IsAllowed Q M G := fun G hG ↦ allowed_of_pool hk h hG
  have hΦ : ∀ F ∈ Phi Q H, F.Nonempty ∧ FootLinked F := fun F hF ↦ (mem_filter.1 hF).2
  have hne := suppC_nonempty (M := M) (Q := Q) hk _ _ hP fun F hF ↦ (hΦ F hF).1
  have hmeet := suppC_meet (M := M) (Q := Q) hk _ _ hP fun F hF ↦ (hΦ F hF).1
  have meet : ∀ A ∈ polyC g Q H M b₀ S, ∀ A' ∈ polyC g Q H M b₀ S, ∀ u ∈ A, ∀ v ∈ A',
      Bad Close Meets u v → ¬ Disjoint (psupp suppC A) (psupp suppC A') := by
    intro A hA A' hA' u hu v hv hb hd
    exact hmeet u ((mem_polys.1 hA).1 hu) v ((mem_polys.1 hA').1 hv) hb
      (hd.mono (subset_biUnion_of_mem suppC hu) (subset_biUnion_of_mem suppC hv))
  have poly : ∀ A ∈ polyC g Q H M b₀ S, FootLinked (psupp suppC A) := by
    intro A hA
    obtain ⟨hsub, -, hl, -⟩ := mem_polys.1 hA
    refine footLinked_biUnion A suppC (fun v hv ↦ ?_) fun B hB hB₁ hB₂ ↦ ?_
    · cases v with
      | inl G => exact footLinked_fat hk (hP G (inl_mem_disjSum.1 (hsub hv)))
      | inr F => exact (hΦ F (inr_mem_disjSum.1 (hsub hv))).2
    · obtain ⟨a, ha, b, hb, hab⟩ := hl B hB hB₁ hB₂
      exact ⟨a, ha, b, hb, hmeet a (hsub (mem_sdiff.1 ha).1) b (hsub (hB hb))
        (bad_of_mem_nbr hab)⟩
  have Kne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro e
    apply h0
    have h₁ := sum_cluster (Inc Close Meets) (wC H Q β b₀ S)
      (∅ : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k))))
    rw [powerset_empty, sum_singleton] at h₁
    have h₂ : Z (Inc Close Meets) (wC H Q β b₀ S)
        (∅ : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k)))) = 1 := by
      unfold Z wt
      rw [powerset_empty, sum_singleton]
      split_ifs with hc
      · exact prod_empty
      · exact absurd (fun p hp ↦ absurd hp (notMem_empty p)) hc
    rw [e, h₁, h₂, Real.log_one]
  refine ⟨?_, footLinked_biUnion K (psupp suppC) (fun A hA ↦ poly A (hK hA))
    fun B hB hB₁ hB₂ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := Kne
    obtain ⟨hsub, ⟨v, hv⟩, -⟩ := mem_polys.1 (hK hA)
    obtain ⟨y, hy⟩ := hne v (hsub hv)
    exact ⟨y, mem_biUnion.2 ⟨A, hA, mem_biUnion.2 ⟨v, hv, hy⟩⟩⟩
  · by_contra hcon
    apply h0
    have e : (K \ B) ∪ B = K := sdiff_union_of_subset hB
    have := cluster_eq_zero (inc := Inc Close Meets) (w := wC H Q β b₀ S)
      (inc_symm close_symm) (A := K \ B) (B := B) hB₂ hB₁ sdiff_disjoint
      (fun p hp q hq ⟨u, hu, v, hv, huv⟩ ↦ hcon ⟨p, hp, q, hq,
        meet p (hK (mem_sdiff.1 hp).1) q (hK (hB hq)) u hu v hv huv⟩)
      (fun X hX ↦ hpos X (hX.trans (by rw [e]; exact hK)))
    rwa [e] at this

/-- The clusters with the cells `R` vanish unless `R` is nonempty and connected. -/
theorem clC_eq_zero (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hpos : ∀ W ⊆ polyC g Q H M b₀ S, 0 < Z (Inc Close Meets) (wC H Q β b₀ S) W)
    {R : Finset (Site k)} (hR : ¬(R.Nonempty ∧ FootLinked R)) :
    clC g Q H M β b₀ S R = 0 := by
  refine sum_eq_zero fun K hK ↦ ?_
  obtain ⟨hK, e⟩ := mem_filter.1 hK
  by_contra h0
  have := footLinked_csupp hk h hpos (mem_powerset.1 hK) h0
  rw [e] at this
  exact hR this

/-- **L2, the support of `Θ`.** -/
theorem theta_support (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S → ∀ R : Finset (Site k),
      Theta g Q H M β b₀ S R ≠ 0 → R.Nonempty ∧ FootLinked R := by
  obtain ⟨β₀, -, hgas⟩ := exists_gas (k := k) hk (c := 0) le_rfl
  refine ⟨β₀, fun β hβ g Q H L M Rm b₀ S h R h0 ↦ ?_⟩
  by_contra hR
  apply h0
  have h₁ : ownC Q H β b₀ S R = 0 := by
    unfold ownC
    rw [if_neg]
    exact fun hmem ↦ hR (mem_filter.1 hmem).2
  unfold Theta
  rw [h₁, clC_eq_zero hk h (hgas β hβ g Q H L M Rm b₀ S h).1 hR,
    clC_eq_zero hk (flat_env hk h) (hgas β hβ _ Q H L M 1 _ _ (flat_env hk h)).1 hR, add_zero,
    sub_self]

end ColdIsing.Stepped
