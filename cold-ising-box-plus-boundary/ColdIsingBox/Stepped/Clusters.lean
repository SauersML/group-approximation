/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Energy

/-!
# The clusters around a stepped interface, when a standard group is removed

A *standard group* is a group of walls that does not contain the base.  The other group, which
holds the base, is the special one.

* `groups_sdiff`: removing a standard group leaves the other standard groups as they are.
* `shifted_removeW`, `stays_removeW`: away from the group the interface is shifted, and small
  clusters stay in the long cylinder.
* `exists_one_group`, `exists_two_groups`: the pull of a standard group, or of two, on all
  plaquettes of the interface, those of the special group included.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site Bond bd spins contours NoBubble Escapes)
open Compare (visible)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder InSlab)

variable {k : ℕ} {g : Cell k → ℤ} {U : Finset (Site (k + 1))}
  {G G' : Finset (Cell k → Col)}

/-! ## 1. Standard groups -/

open scoped Classical in
/-- The groups of walls that do not contain the base. -/
noncomputable def stdGroups (g : Cell k → ℤ) (U : Finset (Site (k + 1))) :
    Finset (Finset (Cell k → Col)) :=
  (walls g U).powerset.filter fun G ↦
    Groups.IsGroup Groups.plaqs (Groups.root k) (insert (baseWall g U) (walls g U)) G

theorem mem_stdGroups (hk : 2 ≤ k) (hg : Tame g) :
    G ∈ stdGroups g U ↔ baseWall g U ∉ G ∧
      Groups.IsGroup Groups.plaqs (Groups.root k) (insert (baseWall g U) (walls g U)) G := by
  classical
  have h₀ := notMem_base (facts_of_two_le hk) (isFamily_walls hk hg U)
  unfold stdGroups
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun hG ↦ ⟨fun h hb ↦ h₀ (h hb), fun h b hb ↦ ?_⟩
  rcases Finset.mem_insert.1 (hG.subset hb) with e | hb'
  · exact (h (by rw [← e]; exact hb)).elim
  · exact hb'

theorem stdGroups_subset (hG : G ∈ stdGroups g U) : G ⊆ walls g U := by
  classical
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1

theorem isGroup_of_std (hG : G ∈ stdGroups g U) :
    Groups.IsGroup Groups.plaqs (Groups.root k) (insert (baseWall g U) (walls g U)) G := by
  classical
  exact (Finset.mem_filter.1 hG).2

/-- Removing one class of walls leaves the other classes as they are. -/
theorem isGroup_sdiff {ι : Type*} [DecidableEq ι] {n : ι → Cell k → ℕ} {r : ℕ → ℝ}
    {B G H : Finset ι} (hr : ∀ m, 1 ≤ m → 1 ≤ r m) (hG : Groups.IsGroup n r B G)
    (hH : Groups.IsGroup n r B H) (hne : H ≠ G) : Groups.IsGroup n r (B \ G) H := by
  have hnot : ∀ c ∈ H, c ∉ G := fun c hc hcG ↦ hne (hH.eq_of_mem hG hc hcG)
  have hload : ∀ c ∈ B, c ∉ G → ∀ u, n c u ≠ 0 → Groups.load n (B \ G) u = Groups.load n B u := by
    intro c hc hcG u hu
    refine Finset.sum_subset Finset.sdiff_subset fun b hb hb' ↦ ?_
    have hbG : b ∈ G := by
      by_contra h
      exact hb' (Finset.mem_sdiff.2 ⟨hb, h⟩)
    by_contra h
    exact hu (hG.eq_zero hr hbG h hc hcG)
  have hlink : ∀ c d, Groups.Link n r (B \ G) c d ↔
      Groups.Link n r B c d ∧ c ∉ G ∧ d ∉ G := by
    intro c d
    constructor
    · rintro ⟨hc, hd, u, u', hu, hu', h⟩
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_sdiff.1 hc
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_sdiff.1 hd
      rw [hload c hc₁ hc₂ u hu, hload d hd₁ hd₂ u' hu'] at h
      exact ⟨⟨hc₁, hd₁, u, u', hu, hu', h⟩, hc₂, hd₂⟩
    · rintro ⟨⟨hc, hd, u, u', hu, hu', h⟩, hc₂, hd₂⟩
      rw [← hload c hc hc₂ u hu, ← hload d hd hd₂ u' hu'] at h
      exact ⟨Finset.mem_sdiff.2 ⟨hc, hc₂⟩, Finset.mem_sdiff.2 ⟨hd, hd₂⟩, u, u', hu, hu', h⟩
  obtain ⟨b, hb⟩ := hH.nonempty
  refine ⟨b, Finset.mem_sdiff.2 ⟨hH.subset hb, hnot b hb⟩, fun c ↦ ?_⟩
  rw [hH.mem_iff hb c]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hbc hcd ih =>
      have hcH : c ∈ H := (hH.mem_iff hb c).2 hbc
      have hdH : d ∈ H := (hH.mem_iff hb d).2 (hbc.tail hcd)
      exact ih.tail ((hlink c d).2 ⟨hcd, hnot c hcH, hnot d hdH⟩)
  · intro h
    exact Groups.gen_mono h fun c d hcd ↦ ((hlink c d).1 hcd).1

theorem insert_sdiff_base (hk : 2 ≤ k) (hg : Tame g) (hG : baseWall g U ∉ G) :
    insert (baseWall g U) (walls g U) \ G =
      insert (baseWall g (removeW g U G)) (walls g (removeW g U G)) := by
  rw [base_remove hk hg, walls_remove hk hg, Finset.insert_sdiff_of_notMem _ hG]

/-- **Removing a standard group leaves the other standard groups as they are.** -/
theorem mem_stdGroups_remove (hk : 2 ≤ k) (hg : Tame g) (hG : G ∈ stdGroups g U)
    (hG' : G' ∈ stdGroups g U) (hne : G' ≠ G) : G' ∈ stdGroups g (removeW g U G) := by
  classical
  have h₁ := (mem_stdGroups hk hg).1 hG
  have h₂ := (mem_stdGroups hk hg).1 hG'
  refine (mem_stdGroups hk hg).2 ⟨?_, ?_⟩
  · rw [base_remove hk hg]
    exact h₂.1
  · rw [← insert_sdiff_base hk hg h₁.1]
    exact isGroup_sdiff (Groups.one_le_root hk) h₁.2 h₂.2 hne

theorem removeW_removeW (hk : 2 ≤ k) (hg : Tame g) (A B : Finset (Cell k → Col)) :
    removeW g (removeW g U A) B = removeW g U (A ∪ B) := by
  have e : (walls g U \ A) \ B = walls g U \ (A ∪ B) := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  change sitesOf g (compose (baseWall g (removeW g U A)) (walls g (removeW g U A) \ B)) =
    sitesOf g (compose (baseWall g U) (walls g U \ (A ∪ B)))
  rw [base_remove hk hg, walls_remove hk hg, e]

/-- If the walls in `G` are all regular at a cell, the composition there is the one without them,
shifted by their heights. -/
theorem compose_of_regular_part (P : Facts k) {b₀ : Cell k → Col} {F : Finset (Cell k → Col)}
    (hF : IsFamily g b₀ F) (hG : G ⊆ F) {x : Cell k} (h : ∀ b ∈ G, Regular (b x)) :
    compose b₀ F x = shift (∑ b ∈ G, height (b x)) (compose b₀ (F \ G) x) := by
  have h₀ : b₀ ∉ G := fun hb ↦ notMem_base P hF (hG hb)
  have hF' : IsFamily g b₀ (F \ G) := isFamily_subset hF Finset.sdiff_subset
  have he : insert b₀ (F \ G) = insert b₀ F \ G := (Finset.insert_sdiff_of_notMem _ h₀).symm
  have hsub : G ⊆ insert b₀ F := hG.trans (Finset.subset_insert _ _)
  by_cases hc : ∃ c ∈ insert b₀ (F \ G), ¬ Regular (c x)
  · obtain ⟨c, hc, hreg⟩ := hc
    have hcF : c ∈ insert b₀ F := by
      rw [he] at hc
      exact (Finset.mem_sdiff.1 hc).1
    have hcG : c ∉ G := fun hcG ↦ hreg (h c hcG)
    rw [compose_near_bad P hF hcF (near_of_irregular P hreg),
      compose_near_bad P hF' hc (near_of_irregular P hreg), shift_shift]
    have hsum : ∑ b ∈ (insert b₀ F).erase c, height (b x) =
        ∑ b ∈ (insert b₀ (F \ G)).erase c, height (b x) + ∑ b ∈ G, height (b x) := by
      have h₁ : (insert b₀ (F \ G)).erase c = (insert b₀ F).erase c \ G := by
        rw [he]
        ext b
        simp only [Finset.mem_erase, Finset.mem_sdiff, and_assoc]
      rw [h₁]
      exact (Finset.sum_sdiff fun b hb ↦ Finset.mem_erase.2
        ⟨fun e ↦ hcG (by rw [← e]; exact hb), hsub hb⟩).symm
    rw [hsum]
  · have hr : ∀ b ∈ insert b₀ (F \ G), Regular (b x) := fun b hb ↦ by
      by_contra hn
      exact hc ⟨b, hb, hn⟩
    have hr' : ∀ b ∈ insert b₀ F, Regular (b x) := by
      intro b hb
      by_cases hbG : b ∈ G
      · exact h b hbG
      · refine hr b ?_
        rw [he]
        exact Finset.mem_sdiff.2 ⟨hb, hbG⟩
    rw [compose_of_regular hr', compose_of_regular hr, P.shift_flat, he, Finset.sum_sdiff hsub]

/-! ## 2. The shift -/

/-- **Removing standard walls shifts the interface vertically**, at each cell that is not near
them. -/
theorem shifted_removeW (hk : 2 ≤ k) (hg : Tame g) (hG : G ⊆ walls g U) :
    Compare.Shifted (↑(fat G) : Set (Site k)) (fun v ↦ height (Groups.conf G v))
      (spins (ground g) (removeW g U G)) (spins (ground g) U) := by
  have P : Facts k := facts_of_two_le hk
  have hF := isFamily_walls hk hg U
  have hsep := separate_walls hk hg U
  have hsepG := hsep.subset hG
  have hnear : ∀ v, v ∉ cells G → ∀ b ∈ G, v ∉ near (bad b) := by
    intro v hv b hb h
    refine hv ?_
    unfold cells
    exact Finset.mem_biUnion.2 ⟨b, hb, (Groups.mem_support (hsep.1 b (hG hb)).config).2 h⟩
  have key : ∀ u, u ∉ fat G → ∀ v : Site k, (∀ j, |v j - u j| ≤ 1) →
      Groups.conf G v = Groups.conf G u := by
    intro u hu v hv
    -- a common vertex of the two cells
    obtain ⟨w, hw⟩ : ∃ w : Site k, ∀ j, w j = max (v j) (u j) := ⟨_, fun _ ↦ rfl⟩
    have hwv : w ∈ (Piece.cell v).verts := fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      have h₃ : v j ≤ w j ∧ w j ≤ v j + 1 := by omega
      exact h₃
    have hwu : w ∈ (Piece.cell u).verts := fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      have h₃ : u j ≤ w j ∧ w j ≤ u j + 1 := by omega
      exact h₃
    have hww : w ∈ (Piece.cell w).verts := fun j ↦ ⟨le_rfl, by omega⟩
    have hwG : w ∉ cells G := notMem_cells hu fun j ↦ by
      have h₁ := hw j
      have h₂ := abs_le.1 (hv j)
      rw [abs_le]
      omega
    refine compose_congr P hsepG.isFamily fun b hb ↦ ?_
    rcases Finset.mem_insert.1 hb with e | hb
    · subst e
      rfl
    · exact (eq_of_common_vertex (fun h ↦ hnear w hwG b hb ⟨w, h, hww⟩) hwv hwu).2
  constructor
  · intro u hu v hv
    exact congrArg height (key u (fun h ↦ hu (Finset.mem_coe.2 h)) v hv)
  · intro u hu x hx
    have hu' : u ∉ fat G := fun h ↦ hu (Finset.mem_coe.2 h)
    have hx' : ∀ j, |(Fin.tail x : Site k) j - u j| ≤ 1 := hx
    have hreg : ∀ b ∈ G, Regular (b (Fin.tail x)) := fun b hb ↦
      Groups.regular_of_notMem P (hnear _ (notMem_cells hu' hx') b hb)
    have h₁ := compose_of_regular_part P hF hG hreg
    have h₂ := (Groups.outside_group P hsepG (Finset.Subset.refl G)
      fun b hb ↦ hnear _ (notMem_cells hu' hx') b hb).1
    have hsum : height (Groups.conf G (Fin.tail x)) = ∑ b ∈ G, height (b (Fin.tail x)) := by
      have h : Groups.conf G (Fin.tail x) = flat (∑ b ∈ G, height (b (Fin.tail x))) :=
        Groups.conf_of_regular P hsepG hreg
      rw [h, height_flat]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = height (Groups.conf G u) := ⟨_, rfl⟩
    have ht' : ∑ b ∈ G, height (b (Fin.tail x)) = t := by
      rw [← hsum, key u hu' _ hx', ← ht]
    rw [ht', cols_eq_compose hk hg, ← cols_remove hk hg] at h₁
    have h₃ : Fin.tail (x + (Pi.single 0 t : Site (k + 1))) = Fin.tail x := Compare.tail_vert x t
    have h₄ : (x + (Pi.single 0 t : Site (k + 1))) 0 = x 0 + t := by
      rw [Pi.add_apply, Pi.single_eq_same]
    have h₅ : cols g U (Fin.tail (x + (Pi.single 0 t : Site (k + 1))))
        ((x + (Pi.single 0 t : Site (k + 1))) 0) =
          cols g (removeW g U G) (Fin.tail x) (x 0) := by
      rw [h₃, h₄, h₁]
      change cols g (removeW g U G) (Fin.tail x) (x 0 + t - t) = _
      rw [add_sub_cancel_right]
    change spins (ground g) U (x + (Pi.single 0 (height (Groups.conf G u)) : Site (k + 1))) =
      spins (ground g) (removeW g U G) x
    rw [← ht, ← spinsOf_cols, ← spinsOf_cols]
    exact congrArg (fun z : ℤ ↦ (z : ZMod 2)) h₅

/-! ## 3. Small clusters stay in the cylinder -/

/-- If the changed sites are within `R` of the level, the plaquettes are within `R + 1`. -/
theorem bd_low (h01 : ∀ x, g x = 0 ∨ g x = 1) {R : ℤ} (hR : 0 ≤ R)
    (hU : ∀ y ∈ U, -R ≤ y 0 ∧ y 0 + 1 ≤ R) {b : Bond (k + 1)}
    (hb : bd (spins (ground g) U) b ≠ 0) : -(R + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ R + 1 := by
  by_contra hcon
  have h₁ := ColdIsing.TrueLaw.single_bounds b.2 (0 : Fin (k + 1))
  have h₂ : (b.1 + (Pi.single b.2 1 : Site (k + 1))) 0 =
      b.1 0 + (Pi.single b.2 1 : Site (k + 1)) 0 := rfl
  have h₃ : b.1 ∉ U := fun h ↦ by
    have h' := hU _ h
    omega
  have h₄ : b.1 + (Pi.single b.2 1 : Site (k + 1)) ∉ U := fun h ↦ by
    have h' := hU _ h
    omega
  have hout : ∀ y : Site (k + 1), y ∉ U → spins (ground g) U y =
      ((flat (g (Fin.tail y)) (y 0) : ℤ) : ZMod 2) := by
    intro y hy
    unfold spins
    rw [Contours.ind_of_notMem hy, add_zero]
    rfl
  have h₅ : bd (spins (ground g) U) b = spins (ground g) U b.1 +
      spins (ground g) U (b.1 + (Pi.single b.2 1 : Site (k + 1))) := rfl
  rw [h₅, hout _ h₃, hout _ h₄] at hb
  have hg₁ := h01 (Fin.tail b.1)
  have hg₂ := h01 (Fin.tail (b.1 + (Pi.single b.2 1 : Site (k + 1))))
  by_cases h₀ : b.1 0 + 1 ≤ -1
  · rw [flat_of_lt (by omega), flat_of_lt (by omega)] at hb
    exact hb (by decide)
  · rw [flat_of_le (by omega), flat_of_le (by omega), Int.cast_zero, add_zero] at hb
    exact hb rfl

/-! ## 4. The pull of standard groups -/

/-- What a wall adds over the cell `v` and its faces; the wall may be infinite. -/
theorem sum_over_le_column (P : Facts k) {b : Cell k → Col} (hb : ∀ x, IsColumn (b x))
    (v : Cell k) :
    ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p) ≤ (Groups.plaqs b v : ℤ) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Piece k), Q = (pieces v).filter fun p ↦ p ∈ bad b := ⟨_, rfl⟩
  have h₁ : ∀ p ∈ pieces v,
      ((platesOver b p : ℤ) - flatCount p) ≤ if p ∈ bad b then (platesOver b p : ℤ) else 0 := by
    intro p _
    split_ifs with h
    · linarith [flatCount_nonneg p]
    · rw [over_of_notMem h, sub_self]
  have h₂ := ncard_eq_sum_over hb Q
  have h₃ : {q ∈ surface b | q.under ∈ Q}.ncard ≤ Groups.plaqs b v := by
    refine Set.ncard_le_ncard (fun q hq ↦ ?_) (finite_plaqs hb v)
    have hq' : q.under ∈ Q := hq.2
    rw [hQ] at hq'
    have hq'' := Finset.mem_filter.1 hq'
    exact ⟨hq.1, hq''.2, near_pieces P hq''.1⟩
  calc ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p)
      ≤ ∑ p ∈ pieces v, (if p ∈ bad b then (platesOver b p : ℤ) else 0) := Finset.sum_le_sum h₁
    _ = ∑ p ∈ Q, (platesOver b p : ℤ) := by rw [hQ, Finset.sum_filter]
    _ = ((∑ p ∈ Q, platesOver b p : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ ≤ (Groups.plaqs b v : ℤ) := by
        rw [← h₂]
        exact Nat.cast_le.2 h₃

variable {b₀ : Cell k → Col} {F F' : Finset (Cell k → Col)} {Λ : Finset (Site (k + 1))}

open scoped Classical in
/-- **The plaquettes over one cell**: one, and those of the walls, the base included. -/
theorem card_visible_family (hk : 2 ≤ k) (hF : IsFamily g b₀ F) (v : Site k) :
    (((visible Λ (Columns.spinsOf (compose b₀ F))).filter fun b ↦ Fin.tail b.1 = v).card : ℤ) ≤
      1 + (Groups.load Groups.plaqs (insert b₀ F) v : ℤ) := by
  classical
  have P : Facts k := facts_of_two_le hk
  have hconf : IsConfig g (compose b₀ F) := isConfig_compose P hF
  have h01 : ∀ x z, compose b₀ F x z = 0 ∨ compose b₀ F x z = 1 := fun x ↦
    (hconf.column x).zero_or_one
  have h₁ : ((visible Λ (Columns.spinsOf (compose b₀ F))).filter fun b ↦ Fin.tail b.1 = v).card ≤
      {q ∈ surface (compose b₀ F) | q.under ∈ pieces v}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Columns.plaq (fun b hb ↦ ?_) (fun b _ c _ e ↦ ?_) ?_
    · have hb₁ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      have hb₂ := (Finset.mem_filter.1 hb₁.1).2
      have hb₃ := under_plaq b
      rw [hb₁.2] at hb₃
      exact ⟨(Columns.mem_surface_iff h01 b).2 hb₂, hb₃⟩
    · have h := congrArg Columns.bond e
      rwa [Columns.bond_plaq, Columns.bond_plaq] at h
    · exact ((pieces v).finite_toSet.biUnion fun p _ ↦ finite_fiber hconf.column p).subset
        fun q hq ↦ Set.mem_biUnion (Finset.mem_coe.2 hq.2) ⟨hq.1, rfl⟩
  have h₂ : ({q ∈ surface (compose b₀ F) | q.under ∈ pieces v}.ncard : ℤ) =
      ∑ p ∈ pieces v, (platesOver (compose b₀ F) p : ℤ) := by
    rw [ncard_eq_sum_over hconf.column (pieces v), Nat.cast_sum]
  have h₃ : ∀ p, (platesOver (compose b₀ F) p : ℤ) =
      flatCount p + ∑ b ∈ insert b₀ F, ((platesOver b p : ℤ) - flatCount p) := by
    intro p
    have h := over_compose P hF p
    linarith
  calc (((visible Λ (Columns.spinsOf (compose b₀ F))).filter fun b ↦ Fin.tail b.1 = v).card : ℤ)
      ≤ ({q ∈ surface (compose b₀ F) | q.under ∈ pieces v}.ncard : ℤ) := Nat.cast_le.2 h₁
    _ = ∑ p ∈ pieces v, (flatCount p + ∑ b ∈ insert b₀ F, ((platesOver b p : ℤ) - flatCount p)) := by
        rw [h₂]
        exact Finset.sum_congr rfl fun p _ ↦ h₃ p
    _ = 1 + ∑ b ∈ insert b₀ F, ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p) := by
        rw [Finset.sum_add_distrib, sum_flatCount]
        exact congrArg (fun r : ℤ ↦ 1 + r) Finset.sum_comm
    _ ≤ 1 + ∑ b ∈ insert b₀ F, (Groups.plaqs b v : ℤ) :=
        add_le_add le_rfl (Finset.sum_le_sum fun b hb ↦
          sum_over_le_column P (column_of_mem hF hb) v)
    _ = 1 + (Groups.load Groups.plaqs (insert b₀ F) v : ℤ) := by
        rw [Groups.load, Nat.cast_sum]

/-- A sum over the plaquettes of an interface, some of whose standard walls may have been removed,
as a sum over cells. -/
theorem sum_visible_family (hk : 2 ≤ k) (hF : IsFamily g b₀ F) (hF' : F' ⊆ F) {E : Site k → ℝ}
    (hE : ∀ v, 0 ≤ E v) :
    ∑ b ∈ visible Λ (Columns.spinsOf (compose b₀ F')), E (Fin.tail b.1) ≤
      ∑ v ∈ (visible Λ (Columns.spinsOf (compose b₀ F'))).image (fun b ↦ Fin.tail b.1),
        (1 + (Groups.load Groups.plaqs (insert b₀ F) v : ℝ)) * E v := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = visible Λ (Columns.spinsOf (compose b₀ F')) := ⟨_, rfl⟩
  have h₁ : ∀ v : Site k, ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℝ) ≤
      1 + (Groups.load Groups.plaqs (insert b₀ F) v : ℝ) := by
    intro v
    have h₂ : ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℤ) ≤
        1 + (Groups.load Groups.plaqs (insert b₀ F') v : ℤ) := by
      rw [hT]
      exact card_visible_family hk (isFamily_subset hF hF') v
    have h₃ : Groups.load Groups.plaqs (insert b₀ F') v ≤
        Groups.load Groups.plaqs (insert b₀ F) v :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset_insert b₀ hF')
    have h₄ : (T.filter fun b ↦ Fin.tail b.1 = v).card ≤
        1 + Groups.load Groups.plaqs (insert b₀ F) v := by omega
    exact_mod_cast h₄
  have hmaps : ∀ b ∈ T, (Fin.tail b.1 : Site k) ∈
      T.image (fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k)) := fun b hb ↦
    Finset.mem_image_of_mem (fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k)) hb
  rw [← hT]
  calc ∑ b ∈ T, E (Fin.tail b.1)
      = ∑ v ∈ T.image (fun b ↦ Fin.tail b.1), ∑ b ∈ T with Fin.tail b.1 = v, E (Fin.tail b.1) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k))
          hmaps fun b ↦ E (Fin.tail b.1)).symm
    _ ≤ ∑ v ∈ T.image (fun b ↦ Fin.tail b.1),
          (1 + (Groups.load Groups.plaqs (insert b₀ F) v : ℝ)) * E v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h₂ : ∑ b ∈ T with Fin.tail b.1 = v, E (Fin.tail b.1) =
            ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℝ) * E v := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun b hb ↦ congrArg E (Finset.mem_filter.1 hb).2
        rw [h₂]
        exact mul_le_mul_of_nonneg_right (h₁ v) (hE v)

/-- **One standard group** and all plaquettes of the interface, each with the pull of the group.
The walls in `F` that are not in `F'` have been removed. -/
theorem exists_one_group (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 2 ≤ α →
    ∀ (g : Cell k → ℤ) (b₀ : Cell k → Col) (F F' G : Finset (Cell k → Col))
      (Λ : Finset (Site (k + 1))), IsFamily g b₀ F → F' ⊆ F → G ⊆ F →
      Groups.IsGroup Groups.plaqs (Groups.root k) (insert b₀ F) G →
        ∑ b ∈ visible Λ (Columns.spinsOf (compose b₀ F')), pull α (cells G) (Fin.tail b.1) ≤
          C * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  obtain ⟨A, hA₀, hA, -⟩ := Typical.exists_sum_exp_neg_dist_le k
  refine ⟨(2 + (k.factorial : ℝ)) * A * (3 / 2 * 3 ^ k), by positivity,
    fun α hα g b₀ F F' G Λ hF hF' hGF hG ↦ ?_⟩
  have hconf : ∀ b ∈ G, IsConfig 0 b := fun b hb ↦ (hF.standard b (hGF hb)).config
  have hcard : ((cells G).card : ℝ) ≤ 3 / 2 * 3 ^ k * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
    refine le_trans ?_ (sum_load_le hconf (cells G))
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun v hv ↦
      Nat.cast_le.2 (Nat.one_le_iff_ne_zero.2 ((mem_cells hconf).1 hv))
  have h₁ := sum_visible_family (Λ := Λ) hk hF hF' (E := pull α (cells G))
    fun v ↦ pull_nonneg α _ v
  have h₂ := sum_pull_le hA hα (M := Groups.load Groups.plaqs (insert b₀ F))
    (m := Groups.load Groups.plaqs G)
    (fun u hu v ↦ load_le_own hk hG ((mem_cells hconf).1 hu) v) hcard
    (fun V ↦ sum_load_le hconf V)
    ((visible Λ (Columns.spinsOf (compose b₀ F'))).image fun b ↦ Fin.tail b.1)
  refine (h₁.trans h₂).trans (le_of_eq ?_)
  ring

/-- **Two standard groups** and all plaquettes of the interface. -/
theorem exists_two_groups (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 4 ≤ α →
    ∀ (g : Cell k → ℤ) (b₀ : Cell k → Col) (F F' G G' : Finset (Cell k → Col))
      (Λ : Finset (Site (k + 1))), IsFamily g b₀ F → F' ⊆ F → G ⊆ F → G' ⊆ F →
      Groups.IsGroup Groups.plaqs (Groups.root k) (insert b₀ F) G →
        Groups.IsGroup Groups.plaqs (Groups.root k) (insert b₀ F) G' → G ≠ G' →
          ∑ b ∈ visible Λ (Columns.spinsOf (compose b₀ F')),
              pull α (cells G) (Fin.tail b.1) * pull α (cells G') (Fin.tail b.1) ≤
            C * ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(α / 2 * dist u u')) := by
  obtain ⟨A, hA₀, hA, -⟩ := Typical.exists_sum_exp_neg_dist_le k
  refine ⟨(1 + 2 * (k.factorial : ℝ)) * A, by positivity,
    fun α hα g b₀ F F' G G' Λ hF hF' hGF hGF' hG hG' hne ↦ ?_⟩
  have hconf : ∀ b ∈ G, IsConfig 0 b := fun b hb ↦ (hF.standard b (hGF hb)).config
  have hconf' : ∀ b ∈ G', IsConfig 0 b := fun b hb ↦ (hF.standard b (hGF' hb)).config
  have h₁ := sum_visible_family (Λ := Λ) hk hF hF'
    (E := fun v ↦ pull α (cells G) v * pull α (cells G') v) fun v ↦
      mul_nonneg (pull_nonneg α _ v) (pull_nonneg α _ v)
  exact h₁.trans (sum_pull_mul_le hA hα (M := Groups.load Groups.plaqs (insert b₀ F))
    (fun u hu u' hu' v ↦ load_le_two hk hG hG' hne ((mem_cells hconf).1 hu)
      ((mem_cells hconf').1 hu') v) _)

end ColdIsing.Stepped
