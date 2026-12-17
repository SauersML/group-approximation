/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.CappedGroups
public import ColdIsingPlusStart.Ising.GroupHeights
public import ColdIsingPlusStart.Ising.HeightByGroups

/-!
# Energy and height of an interface, from its groups of walls

* `gain_eq`, `gain_eq_groups`: an interface has as many more plaquettes than the flat one as its
  walls have excess together; the same with groups of walls.
* `heights_around`: over each cell the interface stays within the sum of the excesses of the groups
  around this cell.  So it stays within `gain` everywhere (`inSlab_of_sum`).
* `exists_around`: if the interface lies over a base such that from each cell outside a straight
  line leads to infinity outside the base, each of its groups is around some cell of the base.
* `noBubble_ground`: the flat ground state has no bubble.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site Bond bd spins cost touching NoBubble)

variable {k : ℕ}

/-! ## 1. The energy -/

section Energy

/-- The plaquettes of the columns of `U` are the pairs of neighbours with unequal spins. -/
theorem plaq_mem_iff (U : Finset (Site (k + 1))) (b : Bond (k + 1)) :
    Columns.plaq b ∈ Walls.surface (columns U) ↔ bd (spins (ground k) U) b ≠ 0 := by
  have h := Columns.mem_surface_iff (a := Columns.columns (spins (ground k) U))
    (Columns.columns_zero_or_one _) b
  rw [Columns.spinsOf_columns] at h
  exact h

/-- Pairs of neighbours outside `Λ` do not notice a change inside `Λ`. -/
theorem bd_outside {Λ U : Finset (Site (k + 1))} (hU : U ⊆ Λ) {b : Bond (k + 1)}
    (hb : b ∉ touching Λ) : bd (spins (ground k) U) b = bd (ground k) b := by
  have h : ∀ x, x ∉ Λ → spins (ground k) U x = ground k x := fun x hx ↦ by
    unfold spins
    rw [Contours.ind_of_notMem fun h' ↦ hx (hU h'), add_zero]
  have h₁ : b.1 ∉ Λ := fun h' ↦ hb (Contours.mem_touching.2 (Or.inl h'))
  have h₂ : b.1 + (Pi.single b.2 1 : Site (k + 1)) ∉ Λ := fun h' ↦
    hb (Contours.mem_touching.2 (Or.inr h'))
  unfold bd
  rw [h _ h₁, h _ h₂]

/-- The plaquettes over a finite set `T` of pieces, if all plaquettes that touch `Λ` lie over `T`:
those that touch `Λ` are counted by `cost`, and the others do not depend on `U`. -/
theorem ncard_eq_cost {Λ U : Finset (Site (k + 1))} (hU : U ⊆ Λ) {T : Finset (Walls.Piece k)}
    (hT : ∀ b ∈ touching Λ, (Columns.plaq b).under ∈ T) :
    {q ∈ Walls.surface (columns U) | q.under ∈ T}.ncard = cost (ground k) Λ U +
      {q : Walls.Plaq k | q.under ∈ T ∧ Columns.bond q ∉ touching Λ ∧
        bd (ground k) (Columns.bond q) ≠ 0}.ncard := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Bond (k + 1)),
      A = (touching Λ).filter fun b ↦ bd (spins (ground k) U) b ≠ 0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Set (Walls.Plaq k), R = {q | q.under ∈ T ∧
      Columns.bond q ∉ touching Λ ∧ bd (ground k) (Columns.bond q) ≠ 0} := ⟨_, rfl⟩
  have hmA : ∀ b, b ∈ A ↔ b ∈ touching Λ ∧ bd (spins (ground k) U) b ≠ 0 := fun b ↦ by
    rw [hA]
    exact Finset.mem_filter
  have hmR : ∀ q, q ∈ R ↔ q.under ∈ T ∧ Columns.bond q ∉ touching Λ ∧
      bd (ground k) (Columns.bond q) ≠ 0 := fun q ↦ by
    rw [hR]
    exact Iff.rfl
  have hinj : Function.Injective (Columns.plaq : Bond (k + 1) → Walls.Plaq k) := fun b b' h ↦ by
    rw [← Columns.bond_plaq b, h, Columns.bond_plaq]
  have hsplit : {q ∈ Walls.surface (columns U) | q.under ∈ T} =
      Columns.plaq '' (A : Set (Bond (k + 1))) ∪ R := by
    ext q
    have hq : q ∈ Walls.surface (columns U) ↔ bd (spins (ground k) U) (Columns.bond q) ≠ 0 := by
      have h := plaq_mem_iff U (Columns.bond q)
      rw [Columns.plaq_bond] at h
      exact h
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases ht : Columns.bond q ∈ touching Λ
      · exact Or.inl ⟨Columns.bond q, Finset.mem_coe.2 ((hmA _).2 ⟨ht, hq.1 h₁⟩),
          Columns.plaq_bond q⟩
      · have h₃ := hq.1 h₁
        rw [bd_outside hU ht] at h₃
        exact Or.inr ((hmR q).2 ⟨h₂, ht, h₃⟩)
    · rintro (⟨b, hb, e⟩ | h)
      · have hb' := (hmA b).1 (Finset.mem_coe.1 hb)
        rw [← e]
        exact ⟨(plaq_mem_iff U b).2 hb'.2, hT b hb'.1⟩
      · obtain ⟨h₁, h₂, h₃⟩ := (hmR q).1 h
        refine ⟨hq.2 ?_, h₁⟩
        rw [bd_outside hU h₂]
        exact h₃
  have hdis : Disjoint (Columns.plaq '' (A : Set (Bond (k + 1)))) R := by
    rw [Set.disjoint_left]
    rintro q ⟨b, hb, e⟩ h
    have h₁ := ((hmR q).1 h).2.1
    rw [← e, Columns.bond_plaq] at h₁
    exact h₁ ((hmA b).1 (Finset.mem_coe.1 hb)).1
  have hfin : {q ∈ Walls.surface (columns U) | q.under ∈ T}.Finite := by
    refine (T.finite_toSet.biUnion fun p _ ↦
      Walls.Compose.finite_fiber (isConfig_columns U).column p).subset fun q hq ↦ ?_
    exact Set.mem_iUnion₂.2 ⟨q.under, Finset.mem_coe.2 hq.2, hq.1, rfl⟩
  have hRfin : R.Finite := hfin.subset fun q hq ↦ by
    rw [hsplit]
    exact Or.inr hq
  have e : cost (ground k) Λ U = A.card := (congrArg Finset.card hA).symm
  rw [hsplit, Set.ncard_union_eq hdis (A.finite_toSet.image _) hRfin,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, e, ← hR]

theorem columns_empty : columns (∅ : Finset (Site (k + 1))) = fun _ ↦ Walls.flat 0 :=
  funext fun _ ↦ funext fun _ ↦ columns_iff.2 (Finset.notMem_empty _)

/-- The walls of `U` are a family of standard walls on the flat base, and together they give back
the columns of `U`. -/
theorem isFamily_wallsOf (hk : 2 ≤ k) (U : Finset (Site (k + 1))) :
    Walls.IsFamily 0 (fun _ ↦ Walls.flat 0) (wallsOf U) ∧
      Walls.compose (fun _ ↦ Walls.flat 0) (wallsOf U) = columns U := by
  have P : Walls.Facts k := Walls.facts_of_two_le hk
  have h := Walls.family_of_config P P.tame_zero (isConfig_columns U)
  rw [P.rest_zero (isConfig_columns U)] at h
  exact h

/-- **The energy is the sum of the excesses of the walls.** -/
theorem gain_eq (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ⊆ Λ) :
    gain Λ U = ∑ b ∈ wallsOf U, Walls.excess b := by
  have P : Walls.Facts k := Walls.facts_of_two_le hk
  obtain ⟨hF, hc⟩ := isFamily_wallsOf hk U
  obtain ⟨T, hT₁, hT₂⟩ : ∃ T : Finset (Walls.Piece k),
      (∀ b ∈ touching Λ, (Columns.plaq b).under ∈ T) ∧
        ∀ b ∈ wallsOf U, Walls.bad b ⊆ (T : Set (Walls.Piece k)) := by
    have hfin : ((⋃ b ∈ (wallsOf U : Set (Walls.Cell k → Walls.Col)), Walls.bad b) ∪
        (fun b : Bond (k + 1) ↦ (Columns.plaq b).under) ''
          (touching Λ : Set (Bond (k + 1)))).Finite :=
      ((wallsOf U).finite_toSet.biUnion fun b hb ↦
        Walls.Compose.finite_bad (hF.standard b (Finset.mem_coe.1 hb)).config).union
          ((touching Λ).finite_toSet.image _)
    refine ⟨hfin.toFinset, fun b hb ↦ ?_, fun b hb p hp ↦ ?_⟩
    · exact hfin.mem_toFinset.2 (Or.inr ⟨b, Finset.mem_coe.2 hb, rfl⟩)
    · exact Finset.mem_coe.2 (hfin.mem_toFinset.2
        (Or.inl (Set.mem_iUnion₂.2 ⟨b, Finset.mem_coe.2 hb, hp⟩)))
  have h := Walls.Compose.ncard_compose P hF hT₂
  rw [hc, ← columns_empty (k := k), ncard_eq_cost hU hT₁,
    ncard_eq_cost (Finset.empty_subset Λ) hT₁, Nat.cast_add, Nat.cast_add] at h
  unfold gain
  linarith

end Energy

/-! ## 2. Sums over groups -/

section Groups

open scoped Classical in
/-- A sum over the walls is a sum over the groups. -/
theorem sum_walls (U : Finset (Site (k + 1))) (f : (Walls.Cell k → Walls.Col) → ℤ) :
    ∑ b ∈ wallsOf U, f b = ∑ G ∈ groupsOf U, ∑ b ∈ G, f b := by
  have e : wallsOf U = (groupsOf U).biUnion id := by
    ext b
    rw [Finset.mem_biUnion]
    exact mem_wallsOf
  have hd : (groupsOf U : Set (Finset (Walls.Cell k → Walls.Col))).PairwiseDisjoint id := by
    intro G hG G' hG' hne
    change Disjoint G G'
    exact Finset.disjoint_left.2 fun b hb hb' ↦
      hne (group_eq_of_mem (Finset.mem_coe.1 hG) (Finset.mem_coe.1 hG') hb hb')
  rw [e]
  exact Finset.sum_biUnion hd

/-- **The energy is the sum of the excesses of the groups.** -/
theorem gain_eq_groups (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ⊆ Λ) :
    gain Λ U = ∑ G ∈ groupsOf U, groupExcess G :=
  (gain_eq hk hU).trans (sum_walls U Walls.excess)

theorem groupExcess_nonneg (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))}
    (hU : U ∈ flatInterfaces Λ) {G : Finset (Walls.Cell k → Walls.Col)} (hG : G ∈ groupsOf U) :
    0 ≤ groupExcess G :=
  Finset.sum_nonneg fun b hb ↦ ColdIsing.Groups.excess_nonneg
    ((walls_of_interface hk hU).2.2 b (mem_wallsOf.2 ⟨G, hG, hb⟩)).1.config

theorem groupsOf_eq (U : Finset (Site (k + 1))) :
    groupsOf U = ColdIsing.Groups.groupsIn (wallsOf U) := by
  ext G
  rw [mem_groupsOf, ColdIsing.Groups.mem_groupsIn]

open scoped Classical in
/-- The sum of the excesses of the groups around the cell `u`. -/
noncomputable def excessAround (U : Finset (Site (k + 1))) (u : Walls.Cell k) : ℤ :=
  ∑ G ∈ (groupsOf U).filter (fun G ↦ ColdIsing.Groups.GroupAround G u), groupExcess G

/-- **Over each cell the interface stays within the sum of the excesses of the groups around
it.** -/
theorem heights_around (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    {x : Site (k + 1)} (hx : x ∈ U) :
    -excessAround U (Fin.tail x) ≤ x 0 ∧ x 0 + 1 ≤ excessAround U (Fin.tail x) := by
  obtain ⟨h₁, h₂, h₃⟩ := walls_of_interface hk hU
  have hne : ColdIsing.Groups.conf (wallsOf U) (Fin.tail x) (x 0) ≠ Walls.flat 0 (x 0) := by
    rw [h₂]
    intro h
    have e : (Fin.cons (x 0) (Fin.tail x) : Site (k + 1)) = x := Fin.cons_self_tail x
    exact columns_iff.1 h ((congrArg (fun y ↦ y ∈ U) e).mpr hx)
  have h := ColdIsing.Groups.height_bounds hk h₁ (fun b hb ↦ (h₃ b hb).2) hne
  unfold excessAround
  rw [groupsOf_eq]
  exact h

theorem excessAround_le (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    (u : Walls.Cell k) : excessAround U u ≤ ∑ G ∈ groupsOf U, groupExcess G := by
  classical
  unfold excessAround
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun G hG _ ↦ groupExcess_nonneg hk hU hG

/-- If an interface leaves the slab, the groups around some cell have a large excess. -/
theorem exists_excessAround (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    {r : ℝ} (h : ¬ InSlab r U) : ∃ x ∈ U, r < (excessAround U (Fin.tail x) : ℝ) := by
  by_contra hcon
  refine h fun x hx ↦ ?_
  have h₁ : (excessAround U (Fin.tail x) : ℝ) ≤ r := not_lt.1 fun h' ↦ hcon ⟨x, hx, h'⟩
  obtain ⟨h₂, h₃⟩ := heights_around hk hU hx
  have h₂' : ((-excessAround U (Fin.tail x) : ℤ) : ℝ) ≤ ((x 0 : ℤ) : ℝ) := Int.cast_le.2 h₂
  have h₃' : ((x 0 + 1 : ℤ) : ℝ) ≤ (excessAround U (Fin.tail x) : ℝ) := Int.cast_le.2 h₃
  rw [Int.cast_neg] at h₂'
  rw [Int.cast_add, Int.cast_one] at h₃'
  constructor <;> linarith

/-- **The interface stays within the sum of the excesses of its groups.** -/
theorem inSlab_of_sum (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    {r : ℝ} (h : ((∑ G ∈ groupsOf U, groupExcess G : ℤ) : ℝ) ≤ r) : InSlab r U := by
  by_contra hcon
  obtain ⟨x, _, hx⟩ := exists_excessAround hk hU hcon
  have h₁ : (excessAround U (Fin.tail x) : ℝ) ≤ ((∑ G ∈ groupsOf U, groupExcess G : ℤ) : ℝ) :=
    Int.cast_le.2 (excessAround_le hk hU _)
  linarith

end Groups

/-! ## 3. The base -/

section Base

variable {Q : Finset (Site k)}

/-- If the interface lies over the base `Q`, so does each of its walls, provided that from each cell
outside `Q` a straight line leads to infinity outside `Q`. -/
theorem walls_outside (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    (hQ : ∀ x ∈ U, (Fin.tail x : Site k) ∈ Q) (hesc : Contours.Escapes (0 : Site k → ZMod 2) Q) :
    ∀ b ∈ wallsOf U, ∀ x, x ∉ Q → b x = Walls.flat 0 := by
  obtain ⟨h₁, h₂, -⟩ := walls_of_interface hk hU
  refine ColdIsing.Groups.flat_outside_of_escapes hk h₁ hesc fun x hx ↦ ?_
  rw [h₂]
  funext z
  refine columns_iff.2 fun h ↦ hx ?_
  have h' := hQ _ h
  have e : (Fin.tail (Fin.cons z x : Site (k + 1)) : Site k) = x :=
    Fin.tail_cons (α := fun _ ↦ ℤ) z x
  rw [e] at h'
  exact h'

/-- Conversely, if all walls are flat outside `Q`, the interface lies over `Q`. -/
theorem tail_mem (hk : 2 ≤ k) {U : Finset (Site (k + 1))}
    (h : ∀ b ∈ wallsOf U, ∀ x, x ∉ Q → b x = Walls.flat 0) {y : Site (k + 1)} (hy : y ∈ U) :
    (Fin.tail y : Site k) ∈ Q := by
  by_contra hcon
  obtain ⟨hF, hc⟩ := isFamily_wallsOf hk U
  have h₁ := Walls.Compose.compose_eq_ground (Walls.facts_of_two_le hk) hF (x := Fin.tail y) rfl
    fun b hb ↦ h b hb _ hcon
  rw [hc] at h₁
  have h₂ : columns U (Fin.tail y) (y 0) = Walls.flat 0 (y 0) := congrFun h₁ (y 0)
  have e : (Fin.cons (y 0) (Fin.tail y) : Site (k + 1)) = y := Fin.cons_self_tail y
  exact columns_iff.1 h₂ ((congrArg (fun x ↦ x ∈ U) e).mpr hy)

/-- Each group is around some cell of the base `Q`, if from each cell outside `Q` a straight line
leads to infinity outside `Q`. -/
theorem exists_around (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    (hQ : ∀ x ∈ U, (Fin.tail x : Site k) ∈ Q) (hesc : Contours.Escapes (0 : Site k → ZMod 2) Q)
    {G : Finset (Walls.Cell k → Walls.Col)} (hG : G ∈ groupsOf U) :
    ∃ u ∈ Q, ColdIsing.Groups.GroupAround G u := by
  obtain ⟨b, hb⟩ := (mem_groupsOf.1 hG).nonempty
  have hbU : b ∈ wallsOf U := mem_wallsOf.2 ⟨G, hG, hb⟩
  by_contra hcon
  have h : b = fun _ ↦ Walls.flat 0 := by
    funext x
    by_cases hx : x ∈ Q
    · by_contra hne
      exact hcon ⟨x, hx, b, hb, Or.inr hne⟩
    · exact walls_outside hk hU hQ hesc b hbU x hx
  obtain ⟨p, hp⟩ := (Walls.facts_of_two_le hk).nonempty
    ((walls_of_interface hk hU).2.2 b hbU).1.wall
  rw [h, Walls.Compose.bad_const] at hp
  exact hp

/-- **The flat ground state has no bubble.** -/
theorem noBubble_ground (hk : 2 ≤ k) : NoBubble (bd (ground k)) := by
  classical
  have P : Walls.Facts k := Walls.facts_of_two_le hk
  obtain ⟨a, ⟨⟨ha, hi⟩, hF⟩, -⟩ := Walls.existsUnique_interface hk
    (F := (∅ : Finset (Walls.Cell k → Walls.Col)))
    (fun b hb ↦ absurd hb (Finset.notMem_empty b)) fun b hb ↦ absurd hb (Finset.notMem_empty b)
  have h := Walls.family_of_config P P.tame_zero ha
  rw [P.rest_zero ha, hF] at h
  have e : columns (∅ : Finset (Site (k + 1))) = a := by
    rw [columns_empty, ← h.2]
    funext x
    exact (Walls.Compose.compose_eq_ground P h.1 rfl
      fun b hb ↦ absurd hb (Finset.notMem_empty b)).symm
  have h₁ : (∅ : Finset (Site (k + 1))) ∈ flatInterfaces (∅ : Finset (Site (k + 1))) := by
    refine (mem_flatInterfaces hk).2 ⟨Finset.Subset.refl _, ?_⟩
    rw [e]
    exact hi
  unfold flatInterfaces at h₁
  have h₂ := (Finset.mem_filter.1 h₁).2
  have e' : spins (ground k) ∅ = ground k := by
    funext x
    unfold spins
    rw [Contours.ind_of_notMem (Finset.notMem_empty x), add_zero]
  rw [e'] at h₂
  exact h₂

end Base

end ColdIsing.Frame
