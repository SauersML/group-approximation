/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.GroupFamilies
public import ColdIsingPlusStart.Ising.Typical
public import ColdIsingPlusStart.Ising.TypicalCells

/-!
# Typical interfaces

An interface over a base in the box of side `L` is *typical* (`IsTypical`) if each of its groups of
walls has a small excess, if the groups around any cell have a small excess together, and if not
much of the interface is seen from certain sets of cells, among them the cells near each group.
Here a wall over the cell `v` counts for the cell `u` with the weight `exp (-dist u v)`.

With the sizes that are used, this is the class `typicalInterfaces C L 𝒥`: each group has excess at
most `log L`, the groups around a cell have together at most `C * log L / 8 - 1`, and `𝒥` is any
family of sets of cells with at most `L ^ a` members, where `a` may depend on `C`.

* `IsTypical.mono`, `remove_mem`: a typical interface stays typical if a group is removed.
* `IsTypical.inSlab`: a typical interface stays close to its level.
* `exists_chance_not_typical_le`: an interface is rarely not typical.
* `exists_typicalInterfaces`: the three facts together, for the sizes above.  An interface is not in
  the class with probability at most `L ^ (c - β / c)`, and `c` depends on the dimension only.

The only hypothesis is `RareGroups`: the probability that given groups are all present is at most
the product of the numbers `exp (-(β - 1) * m)`, where `m` is the excess of a group.  What follows
from such a bound is shown in `Ising/Typical` for abstract groups over abstract cells.  Here the
groups of walls are put into that setting (`setting`), with the count of the groups over a cell and
around a cell from `Ising/GroupsOfWalls` and `Ising/GroupHeights`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TypicalInterfaces

open Frame
open Contours (Site)

variable {k L H M : ℕ} {Q : Finset (Site k)} {U V : Finset (Site (k + 1))}
  {G : Finset (Walls.Cell k → Walls.Col)}

/-! ## 1. Typical interfaces -/

/-- How much of the interface `U` is seen from the cells in `J`, if one looks at the cells in `W`.
For the cell `u`, a cell `v` counts with the weight `exp (-dist u v)`, multiplied by one plus the
number of plaquettes of walls over `v` or next to it. -/
noncomputable def seen (U : Finset (Site (k + 1))) (J W : Finset (Walls.Cell k)) : ℝ :=
  ∑ u ∈ J, ∑ v ∈ W, (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v)

/-- The cells near the walls of a group. -/
noncomputable def cellsNear (G : Finset (Walls.Cell k → Walls.Col)) : Finset (Walls.Cell k) :=
  G.biUnion Groups.support

/-- A bound for the sum of `exp (-dist u v)` over the cells `v`. -/
noncomputable def nearBound (k : ℕ) : ℝ :=
  (Typical.exists_sum_exp_neg_dist_le k).choose

/-- The constant in the bounds for `seen`.  It depends on the dimension only. -/
noncomputable def seenBound (k : ℕ) : ℝ :=
  nearBound k * (2 + 3 * 3 ^ k)

open scoped Classical in
/-- **Typical interfaces.**  Each group has excess at most `m`; the groups around a cell have
together excess at most `r`; and at most a constant times `#J + s` is seen from the set `J` of
cells, if `J` belongs to `𝒥` or consists of the cells near one of the groups. -/
structure IsTypical (m r s : ℝ) (𝒥 : Finset (Finset (Walls.Cell k)))
    (U : Finset (Site (k + 1))) : Prop where
  excess_le : ∀ G ∈ groupsOf U, (groupExcess G : ℝ) ≤ m
  around_le : ∀ u : Walls.Cell k,
    ∑ G ∈ (groupsOf U).filter (fun G ↦ Groups.GroupAround G u), (groupExcess G : ℝ) ≤ r
  seen_le : ∀ J ∈ 𝒥, ∀ W, seen U J W ≤ seenBound k * (J.card + s)
  seen_near_le : ∀ G ∈ groupsOf U, ∀ W,
    seen U (cellsNear G) W ≤ seenBound k * ((cellsNear G).card + s)

open scoped Classical in
/-- The typical interfaces in `Λ`, with the sizes that are used for a base in a box of side `L`. -/
noncomputable def typicalInterfaces (C : ℝ) (L : ℕ) (𝒥 : Finset (Finset (Walls.Cell k)))
    (Λ : Finset (Site (k + 1))) : Finset (Finset (Site (k + 1))) :=
  (capped L Λ).filter fun U ↦
    IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 U

open scoped Classical in
theorem mem_typicalInterfaces {C : ℝ} {𝒥 : Finset (Finset (Walls.Cell k))}
    {Λ : Finset (Site (k + 1))} : U ∈ typicalInterfaces C L 𝒥 Λ ↔
      U ∈ capped L Λ ∧ IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 U := by
  unfold typicalInterfaces
  exact Finset.mem_filter

/-! ## 2. Removing a group -/

theorem excess_nonneg (hG : IsAllowed Q M G) : 0 ≤ groupExcess G :=
  Finset.sum_nonneg fun b hb ↦ Groups.excess_nonneg (hG.separate.1 b hb).config

theorem wallsOf_subset (h : groupsOf V ⊆ groupsOf U) : wallsOf V ⊆ wallsOf U := by
  intro b hb
  obtain ⟨G, hG, hbG⟩ := mem_wallsOf.1 hb
  exact mem_wallsOf.2 ⟨G, h hG, hbG⟩

theorem seen_mono (h : groupsOf V ⊆ groupsOf U) (J W : Finset (Walls.Cell k)) :
    seen V J W ≤ seen U J W := by
  have h₁ : ∀ v, Groups.load Groups.plaqs (wallsOf V) v ≤
      Groups.load Groups.plaqs (wallsOf U) v := by
    intro v
    unfold Groups.load
    exact Finset.sum_le_sum_of_subset (wallsOf_subset h)
  unfold seen
  exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.2 (h₁ v))) (Real.exp_pos _).le

/-- **A typical interface stays typical if it loses groups.** -/
theorem IsTypical.mono {m r s : ℝ} {𝒥 : Finset (Finset (Walls.Cell k))}
    (hU : IsTypical m r s 𝒥 U) (hsub : groupsOf V ⊆ groupsOf U)
    (hpos : ∀ G ∈ groupsOf U, 0 ≤ groupExcess G) : IsTypical m r s 𝒥 V := by
  classical
  refine ⟨fun G hG ↦ hU.excess_le G (hsub hG), fun u ↦ ?_,
    fun J hJ W ↦ (seen_mono hsub J W).trans (hU.seen_le J hJ W),
    fun G hG W ↦ (seen_mono hsub _ W).trans (hU.seen_near_le G (hsub hG) W)⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
    fun G hG _ ↦ ?_) (hU.around_le u)
  have h := hpos G (Finset.mem_filter.1 hG).1
  exact_mod_cast h

/-- **The class of typical interfaces is closed under the removal of a group.** -/
theorem remove_mem (hk : 2 ≤ k) (hS : Sizes k L H L Q) {C : ℝ}
    {𝒥 : Finset (Finset (Walls.Cell k))} (hU : U ∈ typicalInterfaces C L 𝒥 (cylinder Q H H))
    (hG : G ∈ groupsOf U) : remove U G ∈ typicalInterfaces C L 𝒥 (cylinder Q H H) := by
  classical
  obtain ⟨h₁, h₂⟩ := mem_typicalInterfaces.1 hU
  refine mem_typicalInterfaces.2 ⟨capped_remove hk hS h₁ hG, h₂.mono (fun A hA ↦ ?_)
    fun A hA ↦ excess_nonneg (isAllowed_of_mem hk hS h₁ hA)⟩
  rw [groupsOf_remove hk (flat_of_mem_capped h₁) hG] at hA
  exact Finset.mem_of_mem_erase hA

/-! ## 3. The height -/

/-- **A typical interface stays close to its level.** -/
theorem IsTypical.inSlab (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    {m r s : ℝ} {𝒥 : Finset (Finset (Walls.Cell k))} (hT : IsTypical m r s 𝒥 U) :
    InSlab r U := by
  classical
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := walls_of_interface hk hU
  have hne : Groups.conf (wallsOf U) (Fin.tail x) (x 0) ≠ Walls.flat 0 (x 0) := by
    rw [h₂]
    intro h
    have e : (Fin.cons (x 0) (Fin.tail x) : Site (k + 1)) = x := Fin.cons_self_tail x
    exact columns_iff.1 h ((congrArg (fun t ↦ t ∈ U) e).mpr hx)
  have h₄ := Groups.height_bounds hk h₁ (fun b hb ↦ (h₃ b hb).2) hne
  have e : Groups.groupsIn (wallsOf U) = groupsOf U := by
    ext G
    rw [Groups.mem_groupsIn, mem_groupsOf]
  rw [e] at h₄
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∑ G ∈ (groupsOf U).filter
      (fun G ↦ Groups.GroupAround G (Fin.tail x)), groupExcess G := ⟨_, rfl⟩
  have h₅ : -n ≤ x 0 ∧ x 0 + 1 ≤ n := by
    rw [hn]
    exact h₄
  have h₆ : (n : ℝ) ≤ r := by
    rw [hn, Int.cast_sum]
    exact hT.around_le (Fin.tail x)
  have h₇ : -(n : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by exact_mod_cast h₅.1
  have h₈ : ((x 0 : ℤ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h₅.2
  exact ⟨by linarith, by linarith⟩

/-! ## 4. The chance of an event -/

section Chance

variable {Ω : Type*} {F : Finset Ω} {w : Ω → ℝ} {q q' : Ω → Prop}

open scoped Classical in
theorem chance_eq (F : Finset Ω) (w : Ω → ℝ) (q : Ω → Prop) :
    chance F w q = Typical.mass F w q / ∑ x ∈ F, w x := by
  have h : ∑ x ∈ F, w x * (if q x then (1 : ℝ) else 0) = ∑ x ∈ F, if q x then w x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : q x
    · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  exact congrArg (fun t ↦ t / ∑ x ∈ F, w x) h

theorem chance_mono (hw : ∀ x ∈ F, 0 ≤ w x) (h : ∀ x ∈ F, q x → q' x) :
    chance F w q ≤ chance F w q' := by
  rw [chance_eq, chance_eq]
  exact div_le_div_of_nonneg_right (Typical.mass_mono hw h) (Finset.sum_nonneg hw)

theorem chance_le_of_mass_le (hw : ∀ x ∈ F, 0 ≤ w x) {B : ℝ} (hB : 0 ≤ B)
    (h : Typical.mass F w q ≤ B * ∑ x ∈ F, w x) : chance F w q ≤ B := by
  rw [chance_eq]
  exact div_le_of_le_mul₀ (Finset.sum_nonneg hw) hB h

theorem mass_le_of_chance_le (hw : ∀ x ∈ F, 0 ≤ w x) {B : ℝ} (h : chance F w q ≤ B) :
    Typical.mass F w q ≤ B * ∑ x ∈ F, w x := by
  classical
  rw [chance_eq] at h
  have h₀ : 0 ≤ ∑ x ∈ F, w x := Finset.sum_nonneg hw
  rcases h₀.eq_or_lt with h₁ | h₁
  · have h₂ : Typical.mass F w q ≤ ∑ x ∈ F, w x := by
      unfold Typical.mass
      refine Finset.sum_le_sum fun x hx ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hw x hx
    rw [← h₁] at h₂
    rw [← h₁, mul_zero]
    exact h₂
  · exact (div_le_iff₀ h₁).1 h

end Chance

theorem weight_nonneg (β : ℝ) (Q : Finset (Site k)) (H : ℕ)
    (F : Finset (Finset (Site (k + 1)))) : ∀ U ∈ F, 0 ≤ surfaceWeight β Q H U :=
  fun _ _ ↦ (Real.exp_pos _).le

/-! ## 5. The groups that can stand over the base -/

/-- The box that contains all cells near the walls over a base in the box of side `L`. -/
noncomputable def wideBox (k L : ℕ) : Finset (Walls.Cell k) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 0 ((L : ℤ) + 1)

theorem mem_wideBox {u : Walls.Cell k} :
    u ∈ wideBox k L ↔ ∀ i, 0 ≤ u i ∧ u i ≤ (L : ℤ) + 1 := by
  unfold wideBox
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Finset.mem_Icc

theorem card_wideBox (k L : ℕ) : (wideBox k L).card = (L + 2) ^ k := by
  have h : (Finset.Icc (0 : ℤ) ((L : ℤ) + 1)).card = L + 2 := by
    rw [Int.card_Icc]
    omega
  unfold wideBox
  rw [Fintype.card_piFinset, Finset.prod_const, h, Finset.card_univ, Fintype.card_fin]

/-- A group is around cells of this box only. -/
theorem mem_wideBox_of_around (hk : 2 ≤ k) (hQ : Q ⊆ cube k L) (hG : IsAllowed Q M G)
    {u : Walls.Cell k} (hu : Groups.GroupAround G u) : u ∈ wideBox k L := by
  have hbox : ∀ x ∈ Q, ∀ i, 1 ≤ x i ∧ x i ≤ (L : ℤ) := fun x hx ↦ mem_cube.1 (hQ hx)
  obtain ⟨b, hb, hu⟩ := hu
  refine mem_wideBox.2 fun i ↦ ?_
  rcases hu with hu | hu
  · exact Groups.near_in_box hk hbox (hG.outside b hb) hu i
  · have h : u ∈ Q := by
      by_contra h
      exact hu (hG.outside b hb u h)
    have h' := hbox u h i
    omega

theorem exists_near_of_load (hG : IsAllowed Q M G) {v : Walls.Cell k}
    (h : Groups.load Groups.plaqs G v ≠ 0) : ∃ b ∈ G, v ∈ Walls.near (Walls.bad b) := by
  have h₁ : ∑ b ∈ G, Groups.plaqs b v ≠ 0 := h
  obtain ⟨b, hb, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  exact ⟨b, hb, (Groups.plaqs_ne_zero (hG.separate.1 b hb).config).1 h₂⟩

theorem load_ne_zero_of_near (hG : IsAllowed Q M G) {v : Walls.Cell k}
    {b : Walls.Cell k → Walls.Col} (hb : b ∈ G) (hv : v ∈ Walls.near (Walls.bad b)) :
    Groups.load Groups.plaqs G v ≠ 0 :=
  Nat.one_le_iff_ne_zero.1 (Groups.one_le_load (n := Groups.plaqs) hb
    ((Groups.plaqs_ne_zero (hG.separate.1 b hb).config).2 hv))

theorem exists_load_ne_zero (hk : 2 ≤ k) (hG : IsAllowed Q M G) :
    ∃ v, Groups.load Groups.plaqs G v ≠ 0 := by
  obtain ⟨b, hb⟩ : G.Nonempty := Groups.IsGroup.nonempty hG.std
  have P : Walls.Facts k := Walls.facts_of_two_le hk
  obtain ⟨p, hp⟩ := P.nonempty (hG.separate.1 b hb).wall
  obtain ⟨v, hv⟩ := Walls.Compose.exists_near P hp
  exact ⟨v, load_ne_zero_of_near hG hb hv⟩

theorem mem_wideBox_of_load (hk : 2 ≤ k) (hQ : Q ⊆ cube k L) (hG : IsAllowed Q M G)
    {v : Walls.Cell k} (h : Groups.load Groups.plaqs G v ≠ 0) : v ∈ wideBox k L := by
  obtain ⟨b, hb, hv⟩ := exists_near_of_load hG h
  exact mem_wideBox_of_around hk hQ hG ⟨b, hb, Or.inl hv⟩

/-- The plaquettes of a group over all cells, in terms of its excess. -/
theorem sum_load_le (hG : IsAllowed Q M G) (W : Finset (Walls.Cell k)) :
    ∑ v ∈ W, (Groups.load Groups.plaqs G v : ℝ) ≤ 3 / 2 * 3 ^ k * (groupExcess G : ℝ) := by
  have hc : ∀ b ∈ G, Walls.IsConfig 0 b := fun b hb ↦ (hG.separate.1 b hb).config
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ b ∈ G, Walls.size b := ⟨_, rfl⟩
  have h₁ : ∑ v ∈ W, Groups.load Groups.plaqs G v ≤ n * 3 ^ k := by
    have h : ∑ v ∈ W, Groups.load Groups.plaqs G v = ∑ b ∈ G, ∑ v ∈ W, Groups.plaqs b v := by
      unfold Groups.load
      exact Finset.sum_comm
    rw [h, hn, Finset.sum_mul]
    exact Finset.sum_le_sum fun b hb ↦ Groups.sum_plaqs_le (hc b hb) W
  have h₂ : 2 * (n : ℤ) ≤ 3 * groupExcess G := by
    rw [hn]
    exact Groups.two_mul_sum_size_le hc
  have h₃ : (2 : ℝ) * (n : ℝ) ≤ 3 * (groupExcess G : ℝ) := by exact_mod_cast h₂
  have h₄ : ((∑ v ∈ W, Groups.load Groups.plaqs G v : ℕ) : ℝ) ≤ (n : ℝ) * 3 ^ k := by
    exact_mod_cast h₁
  have h₅ : (0 : ℝ) ≤ 3 ^ k := by positivity
  have h₆ := mul_le_mul_of_nonneg_right h₃ h₅
  have h₇ : 3 / 2 * 3 ^ k * (groupExcess G : ℝ) = 3 * (groupExcess G : ℝ) * 3 ^ k / 2 := by ring
  rw [← Nat.cast_sum, h₇]
  linarith

theorem cast_toNat (hG : IsAllowed Q M G) :
    (((groupExcess G).toNat : ℕ) : ℝ) = (groupExcess G : ℝ) := by
  have e : (((groupExcess G).toNat : ℕ) : ℤ) = groupExcess G :=
    Int.toNat_of_nonneg (excess_nonneg hG)
  calc (((groupExcess G).toNat : ℕ) : ℝ) = ((((groupExcess G).toNat : ℕ) : ℤ) : ℝ) :=
        (Int.cast_natCast _).symm
    _ = (groupExcess G : ℝ) := by rw [e]

/-! ## 6. The setting of `Ising/Typical` -/

theorem nearBound_spec (k : ℕ) : 0 < nearBound k ∧
    (∀ (u : Walls.Cell k) (W : Finset (Walls.Cell k)),
      ∑ v ∈ W, Real.exp (-dist u v) ≤ nearBound k) ∧
    ∀ (v : Walls.Cell k) (W : Finset (Walls.Cell k)),
      ∑ u ∈ W, Real.exp (-dist u v) ≤ nearBound k :=
  (Typical.exists_sum_exp_neg_dist_le k).choose_spec

/-- The groups in `𝒳`, over the cells of the box.  The size of a group is its excess. -/
noncomputable def setting (hk : 2 ≤ k) (hQ : Q ⊆ cube k L)
    (𝒳 : Finset (Finset (Walls.Cell k → Walls.Col))) (h𝒳 : ∀ G ∈ 𝒳, IsAllowed Q M G) :
    Typical.Setting (Finset (Walls.Cell k → Walls.Col)) (Walls.Cell k) where
  groups := 𝒳
  cells := wideBox k L
  size G := (groupExcess G).toNat
  amount G v := Groups.load Groups.plaqs G v
  around u G := Groups.GroupAround G u
  near u v := Real.exp (-dist u v)
  A := nearBound k
  K := 3 / 2 * 3 ^ k
  A_pos := (nearBound_spec k).1
  K_pos := by positivity
  near_nonneg _ _ := (Real.exp_pos _).le
  sum_near_le := (nearBound_spec k).2.1
  sum_near_le' := (nearBound_spec k).2.2
  sum_amount_le G hG := by
    have h := sum_load_le (h𝒳 G hG) (wideBox k L)
    rw [← cast_toNat (h𝒳 G hG)] at h
    exact h
  exists_amount G hG := by
    obtain ⟨v, hv⟩ := exists_load_ne_zero hk (h𝒳 G hG)
    exact ⟨v, mem_wideBox_of_load hk hQ (h𝒳 G hG) hv, hv⟩

theorem activity_setting (hk : 2 ≤ k) (hQ : Q ⊆ cube k L)
    (𝒳 : Finset (Finset (Walls.Cell k → Walls.Col))) (h𝒳 : ∀ G ∈ 𝒳, IsAllowed Q M G) (b : ℝ)
    (hG : G ∈ 𝒳) :
    (setting hk hQ 𝒳 h𝒳).activity b G = Real.exp (-(b * (groupExcess G : ℝ))) := by
  change Real.exp (-(b * (((groupExcess G).toNat : ℕ) : ℝ))) = _
  rw [cast_toNat (h𝒳 G hG)]

/-- `FewGroups` follows from a bound for each set of groups over a cell, and of groups around a
cell. -/
theorem fewGroups_of_sums {X C : Type*} (S : Typical.Setting X C) {b : ℝ}
    (h₁ : ∀ v ∈ S.cells, ∀ 𝒢 ⊆ S.groups, (∀ G ∈ 𝒢, S.amount G v ≠ 0) →
      ∑ G ∈ 𝒢, S.activity (b / 2) G ≤ 1)
    (h₂ : ∀ u ∈ S.cells, ∀ 𝒢 ⊆ S.groups, (∀ G ∈ 𝒢, S.around u G) →
      ∑ G ∈ 𝒢, S.activity (b / 2) G ≤ 1) : S.FewGroups b := by
  classical
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have h := h₁ v hv (S.groups.filter fun G ↦ S.amount G v ≠ 0) (Finset.filter_subset _ _)
      fun G hG ↦ (Finset.mem_filter.1 hG).2
    rw [Finset.sum_filter] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun G _ ↦ ?_)) h
    by_cases hG : S.amount G v = 0
    · rw [ite_eq_left hG, ite_eq_right (not_not.2 hG)]
    · rw [ite_eq_right hG, ite_eq_left hG]
  · have h := h₂ u hu (S.groups.filter fun G ↦ S.around u G) (Finset.filter_subset _ _)
      fun G hG ↦ (Finset.mem_filter.1 hG).2
    rw [Finset.sum_filter] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun G _ ↦ ?_)) h
    by_cases hG : S.around u G
    · rw [ite_eq_left hG]
    · rw [ite_eq_right hG]

/-- **Few groups.**  For large `b` the numbers `exp (-(b / 2 * m))`, where `m` is the excess of a
group, add up to at most `1` over all groups near a given cell, and over all groups around it. -/
theorem exists_fewGroups (hk : 2 ≤ k) : ∃ b₀ : ℝ, ∀ b ≥ b₀, ∀ (L M : ℕ) (Q : Finset (Site k))
    (hQ : Q ⊆ cube k L) (𝒳 : Finset (Finset (Walls.Cell k → Walls.Col)))
    (h𝒳 : ∀ G ∈ 𝒳, IsAllowed Q M G), (setting hk hQ 𝒳 h𝒳).FewGroups b := by
  obtain ⟨c₁, h₁⟩ := Groups.exists_sum_groups_le hk
  obtain ⟨c₂, h₂⟩ := Groups.exists_sum_around_le hk
  refine ⟨2 * max c₁ c₂, fun b hb L M Q hQ 𝒳 h𝒳 ↦ ?_⟩
  have hb₁ : c₁ ≤ b / 2 := by
    have h := le_max_left c₁ c₂
    linarith
  have hb₂ : c₂ ≤ b / 2 := by
    have h := le_max_right c₁ c₂
    linarith
  have hsum : ∀ 𝒢 ⊆ 𝒳, ∑ G ∈ 𝒢, (setting hk hQ 𝒳 h𝒳).activity (b / 2) G =
      ∑ G ∈ 𝒢, Real.exp (-(b / 2 * ((∑ c ∈ G, Walls.excess c : ℤ) : ℝ))) := fun 𝒢 h𝒢 ↦
    Finset.sum_congr rfl fun G hG ↦ activity_setting hk hQ 𝒳 h𝒳 (b / 2) (h𝒢 hG)
  refine fewGroups_of_sums _ (fun v _ 𝒢 h𝒢 hv ↦ ?_) fun u _ 𝒢 h𝒢 hu ↦ ?_
  · rw [hsum 𝒢 h𝒢]
    refine (h₁ (b / 2) hb₁ v 𝒢 fun G hG ↦ ?_).trans (Real.exp_le_one_iff.2 (by linarith))
    have hG' : IsAllowed Q M G := h𝒳 G (h𝒢 hG)
    obtain ⟨c, hc, hvc⟩ := exists_near_of_load hG' (hv G hG)
    exact ⟨hG'.std, fun d hd ↦ ⟨hG'.separate.1 d hd, hG'.connected d hd⟩,
      Groups.subset_fat (n := Groups.plaqs) (r := Groups.root k) (S := Groups.support) hc
        ((Groups.mem_support (hG'.separate.1 c hc).config).2 hvc)⟩
  · rw [hsum 𝒢 h𝒢]
    refine (h₂ (b / 2) hb₂ u 𝒢 fun G hG ↦ ?_).trans (Real.exp_le_one_iff.2 (by linarith))
    have hG' : IsAllowed Q M G := h𝒳 G (h𝒢 hG)
    exact ⟨hG'.std, fun d hd ↦ ⟨hG'.separate.1 d hd, hG'.connected d hd⟩, hu G hG⟩

/-! ## 7. The groups of the interfaces with small groups -/

open scoped Classical in
/-- All groups that occur in the interfaces in `capped M Λ`. -/
noncomputable def allGroups (M : ℕ) (Λ : Finset (Site (k + 1))) :
    Finset (Finset (Walls.Cell k → Walls.Col)) :=
  (capped M Λ).biUnion groupsOf

open scoped Classical in
theorem mem_allGroups {Λ : Finset (Site (k + 1))} :
    G ∈ allGroups M Λ ↔ ∃ U ∈ capped M Λ, G ∈ groupsOf U := by
  unfold allGroups
  exact Finset.mem_biUnion

theorem isAllowed_of_mem_allGroups (hk : 2 ≤ k) (hS : Sizes k L H M Q) :
    ∀ G ∈ allGroups M (cylinder Q H H), IsAllowed Q M G := by
  intro G hG
  obtain ⟨U, hU, hG'⟩ := mem_allGroups.1 hG
  exact isAllowed_of_mem hk hS hU hG'

/-- The setting with all these groups. -/
noncomputable def cappedSetting (hk : 2 ≤ k) (hS : Sizes k L H M Q) :
    Typical.Setting (Finset (Walls.Cell k → Walls.Col)) (Walls.Cell k) :=
  setting hk hS.base (allGroups M (cylinder Q H H)) (isAllowed_of_mem_allGroups hk hS)

/-- **The groups are rare**, in the sense of `Ising/Typical`. -/
theorem isRare (hk : 2 ≤ k) (hS : Sizes k L H M Q) {β : ℝ}
    (hrare : ∀ T : Finset (Finset (Walls.Cell k → Walls.Col)),
      chance (capped M (cylinder Q H H)) (surfaceWeight β Q H) (fun U ↦ T ⊆ groupsOf U) ≤
        ∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G))) :
    Typical.IsRare (capped M (cylinder Q H H)) (surfaceWeight β Q H) groupsOf
      (cappedSetting hk hS).groups ((cappedSetting hk hS).activity (β - 1)) where
  nonneg := weight_nonneg β Q H _
  subset U hU := fun _ hG ↦ mem_allGroups.2 ⟨U, hU, hG⟩
  activity_nonneg G _ := ((cappedSetting hk hS).activity_pos (β - 1) G).le
  mass_le T hT := by
    have h := mass_le_of_chance_le (weight_nonneg β Q H _) (hrare T)
    have e : ∏ G ∈ T, (cappedSetting hk hS).activity (β - 1) G =
        ∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G)) :=
      Finset.prod_congr rfl fun G hG ↦ activity_setting hk hS.base
        (allGroups M (cylinder Q H H)) (isAllowed_of_mem_allGroups hk hS) (β - 1) (hT hG)
    rw [e]
    exact h

/-! ## 8. What is seen, in the two languages -/

/-- The groups of an interface contain all its walls, each of them once. -/
theorem load_wallsOf (U : Finset (Site (k + 1))) (v : Walls.Cell k) :
    (Groups.load Groups.plaqs (wallsOf U) v : ℝ) =
      ∑ G ∈ groupsOf U, (Groups.load Groups.plaqs G v : ℝ) := by
  classical
  have h₁ : wallsOf U = (groupsOf U).biUnion id := by
    ext b
    exact mem_wallsOf.trans Finset.mem_biUnion.symm
  have h₂ : Set.PairwiseDisjoint
      (↑(groupsOf U) : Set (Finset (Walls.Cell k → Walls.Col))) id := by
    intro G hG G' hG' hne
    refine Finset.disjoint_left.2 fun b hb hb' ↦ hne ?_
    exact group_eq_of_mem (Finset.mem_coe.1 hG) (Finset.mem_coe.1 hG') hb hb'
  have h₃ : ∑ b ∈ (groupsOf U).biUnion id, Groups.plaqs b v =
      ∑ G ∈ groupsOf U, ∑ b ∈ G, Groups.plaqs b v := Finset.sum_biUnion h₂
  have h₄ : Groups.load Groups.plaqs (wallsOf U) v =
      ∑ G ∈ groupsOf U, Groups.load Groups.plaqs G v := by
    rw [h₁]
    exact h₃
  rw [h₄, Nat.cast_sum]

/-- If there is nothing outside the set `B` of cells, one can look at the cells in `B` only. -/
theorem sum_seen_le {N : Walls.Cell k → ℝ} (hN : ∀ v, 0 ≤ N v) {B : Finset (Walls.Cell k)}
    (h₀ : ∀ v, v ∉ B → N v = 0) (J W : Finset (Walls.Cell k)) :
    ∑ u ∈ J, ∑ v ∈ W, (1 + N v) * Real.exp (-dist u v) ≤
      nearBound k * J.card + ∑ u ∈ J, ∑ v ∈ B, (1 + N v) * Real.exp (-dist u v) := by
  have key : ∀ u : Walls.Cell k, ∑ v ∈ W, (1 + N v) * Real.exp (-dist u v) ≤
      nearBound k + ∑ v ∈ B, (1 + N v) * Real.exp (-dist u v) := by
    intro u
    have h₁ : ∑ v ∈ W, (1 + N v) * Real.exp (-dist u v) =
        ∑ v ∈ W, Real.exp (-dist u v) + ∑ v ∈ W, N v * Real.exp (-dist u v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have h₂ : ∑ v ∈ W.filter (fun v ↦ v ∈ B), N v * Real.exp (-dist u v) =
        ∑ v ∈ W, N v * Real.exp (-dist u v) := by
      refine Finset.sum_filter_of_ne fun v _ hv ↦ ?_
      by_contra h
      exact hv (by rw [h₀ v h, zero_mul])
    have h₃ : ∑ v ∈ W.filter (fun v ↦ v ∈ B), N v * Real.exp (-dist u v) ≤
        ∑ v ∈ B, N v * Real.exp (-dist u v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ (Finset.mem_filter.1 hv).2)
        fun v _ _ ↦ mul_nonneg (hN v) (Real.exp_pos _).le
    have h₄ : ∑ v ∈ B, N v * Real.exp (-dist u v) ≤
        ∑ v ∈ B, (1 + N v) * Real.exp (-dist u v) :=
      Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h₅ := (nearBound_spec k).2.1 u W
    linarith
  refine (Finset.sum_le_sum fun u _ ↦ key u).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (J.card : ℝ)]

/-- What is seen of an interface, compared with the load in `Ising/Typical`. -/
theorem seen_le_load (hk : 2 ≤ k) (hS : Sizes k L H M Q) (hU : U ∈ capped M (cylinder Q H H))
    (J W : Finset (Walls.Cell k)) :
    seen U J W ≤ nearBound k * J.card + (cappedSetting hk hS).load (groupsOf U) J := by
  have h₀ : ∀ v, v ∉ wideBox k L → (Groups.load Groups.plaqs (wallsOf U) v : ℝ) = 0 := by
    intro v hv
    rw [load_wallsOf]
    refine Finset.sum_eq_zero fun G hG ↦ ?_
    have h : Groups.load Groups.plaqs G v = 0 := by
      by_contra h
      exact hv (mem_wideBox_of_load hk hS.base (isAllowed_of_mem hk hS hU hG) h)
    rw [h, Nat.cast_zero]
  have h₁ := sum_seen_le (N := fun v ↦ (Groups.load Groups.plaqs (wallsOf U) v : ℝ))
    (fun v ↦ Nat.cast_nonneg _) h₀ J W
  have h₂ : (cappedSetting hk hS).load (groupsOf U) J = ∑ u ∈ J, ∑ v ∈ wideBox k L,
      (1 + ∑ G ∈ groupsOf U, (Groups.load Groups.plaqs G v : ℝ)) * Real.exp (-dist u v) := rfl
  have h₃ : ∑ u ∈ J, ∑ v ∈ wideBox k L,
      (1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ)) * Real.exp (-dist u v) =
        (cappedSetting hk hS).load (groupsOf U) J := by
    rw [h₂]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [load_wallsOf]
  rw [← h₃]
  exact h₁

theorem support_eq (hk : 2 ≤ k) (hS : Sizes k L H M Q) (hG : IsAllowed Q M G) :
    (cappedSetting hk hS).support G = cellsNear G := by
  ext v
  have h₁ : v ∈ (cappedSetting hk hS).support G ↔
      v ∈ wideBox k L ∧ Groups.load Groups.plaqs G v ≠ 0 := Finset.mem_filter
  have h₂ : v ∈ cellsNear G ↔ ∃ b ∈ G, v ∈ Groups.support b := Finset.mem_biUnion
  rw [h₁, h₂]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨b, hb, hv⟩ := exists_near_of_load hG h
    exact ⟨b, hb, (Groups.mem_support (hG.separate.1 b hb).config).2 hv⟩
  · rintro ⟨b, hb, hv⟩
    have h := load_ne_zero_of_near hG hb
      ((Groups.mem_support (hG.separate.1 b hb).config).1 hv)
    exact ⟨mem_wideBox_of_load hk hS.base hG h, h⟩

/-- An interface is typical if its groups are a typical family in the sense of `Ising/Typical`. -/
theorem isTypical_of_setting (hk : 2 ≤ k) (hS : Sizes k L H M Q)
    (hU : U ∈ capped M (cylinder Q H H)) {m r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {𝒥 : Finset (Finset (Walls.Cell k))}
    (hT : (cappedSetting hk hS).IsTypical m r s 𝒥 (groupsOf U)) : IsTypical m r s 𝒥 U := by
  classical
  have hall : ∀ G ∈ groupsOf U, IsAllowed Q M G := fun G hG ↦ isAllowed_of_mem hk hS hU hG
  have hseen : ∀ J : Finset (Walls.Cell k), (cappedSetting hk hS).load (groupsOf U) J ≤
      (cappedSetting hk hS).c * (J.card + s) →
        ∀ W, seen U J W ≤ seenBound k * (J.card + s) := by
    intro J hJ W
    have h₁ := seen_le_load hk hS hU J W
    have h₂ : (cappedSetting hk hS).c = nearBound k * (1 + 3 * 3 ^ k) := by
      have h : (cappedSetting hk hS).c = nearBound k * (1 + 2 * (3 / 2 * 3 ^ k)) := rfl
      rw [h]
      ring
    have h₃ : seenBound k = nearBound k * (2 + 3 * 3 ^ k) := rfl
    have h₄ := mul_nonneg (nearBound_spec k).1.le hs
    rw [h₂] at hJ
    rw [h₃]
    linarith
  refine ⟨fun G hG ↦ ?_, fun u ↦ ?_, fun J hJ ↦ hseen J (hT.load_le J hJ), fun G hG ↦ ?_⟩
  · have h : (((groupExcess G).toNat : ℕ) : ℝ) ≤ m := hT.size_le G hG
    rwa [cast_toNat (hall G hG)] at h
  · by_cases hu : u ∈ wideBox k L
    · have h : ∑ G ∈ groupsOf U, (if Groups.GroupAround G u then
          (((groupExcess G).toNat : ℕ) : ℝ) else 0) ≤ r := hT.around_le u hu
      rw [Finset.sum_filter]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun G hG ↦ ?_)) h
      by_cases hGu : Groups.GroupAround G u
      · rw [ite_eq_left hGu, ite_eq_left hGu, cast_toNat (hall G hG)]
      · rw [ite_eq_right hGu, ite_eq_right hGu]
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun G hG ↦ ?_)) hr
      have h := Finset.mem_filter.1 hG
      exact absurd (mem_wideBox_of_around hk hS.base (hall G h.1) h.2) hu
  · have h := hT.load_support_le G hG
    rw [support_eq hk hS (hall G hG)] at h
    exact hseen _ h

/-! ## 9. An interface is rarely not typical -/

/-- **An interface is rarely not typical.** -/
theorem exists_chance_not_typical_le (hk : 2 ≤ k) (hrare : RareGroups k) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L H M : ℕ) (Q : Finset (Site k)), Sizes k L H M Q →
      ∀ m r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ 𝒥 : Finset (Finset (Walls.Cell k)),
        chance (capped M (cylinder Q H H)) (surfaceWeight β Q H)
            (fun U ↦ ¬ IsTypical m r s 𝒥 U) ≤
          (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (-((β - 1) / 2 * m)) +
            (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (1 - (β - 1) / 4 * r) +
            (𝒥.card : ℝ) * Real.exp (-((β - 1) / 2 * s)) +
            (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (1 - (β - 1) / 2 * s) := by
  obtain ⟨β₁, hrare⟩ := hrare
  obtain ⟨b₀, hfew⟩ := exists_fewGroups hk
  refine ⟨max β₁ (max (b₀ + 1) 5), fun β hβ L H M Q hS m r s hr hs 𝒥 ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : b₀ + 1 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ₃ : 5 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hw := weight_nonneg β Q H (capped M (cylinder Q H H))
  have hfew' : (cappedSetting hk hS).FewGroups (β - 1) :=
    hfew (β - 1) (by linarith) L M Q hS.base (allGroups M (cylinder Q H H))
      (isAllowed_of_mem_allGroups hk hS)
  have h₁ := (cappedSetting hk hS).mass_not_typical_le (by linarith : 4 ≤ β - 1) hfew'
    (isRare hk hS (hrare β hβ₁ L H M Q hS)) m r hs 𝒥
  have e : (cappedSetting hk hS).cells.card = (L + 2) ^ k := card_wideBox k L
  rw [e] at h₁
  refine chance_le_of_mass_le hw (by positivity) (le_trans ?_ h₁)
  exact Typical.mass_mono hw fun U hU hT hT' ↦ hT (isTypical_of_setting hk hS hU hr hs hT')

/-! ## 10. The sizes -/

theorem one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  refine (Real.le_log_iff_exp_le (by linarith)).2 ?_
  have h := Real.exp_one_lt_d9
  linarith

theorem cells_le_exp (k : ℕ) {L : ℕ} (hL : (3 : ℝ) ≤ L) :
    (((L + 2) ^ k : ℕ) : ℝ) ≤ Real.exp (2 * k * Real.log L) := by
  have hL₀ : (0 : ℝ) < L := by linarith
  have h₁ : (L : ℝ) + 2 ≤ Real.exp (2 * Real.log L) := by
    have h := mul_le_mul_of_nonneg_right hL hL₀.le
    rw [two_mul, Real.exp_add, Real.exp_log hL₀]
    linarith
  have h₂ : Real.exp (2 * k * Real.log L) = Real.exp (2 * Real.log L) ^ k := by
    rw [← Real.exp_natCast_mul]
    refine congrArg Real.exp ?_
    ring
  rw [h₂, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
  push_cast
  exact h₁

/-- The four terms of `exists_chance_not_typical_le`, for a side with the logarithm `l`. -/
theorem four_terms_le {k : ℕ} {l β r a N n : ℝ} (hl : 1 ≤ l) (hβ : 1 ≤ β) (ha : 4 * a + 1 ≤ β)
    (hr : l ≤ r) (hN : N ≤ Real.exp (2 * k * l)) (hn : n ≤ Real.exp (l * a)) :
    N * Real.exp (-((β - 1) / 2 * l)) + N * Real.exp (1 - (β - 1) / 4 * r) +
        n * Real.exp (-((β - 1) / 2 * l)) + N * Real.exp (1 - (β - 1) / 2 * l) ≤
      Real.exp (l * (2 * k + 4 - β / (2 * k + 4))) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (β - 1) / 4 := ⟨_, rfl⟩
  have hg₀ : 0 ≤ g := by linarith
  have hl₀ : 0 ≤ l := by linarith
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h₁ : 0 ≤ g * l := mul_nonneg hg₀ hl₀
  have h₂ : 0 ≤ (k : ℝ) * l := mul_nonneg hk₀ hl₀
  have h₃ : g * l ≤ g * r := mul_le_mul_of_nonneg_left hr hg₀
  have h₄ : l * a ≤ l * g := mul_le_mul_of_nonneg_left (by linarith) hl₀
  have key : ∀ x y z : ℝ, x ≤ Real.exp y → y + z ≤ l * (2 * k + 1 - g) →
      x * Real.exp z ≤ Real.exp (l * (2 * k + 1 - g)) := by
    intro x y z hx hy
    calc x * Real.exp z ≤ Real.exp y * Real.exp z :=
          mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ = Real.exp (y + z) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (l * (2 * k + 1 - g)) := Real.exp_le_exp.2 hy
  have e₁ : (β - 1) / 2 = 2 * g := by linarith
  rw [e₁, ← hg]
  have t₁ := key N (2 * k * l) (-(2 * g * l)) hN (by linarith)
  have t₂ := key N (2 * k * l) (1 - g * r) hN (by linarith)
  have t₃ := key n (l * a) (-(2 * g * l)) hn (by linarith)
  have t₄ := key N (2 * k * l) (1 - 2 * g * l) hN (by linarith)
  have h₅ : (4 : ℝ) ≤ Real.exp (2 * l) := by
    have h : (2 : ℝ) ≤ Real.exp l := by
      have h' := Real.add_one_le_exp l
      linarith
    have h' := mul_le_mul h h zero_le_two (Real.exp_pos l).le
    rw [two_mul, Real.exp_add]
    linarith
  have h₆ : β / (2 * k + 4) ≤ β / 4 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = β / (2 * k + 4) := ⟨_, rfl⟩
  rw [← ht] at h₆ ⊢
  have h₇ : 2 * l + l * (2 * k + 1 - g) ≤ l * (2 * k + 4 - t) := by
    have h : 2 * (k : ℝ) + 3 - g ≤ 2 * k + 4 - t := by linarith
    have h' := mul_le_mul_of_nonneg_left h hl₀
    linarith
  calc N * Real.exp (-(2 * g * l)) + N * Real.exp (1 - g * r) +
        n * Real.exp (-(2 * g * l)) + N * Real.exp (1 - 2 * g * l)
      ≤ 4 * Real.exp (l * (2 * k + 1 - g)) := by linarith
    _ ≤ Real.exp (2 * l) * Real.exp (l * (2 * k + 1 - g)) :=
        mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
    _ = Real.exp (2 * l + l * (2 * k + 1 - g)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (l * (2 * k + 4 - t)) := Real.exp_le_exp.2 h₇

/-- **The class of typical interfaces.**  Its members stay within `C * log L / 4` of the level, it
is closed under the removal of a group, and an interface is seldom not in it.  The constant `c`
depends on the dimension only.  The number of the sets in `𝒥` may be any power of `L`, with an
exponent that depends on `C`, since `β` is chosen after `C`. -/
theorem exists_typicalInterfaces (hk : 2 ≤ k) (hrare : RareGroups k) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ → ℝ, AtScales fun C β L ↦ ∀ (Q : Finset (Site k)) (H : ℕ)
      (𝒥 : Finset (Finset (Walls.Cell k))), Sizes k L H L Q → (𝒥.card : ℝ) ≤ (L : ℝ) ^ a C →
        (∀ U ∈ typicalInterfaces C L 𝒥 (cylinder Q H H), InSlab (C * Real.log L / 4) U ∧
          ∀ G ∈ groupsOf U, remove U G ∈ typicalInterfaces C L 𝒥 (cylinder Q H H)) ∧
        chance (capped L (cylinder Q H H)) (surfaceWeight β Q H)
            (fun U ↦ U ∉ typicalInterfaces C L 𝒥 (cylinder Q H H)) ≤
          (L : ℝ) ^ (c - β / c) := by
  obtain ⟨β₀, hβ₀⟩ := exists_chance_not_typical_le hk hrare
  refine ⟨2 * k + 4, by positivity, fun a ↦ ?_⟩
  unfold AtScales
  refine (Filter.eventually_ge_atTop (16 : ℝ)).mono fun C hC ↦ ?_
  refine ((Filter.eventually_ge_atTop β₀).and
    (Filter.eventually_ge_atTop (max 1 (4 * a C + 1)))).mono fun β hβ ↦ ?_
  refine (Filter.eventually_ge_atTop (3 : ℕ)).mono fun L hL ↦ ?_
  intro Q H 𝒥 hS h𝒥
  obtain ⟨hβ₁, hβ₂⟩ := hβ
  have hβ₃ : 1 ≤ β := (le_max_left _ _).trans hβ₂
  have hβ₄ : 4 * a C + 1 ≤ β := (le_max_right _ _).trans hβ₂
  have hL₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl : 1 ≤ Real.log L := one_le_log hL₃
  have hCl : 16 * Real.log L ≤ C * Real.log L :=
    mul_le_mul_of_nonneg_right hC (zero_le_one.trans hl)
  refine ⟨fun U hU ↦ ⟨?_, fun G hG ↦ remove_mem hk hS hU hG⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_typicalInterfaces.1 hU
    intro x hx
    obtain ⟨h₃, h₄⟩ := h₂.inSlab hk (flat_of_mem_capped h₁) x hx
    exact ⟨by linarith, by linarith⟩
  · have h₁ : ∀ U ∈ capped L (cylinder Q H H), U ∉ typicalInterfaces C L 𝒥 (cylinder Q H H) →
        ¬ IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 U :=
      fun U hU h h' ↦ h (mem_typicalInterfaces.2 ⟨hU, h'⟩)
    refine (chance_mono (weight_nonneg β Q H _) h₁).trans ?_
    refine (hβ₀ β hβ₁ L H L Q hS (Real.log L) (C * Real.log L / 8 - 1) (Real.log L)
      (by linarith) (by linarith) 𝒥).trans ?_
    rw [Real.rpow_def_of_pos hL₀] at h𝒥 ⊢
    exact four_terms_le hl hβ₃ hβ₄ (by linarith) (cells_le_exp k hL₃) h𝒥

end ColdIsing.TypicalInterfaces
