/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.GroupHeights
public import ColdIsingPlusStart.Ising.HeightByGroups
public import ColdIsingPlusStart.Ising.InterfacesRelax

/-!
# The interfaces with small groups are the families of allowed groups

The base `Q` lies in a box of side `L`, from each cell outside `Q` a straight line leads to infinity
outside `Q`, and `8 * L * M ≤ H`.  A set of walls is *allowed* if it is one group by itself, if its
walls are connected, have no common vertices and are flat outside `Q`, and if its excess is at most
`M`.

* `isAllowed_of_mem`, `farApart_of_mem`: the groups of an interface in `capped M` are allowed, and
  no two of them are close.
* `exists_capped`: **every finite set of allowed groups, no two of which are close, is the set of
  the groups of an interface in `capped M`.**
* `site_bounds`: at most `L + 1` groups are around a cell, so these interfaces stay within
  `2 * L * M` of their level, far away from the ends of the cylinder.
* `capped_remove`: groups can be removed; `joining`: and groups that are not close can be added.
* `remove_mem_flatInterfaces`: an interface with larger groups stays in the cylinder when walls are
  removed, if the result lies in the slab of height `H / 2 + 1`.
* `groupsRelax_of_removal`: so the groups relax, by `Removal` and `Influence` alone.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site)

variable {k L H M : ℕ} {Q : Finset (Site k)} {U : Finset (Site (k + 1))}
  {G G' : Finset (Walls.Cell k → Walls.Col)}

/-- The groups that can stand over the base `Q`, with excess at most `M`. -/
structure IsAllowed (Q : Finset (Site k)) (M : ℕ) (G : Finset (Walls.Cell k → Walls.Col)) :
    Prop where
  std : Groups.IsStd Groups.plaqs (Groups.root k) G
  separate : Groups.Separate G
  connected : ∀ b ∈ G, Walls.IsInterface b
  outside : ∀ b ∈ G, ∀ x, x ∉ Q → b x = Walls.flat 0
  cap : groupExcess G ≤ M

/-! ## 1. The groups of an interface are allowed -/

theorem mem_cylinder {p q : ℕ} {y : Site (k + 1)} :
    y ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ y 0 ∧ y 0 < q) ∧ (Fin.tail y : Site k) ∈ Q := by
  unfold cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨z, x⟩, h, e⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 h
    rw [← e]
    exact ⟨Finset.mem_Ico.1 h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(y 0, Fin.tail y), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h₁, h₂⟩,
      Fin.cons_self_tail y⟩

theorem flat_of_mem_capped (hU : U ∈ capped M (cylinder Q H H)) :
    U ∈ flatInterfaces (cylinder Q H H) :=
  (Finset.mem_filter.1 hU).1

/-- The walls of an interface in the cylinder are flat outside the base. -/
theorem flat_outside (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    (hU : U ∈ flatInterfaces (cylinder Q H H)) :
    ∀ b ∈ wallsOf U, ∀ x, x ∉ Q → b x = Walls.flat 0 := by
  obtain ⟨h₁, h₂, -⟩ := walls_of_interface hk hU
  refine Groups.flat_outside_of_connected hk h₁ (hQ.connected hk) fun x hx ↦ ?_
  rw [h₂]
  funext z
  refine columns_iff.2 fun h ↦ hx ?_
  exact (mem_cylinder.1 (((mem_flatInterfaces hk).1 hU).1 h)).2

/-- If the walls are flat outside the base, then the interface lies over the base. -/
theorem tail_mem_base (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ)
    (hout : ∀ b ∈ wallsOf U, ∀ x, x ∉ Q → b x = Walls.flat 0) {y : Site (k + 1)} (hy : y ∈ U) :
    (Fin.tail y : Site k) ∈ Q := by
  obtain ⟨h₁, h₂, -⟩ := walls_of_interface hk hU
  by_contra hcon
  have h₃ : ∀ b ∈ wallsOf U, b (Fin.tail y) = Walls.flat 0 := fun b hb ↦ hout b hb _ hcon
  have h₄ : Groups.conf (wallsOf U) (Fin.tail y) = Walls.flat 0 := by
    rw [Groups.conf_of_regular (Walls.facts_of_two_le hk) h₁ (x := Fin.tail y)
      fun b hb ↦ ⟨0, h₃ b hb⟩]
    refine congrArg Walls.flat (Finset.sum_eq_zero fun b hb ↦ ?_)
    rw [h₃ b hb]
    exact Walls.Compose.height_flat 0
  rw [h₂] at h₄
  have e : (Fin.cons (y 0) (Fin.tail y) : Site (k + 1)) = y := Fin.cons_self_tail y
  exact columns_iff.1 (congrFun h₄ (y 0)) ((congrArg (fun t ↦ t ∈ U) e).mpr hy)

theorem eight_le (hQ : Sizes k L H M Q) : 8 ≤ H := by
  have h : 1 ≤ L * M := Nat.mul_pos hQ.side hQ.cap
  calc 8 = 8 * 1 := rfl
    _ ≤ 8 * (L * M) := Nat.mul_le_mul_left 8 h
    _ = 8 * L * M := (mul_assoc 8 L M).symm
    _ ≤ H := hQ.room

/-- **Removing walls, without a bound on the groups.**  If the result stays in the slab of height
`H / 2 + 1`, then it is an interface in the cylinder. -/
theorem remove_mem_flatInterfaces (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    (hU : U ∈ flatInterfaces (cylinder Q H H)) (A : Finset (Walls.Cell k → Walls.Col))
    (h : InSlab ((H : ℝ) / 2 + 1) (remove U A)) :
    remove U A ∈ flatInterfaces (cylinder Q H H) := by
  classical
  have hi := isInterface_remove hk hU A
  have hself : remove U A ∈ flatInterfaces (remove U A) :=
    (mem_flatInterfaces hk).2 ⟨Finset.Subset.refl _, hi⟩
  have hout : ∀ b ∈ wallsOf (remove U A), ∀ x, x ∉ Q → b x = Walls.flat 0 := by
    intro b hb
    rw [wallsOf_remove hk hU A] at hb
    exact flat_outside hk hQ hU b (Finset.sdiff_subset hb)
  refine (mem_flatInterfaces hk).2 ⟨fun y hy ↦ ?_, hi⟩
  obtain ⟨h₁, h₂⟩ := h y hy
  have h₃ : (8 : ℝ) ≤ H := by exact_mod_cast eight_le hQ
  refine mem_cylinder.2 ⟨⟨(Int.cast_le (R := ℝ)).1 ?_, (Int.cast_lt (R := ℝ)).1 ?_⟩,
    tail_mem_base hk hself hout hy⟩
  · rw [Int.cast_neg, Int.cast_natCast]
    linarith
  · rw [Int.cast_natCast]
    linarith

theorem isAllowed_of_mem (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    (hU : U ∈ capped M (cylinder Q H H)) (hG : G ∈ groupsOf U) : IsAllowed Q M G := by
  have hflat := flat_of_mem_capped hU
  obtain ⟨h₁, -, h₃⟩ := walls_of_interface hk hflat
  have hsub := (mem_groupsOf.1 hG).subset
  exact ⟨(mem_groupsOf.1 hG).isStd (Groups.one_le_root hk), h₁.subset hsub,
    fun b hb ↦ (h₃ b (hsub hb)).2, fun b hb ↦ flat_outside hk hQ hflat b (hsub hb),
    (Finset.mem_filter.1 hU).2 G hG⟩

theorem farApart_of_mem (hk : 2 ≤ k) (hG : G ∈ groupsOf U) (hG' : G' ∈ groupsOf U)
    (hne : G ≠ G') : Groups.FarApart Groups.plaqs (Groups.root k) G G' :=
  (mem_groupsOf.1 hG).farApart (Groups.one_le_root hk) (mem_groupsOf.1 hG') hne

/-! ## 2. Such an interface stays near its level -/

/-- At most `L + 1` groups are around a cell of the base. -/
theorem card_around_le (hk : 2 ≤ k) (hQ : Q ⊆ cube k L) {F : Finset (Walls.Cell k → Walls.Col)}
    (hF : ∀ G, Groups.IsGroup Groups.plaqs (Groups.root k) F G → IsAllowed Q M G)
    {u : Walls.Cell k} (hu : u ∈ Q) {𝒢 : Finset (Finset (Walls.Cell k → Walls.Col))}
    (h𝒢 : ∀ G ∈ 𝒢, Groups.IsGroup Groups.plaqs (Groups.root k) F G ∧ Groups.GroupAround G u) :
    𝒢.card ≤ L + 1 := by
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hbox : ∀ x ∈ Q, ∀ j, 1 ≤ x j ∧ x j ≤ (L : ℤ) := fun x hx ↦ mem_cube.1 (hQ hx)
  -- each group has a cell on the line from `u` in the direction `i`
  have h₁ : ∀ G : Finset (Walls.Cell k → Walls.Col), ∃ n : ℕ, G ∈ 𝒢 →
      ∃ b ∈ G, Groups.plaqs b (u + (Pi.single i (n : ℤ) : Walls.Cell k)) ≠ 0 := by
    intro G
    by_cases hG : G ∈ 𝒢
    · obtain ⟨n, -, hn⟩ := Groups.exists_on_line hk (hF G (h𝒢 G hG).1).separate.1 (h𝒢 G hG).2 i
        (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      rw [one_mul] at hn
      refine ⟨n, fun _ ↦ ?_⟩
      by_contra hcon
      refine hn (Finset.sum_eq_zero fun b hb ↦ ?_)
      by_contra hb'
      exact hcon ⟨b, hb, hb'⟩
    · exact ⟨0, fun h ↦ absurd h hG⟩
  choose f hf using h₁
  have h₂ : ∀ G ∈ 𝒢, f G ∈ Finset.range (L + 1) := by
    intro G hG
    obtain ⟨b, hb, hn⟩ := hf G hG
    have hG' := hF G (h𝒢 G hG).1
    have h₃ := Groups.near_in_box hk hbox (hG'.outside b hb)
      ((Groups.plaqs_ne_zero (hG'.separate.1 b hb).config).1 hn) i
    rw [Pi.add_apply, Pi.single_eq_same] at h₃
    have h₄ := (hbox u hu i).1
    refine Finset.mem_range.2 ?_
    omega
  have h₃ : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, f G = f G' → G = G' := by
    intro G hG G' hG' e
    by_contra hne
    obtain ⟨b, hb, hn⟩ := hf G hG
    obtain ⟨b', hb', hn'⟩ := hf G' hG'
    rw [← e] at hn'
    have h := (h𝒢 G hG).1.farApart (Groups.one_le_root hk) (h𝒢 G' hG').1 hne b hb b' hb' _ _ hn hn'
    have h₄ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb hn)
    have h₅ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb' hn')
    rw [dist_self] at h
    linarith
  have h₄ := Finset.card_le_card_of_injOn (s := 𝒢) (t := Finset.range (L + 1)) f
    (fun G hG ↦ Finset.mem_coe.2 (h₂ G (Finset.mem_coe.1 hG)))
    fun G hG G' hG' e ↦ h₃ G (Finset.mem_coe.1 hG) G' (Finset.mem_coe.1 hG') e
  rwa [Finset.card_range] at h₄

/-- An interface with allowed groups lies over `Q` and within `2 * L * M` of its level. -/
theorem site_bounds (hk : 2 ≤ k) (hQ : Sizes k L H M Q) (hU : Walls.IsInterface (columns U))
    (hG : ∀ G ∈ groupsOf U, IsAllowed Q M G) {y : Site (k + 1)} (hy : y ∈ U) :
    (Fin.tail y : Site k) ∈ Q ∧ -((2 * L * M : ℕ) : ℤ) ≤ y 0 ∧
      y 0 + 1 ≤ ((2 * L * M : ℕ) : ℤ) := by
  classical
  have hint : U ∈ flatInterfaces U := (mem_flatInterfaces hk).2 ⟨Finset.Subset.refl U, hU⟩
  obtain ⟨h₁, h₂, h₃⟩ := walls_of_interface hk hint
  have hout : ∀ b ∈ wallsOf U, ∀ x, x ∉ Q → b x = Walls.flat 0 := by
    intro b hb
    obtain ⟨G, hG', hbG⟩ := mem_wallsOf.1 hb
    exact (hG G hG').outside b hbG
  have hne : Groups.conf (wallsOf U) (Fin.tail y) (y 0) ≠ Walls.flat 0 (y 0) := by
    rw [h₂]
    intro h
    have e : (Fin.cons (y 0) (Fin.tail y) : Site (k + 1)) = y := Fin.cons_self_tail y
    exact columns_iff.1 h ((congrArg (fun t ↦ t ∈ U) e).mpr hy)
  have hyQ : (Fin.tail y : Site k) ∈ Q := tail_mem_base hk hint hout hy
  refine ⟨hyQ, ?_⟩
  have h₅ := Groups.height_bounds hk h₁ (fun b hb ↦ (h₃ b hb).2) hne
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢, 𝒢 = (Groups.groupsIn (wallsOf U)).filter
      fun G ↦ Groups.GroupAround G (Fin.tail y) := ⟨_, rfl⟩
  rw [← h𝒢] at h₅
  have hmem : ∀ G ∈ 𝒢, Groups.IsGroup Groups.plaqs (Groups.root k) (wallsOf U) G ∧
      Groups.GroupAround G (Fin.tail y) := by
    intro G hG'
    rw [h𝒢] at hG'
    exact ⟨Groups.mem_groupsIn.1 (Finset.mem_filter.1 hG').1, (Finset.mem_filter.1 hG').2⟩
  have hcard := card_around_le hk hQ.base (fun G hG' ↦ hG G (mem_groupsOf.2 hG')) hyQ hmem
  have hsum : ∑ G ∈ 𝒢, ∑ b ∈ G, Walls.excess b ≤ ((2 * L * M : ℕ) : ℤ) := by
    calc ∑ G ∈ 𝒢, ∑ b ∈ G, Walls.excess b ≤ ∑ _G ∈ 𝒢, (M : ℤ) :=
          Finset.sum_le_sum fun G hG' ↦ (hG G (mem_groupsOf.2 (hmem G hG').1)).cap
      _ = ((𝒢.card * M : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ((2 * L * M : ℕ) : ℤ) := by
          refine Nat.cast_le.2 (Nat.mul_le_mul_right M (hcard.trans ?_))
          have h₆ := hQ.side
          omega
  exact ⟨(neg_le_neg hsum).trans h₅.1, h₅.2.trans hsum⟩

theorem two_mul_le (hQ : Sizes k L H M Q) : 2 * L * M * 4 ≤ H := by
  have h := hQ.room
  have e : 2 * L * M * 4 = 8 * L * M := by ring
  rw [e]
  exact h

/-- The interfaces in `capped M` stay away from the ends of the cylinder. -/
theorem inSlab_of_mem (hk : 2 ≤ k) (hQ : Sizes k L H M Q) (hU : U ∈ capped M (cylinder Q H H)) :
    InSlab ((H : ℝ) / 2 + 1) U := by
  intro y hy
  obtain ⟨-, h₁, h₂⟩ := site_bounds hk hQ ((mem_flatInterfaces hk).1 (flat_of_mem_capped hU)).2
    (fun G hG ↦ isAllowed_of_mem hk hQ hU hG) hy
  have h₃ : (((2 * L * M : ℕ) : ℤ) : ℝ) * 4 ≤ (H : ℝ) := by
    have h := two_mul_le hQ
    exact_mod_cast h
  have h₄ : -(((2 * L * M : ℕ) : ℤ) : ℝ) ≤ ((y 0 : ℤ) : ℝ) := by
    rw [← Int.cast_neg]
    exact Int.cast_le.2 h₁
  have h₅ : ((y 0 : ℤ) : ℝ) + 1 ≤ (((2 * L * M : ℕ) : ℤ) : ℝ) := by
    rw [← Int.cast_one, ← Int.cast_add]
    exact Int.cast_le.2 h₂
  have h₆ : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  constructor <;> linarith

/-! ## 3. Families of allowed groups -/

/-- An interface with allowed groups is in `capped M`. -/
theorem mem_capped_of_allowed (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    (hU : Walls.IsInterface (columns U)) (hG : ∀ G ∈ groupsOf U, IsAllowed Q M G) :
    U ∈ capped M (cylinder Q H H) := by
  refine Finset.mem_filter.2 ⟨(mem_flatInterfaces hk).2 ⟨fun y hy ↦ ?_, hU⟩,
    fun G hG' ↦ (hG G hG').cap⟩
  obtain ⟨h₁, h₂, h₃⟩ := site_bounds hk hQ hU hG hy
  have h₄ : ((2 * L * M : ℕ) : ℤ) * 4 ≤ (H : ℤ) := by
    have h := two_mul_le hQ
    exact_mod_cast h
  have h₅ : (0 : ℤ) ≤ ((2 * L * M : ℕ) : ℤ) := Int.natCast_nonneg _
  exact mem_cylinder.2 ⟨⟨by linarith, by linarith⟩, h₁⟩

/-- **Every finite set of allowed groups, no two of which are close, is the set of the groups of an
interface in `capped M`.**  By `eq_of_groupsOf_eq` there is only one. -/
theorem exists_capped (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    {𝒢 : Finset (Finset (Walls.Cell k → Walls.Col))} (h₁ : ∀ G ∈ 𝒢, IsAllowed Q M G)
    (h₂ : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ≠ G' → Groups.FarApart Groups.plaqs (Groups.root k) G G') :
    ∃ V ∈ capped M (cylinder Q H H), groupsOf V = 𝒢 := by
  obtain ⟨a, ⟨⟨ha, hi⟩, hG⟩, -⟩ := Groups.existsUnique_of_groups hk
    (fun G hG ↦ ⟨(h₁ G hG).std, (h₁ G hG).separate, (h₁ G hG).connected⟩) h₂
  obtain ⟨V, hV, -⟩ := Columns.existsUnique_sites ha
  have hcol : columns V = a := (columns_eq V).trans hV
  have hgroups : groupsOf V = 𝒢 := by
    ext G
    rw [mem_groupsOf, ← hG G]
    unfold wallsOf
    rw [hcol]
  refine ⟨V, mem_capped_of_allowed hk hQ ?_ fun G hG' ↦ ?_, hgroups⟩
  · rw [hcol]
    exact hi
  · rw [hgroups] at hG'
    exact h₁ G hG'

/-- **A group can be removed.**  By `groupsOf_remove` the other groups stay as they are. -/
theorem capped_remove (hk : 2 ≤ k) (hQ : Sizes k L H M Q) (hU : U ∈ capped M (cylinder Q H H))
    (hG : G ∈ groupsOf U) : remove U G ∈ capped M (cylinder Q H H) := by
  classical
  have hflat := flat_of_mem_capped hU
  refine mem_capped_of_allowed hk hQ (isInterface_remove hk hflat G) fun A hA ↦ ?_
  rw [groupsOf_remove hk hflat hG] at hA
  exact isAllowed_of_mem hk hQ hU (Finset.mem_of_mem_erase hA)

theorem farApart_symm (h : Groups.FarApart Groups.plaqs (Groups.root k) G G') :
    Groups.FarApart Groups.plaqs (Groups.root k) G' G := by
  intro b hb b' hb' u u' hu hu'
  rw [add_comm, dist_comm]
  exact h b' hb' b hb u' u hu' hu

/-- **Two groups that are not close can be added together.** -/
theorem joining (hk : 2 ≤ k) : Joining k := by
  classical
  intro L H M Q hQ U hU U' hU' 𝒮 G G' e e' _ hfar
  have h₁ : ∀ A, A = G ∨ A ∈ 𝒮 → A ∈ groupsOf U := fun A hA ↦ by
    rw [e]
    exact Finset.mem_insert.2 hA
  have h₂ : ∀ A, A = G' ∨ A ∈ 𝒮 → A ∈ groupsOf U' := fun A hA ↦ by
    rw [e']
    exact Finset.mem_insert.2 hA
  refine exists_capped hk hQ (fun A hA ↦ ?_) fun A hA B hB hne ↦ ?_
  · rcases Finset.mem_insert.1 hA with hA | hA
    · exact isAllowed_of_mem hk hQ hU (h₁ A (Or.inl hA))
    · exact isAllowed_of_mem hk hQ hU' (h₂ A (Finset.mem_insert.1 hA))
  · rcases Finset.mem_insert.1 hA with hA | hA
    · rcases Finset.mem_insert.1 hB with hB | hB
      · exact absurd (hA.trans hB.symm) hne
      · rcases Finset.mem_insert.1 hB with hB | hB
        · rw [hA, hB]
          exact hfar
        · exact farApart_of_mem hk (h₁ A (Or.inl hA)) (h₁ B (Or.inr hB)) hne
    · rcases Finset.mem_insert.1 hB with hB | hB
      · rcases Finset.mem_insert.1 hA with hA | hA
        · rw [hA, hB]
          exact farApart_symm hfar
        · exact farApart_of_mem hk (h₁ A (Or.inr hA)) (h₁ B (Or.inl hB)) hne
      · exact farApart_of_mem hk (h₂ A (Finset.mem_insert.1 hA)) (h₂ B (Finset.mem_insert.1 hB)) hne

/-- **The groups relax**, for a base of dimension at least two. -/
theorem groupsRelax_of_removal (hk : 2 ≤ k) (hremoval : Removal k) (hinfluence : Influence k) :
    GroupsRelax k :=
  groupsRelax hk hremoval hinfluence (joining hk)

end ColdIsing.Frame
