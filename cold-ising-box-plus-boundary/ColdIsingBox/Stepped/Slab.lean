/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Removal
public import ColdIsingBox.Ising.GroupFamilies

/-!
# Stepped interfaces with small standard groups stay in the slab

Fix the base `b₀` and the standard walls `S` of the special group.  If the interface made by `b₀`
and `S` alone stays within `R` of the level, and every standard group is allowed (excess at most
`M`), then the whole interface stays within `R + 2 * L * M + 1` of the level.

* `low_compose`: walls that change heights by at most `E` are added to an interface within `R`.
* `exists_config`: every set of allowed standard groups, far from each other and from the special
  group, is the set of standard groups of an interface in `stepClass`.
* `stepClass_inSlab`: the interfaces of `stepClass` stay in the slab of height `H / 2 + 1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site Bond bd spins cost Escapes)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder InSlab IsAllowed Sizes groupExcess)

variable {k : ℕ} {g : Cell k → ℤ} {U : Finset (Site (k + 1))} {b₀ : Cell k → Col}
  {F S T : Finset (Cell k → Col)} {G : Finset (Cell k → Col)}

/-- The columns differ from the ground state only at heights within `R` of the level. -/
def Low (g : Cell k → ℤ) (R : ℕ) (a : Cell k → Col) : Prop :=
  ∀ x z, (R : ℤ) ≤ z ∨ z < -(R : ℤ) → a x z = flat (g x) z

/-- A flat column that agrees with the ground state away from the level is near the level. -/
theorem abs_le_of_flat {R : ℕ} (hR : 1 ≤ R) {t h : ℤ} (hh : h = 0 ∨ h = 1)
    (e : ∀ z, (R : ℤ) ≤ z ∨ z < -(R : ℤ) → flat t z = flat h z) : -(R : ℤ) ≤ t ∧ t ≤ R := by
  constructor
  · by_contra hcon
    have h₁ := e (-(R : ℤ) - 1) (Or.inr (by omega))
    rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_lt (by omega)] at h₁
    exact zero_ne_one h₁
  · by_contra hcon
    have h₁ := e R (Or.inl le_rfl)
    rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_le (by omega)] at h₁
    exact one_ne_zero h₁

theorem flat_far {R : ℕ} (hR : 1 ≤ R) {h z z' : ℤ} (hh : h = 0 ∨ h = 1)
    (hz : (R : ℤ) ≤ z ∧ (R : ℤ) ≤ z' ∨ z < -(R : ℤ) ∧ z' < -(R : ℤ)) : flat h z = flat h z' := by
  rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_le (by omega)]
  · rw [Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_lt (by omega)]

/-- **Adding standard walls to an interface near the level.**  The walls in `T` together change
heights by at most `E`; without them the interface is within `R` of the level. -/
theorem low_compose (P : Facts k) (hF : IsFamily g b₀ F) (hT : T ⊆ F) (hsep : Groups.Separate T)
    (h01 : ∀ x, g x = 0 ∨ g x = 1) {R E : ℕ} (hR : 1 ≤ R) (hE : 1 ≤ E)
    (hlowT : Low (fun _ ↦ 0) E (Groups.conf T)) (hlow : Low g R (compose b₀ (F \ T))) :
    Low g (R + E + 1) (compose b₀ F) := by
  intro x z hz
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hz
  by_cases hreg : ∀ b ∈ T, Regular (b x)
  · have h₁ := compose_of_regular_part P hF hT hreg
    have h₂ := Groups.conf_of_regular P hsep hreg
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ∑ b ∈ T, height (b x) := ⟨_, rfl⟩
    rw [← ht] at h₁ h₂
    have h₃ := abs_le_of_flat hE (t := t) (h := 0) (Or.inl rfl) fun w hw ↦ by
      have h := hlowT x w hw
      rwa [h₂] at h
    have e : compose b₀ F x z = compose b₀ (F \ T) x (z - t) := by
      rw [h₁]
      rfl
    rw [e, hlow x (z - t) (by omega)]
    exact flat_far hR (h01 x) (by omega)
  · obtain ⟨b, hbT, hirr⟩ : ∃ b ∈ T, ¬ Regular (b x) := by
      by_contra h
      exact hreg fun b hb ↦ by
        by_contra hb'
        exact h ⟨b, hb, hb'⟩
    have hnear := near_of_irregular P hirr
    have hbF : b ∈ insert b₀ F := Finset.mem_insert_of_mem (hT hbT)
    have h₀ : b₀ ∉ F := notMem_base P hF
    have hsub : insert b₀ (F \ T) ⊆ insert b₀ F := Finset.insert_subset_insert b₀ Finset.sdiff_subset
    have hne : ∀ c ∈ insert b₀ (F \ T), c ≠ b := by
      intro c hc e
      rcases Finset.mem_insert.1 hc with h | h
      · exact h₀ (by rw [← h, e]; exact hT hbT)
      · exact (Finset.mem_sdiff.1 h).2 (by rw [e]; exact hbT)
    have hr : ∀ c ∈ insert b₀ (F \ T), Regular (c x) := fun c hc ↦
      regular_other hF hbF (hsub hc) (hne c hc) hnear
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ∑ c ∈ insert b₀ (F \ T), height (c x) := ⟨_, rfl⟩
    have hcore : compose b₀ (F \ T) x = flat s := by
      rw [hs]
      exact compose_of_regular hr
    have hs' := abs_le_of_flat hR (t := s) (h := g x) (h01 x) fun w hw ↦ by
      have h := hlow x w hw
      rwa [hcore] at h
    have h₀' : (fun _ : Cell k ↦ flat 0) ∉ T := notMem_base P hsep.isFamily
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ∑ c ∈ T.erase b, height (c x) := ⟨_, rfl⟩
    have h₁ : compose b₀ F x = shift (s + t) (b x) := by
      rw [compose_near_bad P hF hbF hnear]
      have hsplit : (insert b₀ F).erase b = insert b₀ (F \ T) ∪ T.erase b := by
        ext c
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hcb, h | h⟩
          · exact Or.inl (Or.inl h)
          · by_cases hcT : c ∈ T
            · exact Or.inr ⟨hcb, hcT⟩
            · exact Or.inl (Or.inr ⟨h, hcT⟩)
        · rintro (h | ⟨hcb, hcT⟩)
          · refine ⟨hne c (Finset.mem_insert.2 (h.imp_right Finset.mem_sdiff.2)), ?_⟩
            exact h.imp_right And.left
          · exact ⟨hcb, Or.inr (hT hcT)⟩
      have hdis : Disjoint (insert b₀ (F \ T)) (T.erase b) := by
        rw [Finset.disjoint_left]
        intro c hc hcT
        have hcT' := (Finset.mem_erase.1 hcT).2
        rcases Finset.mem_insert.1 hc with h | h
        · exact h₀ (by rw [← h]; exact hT hcT')
        · exact (Finset.mem_sdiff.1 h).2 hcT'
      rw [hsplit, Finset.sum_union hdis, ← hs, ← ht]
    have h₂ : Groups.conf T x = shift t (b x) := by
      change compose (fun _ ↦ flat 0) T x = _
      rw [compose_near_bad P hsep.isFamily (Finset.mem_insert_of_mem hbT) hnear,
        Finset.erase_insert_of_ne (fun e ↦ h₀' (by rw [e]; exact hbT)),
        Finset.sum_insert (fun h ↦ h₀' (Finset.mem_erase.1 h).2), height_flat, zero_add, ← ht]
    have e : compose b₀ F x z = Groups.conf T x (z - s) := by
      rw [h₁, h₂]
      change b x (z - (s + t)) = b x (z - s - t)
      rw [sub_add_eq_sub_sub]
    rw [e, hlowT x (z - s) (by omega)]
    change flat 0 (z - s) = flat (g x) z
    rcases hz with hz | hz
    · rw [Walls.Compose.flat_of_le (by omega),
        Walls.Compose.flat_of_le (by rcases h01 x with h | h <;> omega)]
    · rw [Walls.Compose.flat_of_lt (by omega),
        Walls.Compose.flat_of_lt (by rcases h01 x with h | h <;> omega)]

/-! ## Allowed groups -/

variable {L H M R : ℕ} {Q : Finset (Site k)}

/-- The walls of a set of allowed groups, no two close, are those of a flat interface near the
level. -/
theorem allowed_union (hk : 2 ≤ k) (hQ : Sizes k L H M Q)
    {𝒯 : Finset (Finset (Cell k → Col))} (h₁ : ∀ G ∈ 𝒯, IsAllowed Q M G)
    (h₂ : ∀ G ∈ 𝒯, ∀ G' ∈ 𝒯, G ≠ G' → Groups.FarApart Groups.plaqs (Groups.root k) G G') :
    Groups.Separate (𝒯.biUnion id) ∧ Low (fun _ ↦ 0) (2 * L * M) (Groups.conf (𝒯.biUnion id)) := by
  obtain ⟨W, hW, e⟩ := Frame.exists_capped hk hQ h₁ h₂
  have hflat := Frame.flat_of_mem_capped hW
  have ew : Frame.wallsOf W = 𝒯.biUnion id := by
    ext b
    rw [Frame.mem_wallsOf, e, Finset.mem_biUnion]
    rfl
  obtain ⟨hs, hc, -⟩ := Frame.walls_of_interface hk hflat
  rw [ew] at hs hc
  refine ⟨hs, fun x z hz ↦ ?_⟩
  rw [hc]
  refine Frame.columns_iff.2 fun hmem ↦ ?_
  obtain ⟨-, h₃, h₄⟩ := Frame.site_bounds hk hQ
    ((Frame.mem_flatInterfaces hk).1 hflat).2 (fun G hG ↦ Frame.isAllowed_of_mem hk hQ hW hG) hmem
  rw [Fin.cons_zero] at h₃ h₄
  omega

/-- Walls of two sets that are not close have no common vertices. -/
theorem disjoint_of_farApart (hk : 2 ≤ k) {A B : Finset (Cell k → Col)}
    (h : Groups.FarApart Groups.plaqs (Groups.root k) A B) {a b : Cell k → Col} (ha : a ∈ A)
    (hb : b ∈ B) (hac : ∀ x, IsColumn (a x)) (hbc : ∀ x, IsColumn (b x)) :
    Disjoint (vset (bad a)) (vset (bad b)) := by
  refine Set.disjoint_left.2 fun v hv hv' ↦ ?_
  have hvv : v ∈ (Piece.cell v).verts := fun j ↦ ⟨le_rfl, by omega⟩
  have hn := (plaqs_ne_zero_of_column hac (u := v)).2 ⟨v, hv, hvv⟩
  have hn' := (plaqs_ne_zero_of_column hbc (u := v)).2 ⟨v, hv', hvv⟩
  have h₁ := h a ha b hb v v hn hn'
  have h₂ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) ha hn)
  have h₃ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb hn')
  rw [dist_self] at h₁
  linarith

/-! ## The class of interfaces with a given special group -/

/-- The interfaces in the long cylinder with the base `b₀`, the standard walls `S` in the special
group, and standard groups of excess at most `M`. -/
noncomputable def stepClass (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Finset (Finset (Site (k + 1))) :=
  (stepInterfaces g (cylinder Q H H)).filter fun U ↦
    baseWall g U = b₀ ∧ walls g U \ (stdGroups g U).biUnion id = S ∧
      ∀ G ∈ stdGroups g U, groupExcess G ≤ M

theorem mem_stepClass {U : Finset (Site (k + 1))} :
    U ∈ stepClass g Q H M b₀ S ↔ U ∈ stepInterfaces g (cylinder Q H H) ∧ baseWall g U = b₀ ∧
      walls g U \ (stdGroups g U).biUnion id = S ∧ ∀ G ∈ stdGroups g U, groupExcess G ≤ M := by
  unfold stepClass
  rw [Finset.mem_filter]

theorem biUnion_std_subset : (stdGroups g U).biUnion id ⊆ walls g U :=
  Finset.biUnion_subset.2 fun _ hG ↦ stdGroups_subset hG

/-- The base and the walls outside the standard groups are the group of the base. -/
theorem isGroup_special (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    Groups.IsGroup Groups.plaqs (Groups.root k) (insert (baseWall g U) (walls g U))
      (insert (baseWall g U) (walls g U \ (stdGroups g U).biUnion id)) := by
  obtain ⟨A, hA, hb⟩ := Groups.exists_group (n := Groups.plaqs) (r := Groups.root k)
    (B := insert (baseWall g U) (walls g U)) (b := baseWall g U) (Finset.mem_insert_self _ _)
  have h₀ := notMem_base (facts_of_two_le hk) (isFamily_walls hk hg U)
  have e : A = insert (baseWall g U) (walls g U \ (stdGroups g U).biUnion id) := by
    ext c
    rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · intro hc
      rcases Finset.mem_insert.1 (hA.subset hc) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, fun ⟨G, hG, hcG⟩ ↦ ?_⟩
        have e := (isGroup_of_std hG).eq_of_mem hA hcG hc
        exact ((mem_stdGroups hk hg).1 hG).1 (by rw [e]; exact hb)
    · rintro (h | ⟨hc, hn⟩)
      · rw [h]
        exact hb
      · obtain ⟨B, hB, hcB⟩ := Groups.exists_group (n := Groups.plaqs) (r := Groups.root k)
          (Finset.mem_insert_of_mem (s := walls g U) (b := baseWall g U) hc)
        by_cases hbB : baseWall g U ∈ B
        · rw [← hB.eq_of_mem hA hbB hb]
          exact hcB
        · exact absurd ⟨B, (mem_stdGroups hk hg).2 ⟨hbB, hB⟩, hcB⟩ hn
  rwa [e] at hA

theorem isInterface_parts (hk : 2 ≤ k) (hg : Tame g) (hi : IsInterface (cols g U)) :
    IsInterface (baseWall g U) ∧ ∀ b ∈ walls g U, IsInterface b := by
  unfold baseWall walls
  exact (isInterface_iff hk (facts_of_two_le hk) (isConfig_cols g U)
    (hg _ (isConfig_cols g U))).1 hi

/-- What is fixed by one interface of the class. -/
structure Special (g : Cell k → ℤ) (Q : Finset (Site k)) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Prop where
  family : IsFamily g b₀ S
  base : IsInterface b₀
  walls : ∀ b ∈ S, IsInterface b
  std : Groups.IsStd Groups.plaqs (Groups.root k) (insert b₀ S)
  outside : ∀ x, x ∉ Q → b₀ x = flat (g x) ∧ ∀ b ∈ S, b x = flat 0

theorem special_parts (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ∈ stepInterfaces g (cylinder Q H H)) :
    Special g Q (baseWall g U) (walls g U \ (stdGroups g U).biUnion id) := by
  have hg := hD.tame
  obtain ⟨hsub, hi⟩ := (mem_stepInterfaces hk).1 hU
  have hint := isInterface_parts hk hg hi
  have h₁ : IsFamily g (baseWall g U) (walls g U \ (stdGroups g U).biUnion id) :=
    isFamily_sdiff hk hg U _
  have h₂ : Groups.IsStd Groups.plaqs (Groups.root k)
      (insert (baseWall g U) (walls g U \ (stdGroups g U).biUnion id)) :=
    Groups.IsGroup.isStd (Groups.one_le_root hk) (isGroup_special hk hg U)
  exact
    { family := h₁
      base := hint.1
      walls := fun b hb ↦ hint.2 b (Finset.mem_sdiff.1 hb).1
      std := h₂
      outside := fun x hx ↦ ⟨base_outside hk hg hD.zero_or_one hD.out hsub hx,
        fun b hb ↦ flat_outside hk hg hD.zero_or_one hD.out hsub (Finset.mem_sdiff.1 hb).1 hx⟩ }

theorem special_of_mem (hk : 2 ≤ k) (hD : StepData g Q H) (hU : U ∈ stepClass g Q H M b₀ S) :
    Special g Q b₀ S := by
  obtain ⟨hU', hb, hS, -⟩ := mem_stepClass.1 hU
  rw [← hb, ← hS]
  exact special_parts hk hD hU'

/-- The standard groups of an interface in the class. -/
structure Admissible (Q : Finset (Site k)) (M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) (𝒯 : Finset (Finset (Cell k → Col))) : Prop where
  allowed : ∀ G ∈ 𝒯, IsAllowed Q M G
  apart : ∀ G ∈ 𝒯, ∀ G' ∈ 𝒯, G ≠ G' → Groups.FarApart Groups.plaqs (Groups.root k) G G'
  special : ∀ G ∈ 𝒯, Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G

theorem admissible_parts (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ∈ stepInterfaces g (cylinder Q H H))
    (hcap : ∀ G ∈ stdGroups g U, groupExcess G ≤ M) :
    Admissible Q M (baseWall g U) (walls g U \ (stdGroups g U).biUnion id) (stdGroups g U) := by
  have hg := hD.tame
  have hr := Groups.one_le_root hk
  obtain ⟨hsub, hi⟩ := (mem_stepInterfaces hk).1 hU
  have hint := isInterface_parts hk hg hi
  have hsep := separate_walls hk hg U
  refine ⟨fun G hG ↦ ?_, fun G hG G' hG' hne ↦ ?_, fun G hG ↦ ?_⟩
  · have hGw := stdGroups_subset hG
    exact
      { std := Groups.IsGroup.isStd hr (isGroup_of_std hG)
        separate := hsep.subset hGw
        connected := fun b hb ↦ hint.2 b (hGw hb)
        outside := fun b hb x hx ↦
          flat_outside hk hg hD.zero_or_one hD.out hsub (hGw hb) hx
        cap := hcap G hG }
  · exact Groups.IsGroup.farApart hr (isGroup_of_std hG) (isGroup_of_std hG') hne
  · refine Groups.IsGroup.farApart hr (isGroup_special hk hg U) (isGroup_of_std hG) fun e ↦ ?_
    exact ((mem_stdGroups hk hg).1 hG).1 (by rw [← e]; exact Finset.mem_insert_self _ _)

theorem admissible_of_mem (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ∈ stepClass g Q H M b₀ S) : Admissible Q M b₀ S (stdGroups g U) := by
  obtain ⟨hU', hb, hS, hcap⟩ := mem_stepClass.1 hU
  rw [← hb, ← hS]
  exact admissible_parts hk hD hU' hcap

/-- A configuration is determined by its columns. -/
theorem eq_of_cols_eq {V : Finset (Site (k + 1))} (h : cols g U = cols g V) : U = V :=
  (Columns.existsUnique_sites (isConfig_cols g V)).unique h rfl

/-- **An interface of the class is determined by its standard groups.** -/
theorem eq_of_stdGroups_eq (hk : 2 ≤ k) (hg : Tame g) {V : Finset (Site (k + 1))}
    (hU : U ∈ stepClass g Q H M b₀ S) (hV : V ∈ stepClass g Q H M b₀ S)
    (h : stdGroups g U = stdGroups g V) : U = V := by
  obtain ⟨-, hb, hS, -⟩ := mem_stepClass.1 hU
  obtain ⟨-, hb', hS', -⟩ := mem_stepClass.1 hV
  have e : walls g U = walls g V := by
    rw [← Finset.sdiff_union_of_subset (biUnion_std_subset (g := g) (U := U)),
      ← Finset.sdiff_union_of_subset (biUnion_std_subset (g := g) (U := V)), hS, hS', h]
  refine eq_of_cols_eq (g := g) ?_
  rw [← cols_eq_compose hk hg U, ← cols_eq_compose hk hg V, hb, hb', e]

/-- The sizes for a stepped interface: the special group is within `R` of the level, and there is
room for the standard groups. -/
structure Room (H R : ℕ) : Prop where
  pos : 1 ≤ R
  room : 4 * R ≤ H

/-- **Every admissible set of standard groups belongs to an interface of the class**, and this
interface stays in the slab. -/
theorem exists_config (hk : 2 ≤ k) (hD : StepData g Q H) (hQ : Sizes k L H M Q)
    (hR : Room H R) (hS : Special g Q b₀ S) (hlow : Low g R (compose b₀ S))
    {𝒯 : Finset (Finset (Cell k → Col))} (h𝒯 : Admissible Q M b₀ S 𝒯) :
    ∃ V ∈ stepClass g Q H M b₀ S, stdGroups g V = 𝒯 ∧ InSlab ((H : ℝ) / 2 + 1) V := by
  have P := facts_of_two_le hk
  have hg := hD.tame
  have hr := Groups.one_le_root hk
  obtain ⟨T, hT⟩ : ∃ T, T = 𝒯.biUnion id := ⟨_, rfl⟩
  obtain ⟨hsep, hlowT⟩ := allowed_union hk hQ h𝒯.allowed h𝒯.apart
  rw [← hT] at hsep hlowT
  have hmemT : ∀ b ∈ T, ∃ G ∈ 𝒯, b ∈ G := fun b hb ↦ by
    rw [hT, Finset.mem_biUnion] at hb
    exact hb
  have hb₀c := hS.family.config.column
  -- no wall of the special group is in a standard group
  have hST : Disjoint (insert b₀ S) T := by
    rw [Finset.disjoint_left]
    intro b hb hbT
    obtain ⟨G, hG, hbG⟩ := hmemT b hbT
    have hbs := (h𝒯.allowed G hG).separate.1 b hbG
    have h := disjoint_of_farApart hk (h𝒯.special G hG) hb hbG hbs.config.column
      hbs.config.column
    obtain ⟨p, hp⟩ := P.nonempty hbs.wall
    obtain ⟨v, hv⟩ : ∃ v, v ∈ p.verts := by
      cases p with
      | cell x => exact ⟨x, fun j ↦ ⟨le_rfl, by omega⟩⟩
      | face x i =>
        refine ⟨x + dir i, (P.mem_face).2 ⟨?_, ?_⟩⟩
        all_goals
          intro j
          rw [dir, Pi.add_apply, Pi.single_apply]
          split_ifs <;> omega
    have hv' : v ∈ vset (bad b) := ⟨p, hp, hv⟩
    exact Set.disjoint_left.1 h hv' hv'
  have hfam : IsFamily g b₀ (S ∪ T) := by
    have hdis : ∀ b ∈ S, ∀ b' ∈ T, Disjoint (vset (bad b)) (vset (bad b')) := by
      intro b hb b' hb'
      obtain ⟨G, hG, hbG⟩ := hmemT b' hb'
      exact disjoint_of_farApart hk (h𝒯.special G hG) (Finset.mem_insert_of_mem hb) hbG
        (hS.family.standard b hb).config.column (hsep.1 b' hb').config.column
    refine ⟨hS.family.config, hS.family.infinite, fun b hb ↦ ?_, fun b hb ↦ ?_,
      fun b hb b' hb' hne ↦ ?_⟩
    · rcases Finset.mem_union.1 hb with h | h
      · exact hS.family.standard b h
      · exact hsep.1 b h
    · rcases Finset.mem_union.1 hb with h | h
      · exact hS.family.apart_base b h
      · obtain ⟨G, hG, hbG⟩ := hmemT b h
        exact disjoint_of_farApart hk (h𝒯.special G hG) (Finset.mem_insert_self _ _) hbG hb₀c
          (hsep.1 b h).config.column
    · rcases Finset.mem_union.1 hb with h | h <;> rcases Finset.mem_union.1 hb' with h' | h'
      · exact hS.family.apart b h b' h' hne
      · exact hdis b h b' h'
      · exact (hdis b' h' b h).symm
      · exact hsep.2 b h b' h' hne
  obtain ⟨V, hV, -⟩ := Columns.existsUnique_sites (isConfig_compose P hfam)
  have hc : cols g V = compose b₀ (S ∪ T) := hV
  have hwalls : walls g V = S ∪ T := by
    unfold walls
    rw [hc]
    exact family_compose P hfam
  have hbase : baseWall g V = b₀ := by
    unfold baseWall
    rw [hc]
    exact rest_compose P hfam
  have hsdiff : (S ∪ T) \ T = S := by
    rw [Finset.union_sdiff_right]
    exact Finset.sdiff_eq_self_of_disjoint (hST.mono_left (Finset.subset_insert _ _))
  have hstd : stdGroups g V = 𝒯 := by
    have h₁ : ∀ A ∈ insert (insert b₀ S) 𝒯, Groups.IsStd Groups.plaqs (Groups.root k) A := by
      intro A hA
      rcases Finset.mem_insert.1 hA with h | h
      · rw [h]
        exact hS.std
      · exact (h𝒯.allowed A h).std
    have h₂ : ∀ A ∈ insert (insert b₀ S) 𝒯, ∀ B ∈ insert (insert b₀ S) 𝒯, A ≠ B →
        Groups.FarApart Groups.plaqs (Groups.root k) A B := by
      intro A hA B hB hne
      rcases Finset.mem_insert.1 hA with h | h <;> rcases Finset.mem_insert.1 hB with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · rw [h]
        exact h𝒯.special B h'
      · rw [h']
        exact Frame.farApart_symm (h𝒯.special A h)
      · exact h𝒯.apart A h B h' hne
    have hunion : insert (baseWall g V) (walls g V) = (insert (insert b₀ S) 𝒯).biUnion id := by
      rw [hbase, hwalls, Finset.biUnion_insert, ← hT]
      exact (Finset.insert_union b₀ S T).symm
    ext A
    rw [mem_stdGroups hk hg, hunion, Groups.isGroup_biUnion hr h₁ h₂, hbase, Finset.mem_insert]
    constructor
    · rintro ⟨hb, h | h⟩
      · exact absurd (by rw [h]; exact Finset.mem_insert_self _ _) hb
      · exact h
    · intro h
      refine ⟨fun hb ↦ ?_, Or.inr h⟩
      exact Finset.disjoint_left.1 hST (Finset.mem_insert_self _ _)
        (by rw [hT, Finset.mem_biUnion]; exact ⟨A, h, hb⟩)
  -- the heights
  have hL : Low g (R + 2 * L * M + 1) (compose b₀ (S ∪ T)) := by
    refine low_compose P hfam Finset.subset_union_right hsep hD.zero_or_one hR.pos ?_ hlowT ?_
    · exact Nat.mul_pos (Nat.mul_pos two_pos hQ.side) hQ.cap
    · rwa [hsdiff]
  have hbound : ∀ y ∈ V, -((R + 2 * L * M + 1 : ℕ) : ℤ) ≤ y 0 ∧
      y 0 + 1 ≤ ((R + 2 * L * M + 1 : ℕ) : ℤ) := by
    intro y hy
    have h : ¬(((R + 2 * L * M + 1 : ℕ) : ℤ) ≤ y 0 ∨ y 0 < -((R + 2 * L * M + 1 : ℕ) : ℤ)) := by
      intro h
      have h₁ := hL (Fin.tail y) (y 0) h
      rw [← hc] at h₁
      have h₂ := Columns.columns_spins_iff.1 h₁
      have e : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
      exact h₂ (e.symm ▸ hy)
    omega
  have hH : 4 * (R + 2 * L * M) ≤ 2 * H := by
    have h₁ := Frame.two_mul_le hQ
    have h₂ := hR.room
    omega
  have h8 := hD.high
  have hslab : InSlab ((H : ℝ) / 2 + 1) V := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hbound y hy
    have h₃ : -(H : ℤ) - 2 ≤ 2 * y 0 := by omega
    have h₄ : 2 * (y 0 + 1) ≤ (H : ℤ) + 2 := by omega
    have h₅ : -(H : ℝ) - 2 ≤ 2 * ((y 0 : ℤ) : ℝ) := by exact_mod_cast h₃
    have h₆ : 2 * (((y 0 : ℤ) : ℝ) + 1) ≤ (H : ℝ) + 2 := by exact_mod_cast h₄
    constructor <;> linarith
  have hsubV : V ⊆ cylinder Q H H := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hbound y hy
    refine mem_cylinder.2 ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra hcon
    obtain ⟨h₃, h₄⟩ := hS.outside _ hcon
    have h₅ : compose b₀ (S ∪ T) (Fin.tail y) = flat (g (Fin.tail y)) := by
      refine compose_eq_ground P hfam h₃ fun b hb ↦ ?_
      rcases Finset.mem_union.1 hb with h | h
      · exact h₄ b h
      · obtain ⟨G, hG, hbG⟩ := hmemT b h
        exact (h𝒯.allowed G hG).outside b hbG _ hcon
    rw [← hc] at h₅
    have h := Columns.columns_spins_iff.1 (congrFun h₅ (y 0))
    have e : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
    exact h (e.symm ▸ hy)
  have hint : IsInterface (cols g V) := by
    have hV' := isConfig_cols g V
    refine (isInterface_iff hk P hV' (hg _ hV')).2 ?_
    change IsInterface (baseWall g V) ∧ ∀ b ∈ walls g V, IsInterface b
    rw [hbase, hwalls]
    refine ⟨hS.base, fun b hb ↦ ?_⟩
    rcases Finset.mem_union.1 hb with h | h
    · exact hS.walls b h
    · obtain ⟨G, hG, hbG⟩ := hmemT b h
      exact (h𝒯.allowed G hG).connected b hbG
  refine ⟨V, mem_stepClass.2 ⟨(mem_stepInterfaces hk).2 ⟨hsubV, hint⟩, hbase, ?_,
    fun G hG ↦ ?_⟩, hstd, hslab⟩
  · rw [hstd, ← hT, hwalls]
    exact hsdiff
  · rw [hstd] at hG
    exact (h𝒯.allowed G hG).cap

/-- **The interfaces of the class stay in the slab** that `stepRemoval` and `stepInfluence` ask
for. -/
theorem stepClass_inSlab (hk : 2 ≤ k) (hD : StepData g Q H) (hQ : Sizes k L H M Q)
    (hR : Room H R) (hlow : Low g R (compose b₀ S)) (hU : U ∈ stepClass g Q H M b₀ S) :
    InSlab ((H : ℝ) / 2 + 1) U := by
  obtain ⟨V, hV, e, hs⟩ := exists_config hk hD hQ hR (special_of_mem hk hD hU) hlow
    (admissible_of_mem hk hD hU)
  rwa [eq_of_stdGroups_eq hk hD.tame hU hV e.symm]

end ColdIsing.Stepped
