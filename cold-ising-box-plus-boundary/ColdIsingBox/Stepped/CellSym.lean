/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Theta

/-!
# Symmetries of the cells and the walls

A bijection of the cells together with a bijection of the columns which keeps the pieces, the
plaquettes and their incidences keeps everything that is said about walls: the excess, the
standard walls, the loads, the allowed groups.  Translations and the mirror image are such
symmetries.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open ColdIsing.Frame (IsAllowed groupExcess)
open Contours (Site)

/-- A symmetry of the cells and columns. -/
structure CellSym (k : ℕ) where
  ρ : Cell k ≃ Cell k
  π : Piece k ≃ Piece k
  ν : Cell k ≃ Cell k
  μ : Plaq k ≃ Plaq k
  κ : Col ≃ Col
  verts : ∀ (p : Piece k) v, ν v ∈ (π p).verts ↔ v ∈ p.verts
  cell : ∀ x, π (.cell x) = .cell (ρ x)
  under : ∀ q, (μ q).under = π q.under
  adj : ∀ p q, Adjacent (μ p) (μ q) ↔ Adjacent p q
  gap : ∀ u v, Groups.gap (ρ u) (ρ v) = Groups.gap u v
  dist : ∀ u v : Cell k, dist (ρ u) (ρ v) = dist u v
  regular : ∀ a, Regular (κ a) ↔ Regular a
  column : ∀ a, IsColumn a → IsColumn (κ a)
  surf : ∀ (a : Cell k → Col) p,
    μ p ∈ surface (fun x ↦ κ (a (ρ.symm x))) ↔ p ∈ surface a
  isBad : ∀ (a : Cell k → Col) p, π p ∈ bad (fun x ↦ κ (a (ρ.symm x))) ↔ p ∈ bad a

namespace CellSym

variable {k : ℕ} (σ : CellSym k)

/-- The image of a configuration. -/
def map : (Cell k → Col) ≃ (Cell k → Col) where
  toFun a x := σ.κ (a (σ.ρ.symm x))
  invFun a x := σ.κ.symm (a (σ.ρ x))
  left_inv a := funext fun x ↦ by simp
  right_inv a := funext fun x ↦ by simp

theorem map_apply (a : Cell k → Col) (x : Cell k) : σ.map a (σ.ρ x) = σ.κ (a x) := by
  change σ.κ (a (σ.ρ.symm (σ.ρ x))) = _
  rw [Equiv.symm_apply_apply]

theorem surface_map (a : Cell k → Col) : surface (σ.map a) = σ.μ '' surface a := by
  ext q
  obtain ⟨p, rfl⟩ := σ.μ.surjective q
  rw [σ.μ.injective.mem_set_image]
  exact σ.surf a p

theorem bad_map (a : Cell k → Col) : bad (σ.map a) = σ.π '' bad a := by
  ext q
  obtain ⟨p, rfl⟩ := σ.π.surjective q
  rw [σ.π.injective.mem_set_image]
  exact σ.isBad a p

theorem vset_image (w : Set (Piece k)) : vset (σ.π '' w) = σ.ν '' vset w := by
  ext v
  obtain ⟨u, rfl⟩ := σ.ν.surjective v
  rw [σ.ν.injective.mem_set_image]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, (σ.verts q u).1 h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨_, Set.mem_image_of_mem _ hq, (σ.verts q u).2 h⟩

theorem near_image (w : Set (Piece k)) : near (σ.π '' w) = σ.ρ '' near w := by
  ext y
  obtain ⟨x, rfl⟩ := σ.ρ.surjective y
  rw [σ.ρ.injective.mem_set_image]
  unfold near
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, σ.vset_image, ← σ.cell]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, h⟩
    exact ⟨u, hu, (σ.verts _ u).1 h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨_, Set.mem_image_of_mem _ hu, (σ.verts _ u).2 h⟩

theorem linked_image (S : Set (Piece k)) (p q : Piece k) :
    Walls.Linked (σ.π '' S) (σ.π p) (σ.π q) ↔ Walls.Linked S p q := by
  unfold Walls.Linked
  rw [σ.π.injective.mem_set_image, σ.π.injective.mem_set_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨v, h₁, h₂⟩
    obtain ⟨u, rfl⟩ := σ.ν.surjective v
    exact ⟨u, (σ.verts p u).1 h₁, (σ.verts q u).1 h₂⟩
  · rintro ⟨u, h₁, h₂⟩
    exact ⟨σ.ν u, (σ.verts p u).2 h₁, (σ.verts q u).2 h₂⟩

theorem rtg_image {α : Type*} (e : α ≃ α) {R R' : α → α → Prop}
    (h : ∀ p q, R' (e p) (e q) ↔ R p q) (p q : α) :
    Relation.ReflTransGen R' (e p) (e q) ↔ Relation.ReflTransGen R p q := by
  constructor
  · intro hr
    have h' : ∀ a b, R' a b → R (e.symm a) (e.symm b) := by
      intro a b hab
      refine (h _ _).1 ?_
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    have := hr.lift e.symm h'
    simpa only [Function.onFun, Equiv.symm_apply_apply] using this
  · intro hr
    exact hr.lift e fun a b hab ↦ (h a b).2 hab

theorem isWall_image {S w : Set (Piece k)} (h : IsWall S w) : IsWall (σ.π '' S) (σ.π '' w) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨σ.π p, Set.mem_image_of_mem _ hp, ?_⟩
  ext y
  obtain ⟨q, rfl⟩ := σ.π.surjective y
  rw [σ.π.injective.mem_set_image]
  exact (rtg_image σ.π (σ.linked_image S) p q).symm

theorem isInterface_map {a : Cell k → Col} (h : IsInterface a) : IsInterface (σ.map a) := by
  intro p hp q hq
  rw [σ.surface_map] at hp hq ⊢
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  refine (rtg_image σ.μ (fun c d ↦ ?_) p' q').2 (h p' hp' q' hq')
  rw [σ.μ.injective.mem_set_image, σ.μ.injective.mem_set_image, σ.adj]

theorem size_map (a : Cell k → Col) : size (σ.map a) = size a := by
  unfold size
  have e : {p ∈ surface (σ.map a) | p.under ∈ bad (σ.map a)} =
      σ.μ '' {p ∈ surface a | p.under ∈ bad a} := by
    ext q
    obtain ⟨p, rfl⟩ := σ.μ.surjective q
    rw [σ.μ.injective.mem_set_image]
    change (σ.μ p ∈ surface (σ.map a) ∧ (σ.μ p).under ∈ bad (σ.map a)) ↔
      (p ∈ surface a ∧ p.under ∈ bad a)
    rw [σ.surface_map, σ.bad_map, σ.under, σ.μ.injective.mem_set_image,
      σ.π.injective.mem_set_image]
  rw [e, Set.ncard_image_of_injective _ σ.μ.injective]

theorem excess_map (a : Cell k → Col) : Walls.excess (σ.map a) = Walls.excess a := by
  unfold Walls.excess
  have e : {x | ¬ Regular (σ.map a x)} = σ.ρ '' {x | ¬ Regular (a x)} := by
    ext y
    obtain ⟨x, rfl⟩ := σ.ρ.surjective y
    rw [σ.ρ.injective.mem_set_image, Set.mem_setOf_eq, Set.mem_setOf_eq, σ.map_apply, σ.regular]
  rw [σ.size_map, e, Set.ncard_image_of_injective _ σ.ρ.injective]

theorem plaqs_map (a : Cell k → Col) (u : Cell k) :
    Groups.plaqs (σ.map a) (σ.ρ u) = Groups.plaqs a u := by
  unfold Groups.plaqs
  have e : {q ∈ surface (σ.map a) | q.under ∈ bad (σ.map a) ∧ σ.ρ u ∈ near {q.under}} =
      σ.μ '' {q ∈ surface a | q.under ∈ bad a ∧ u ∈ near {q.under}} := by
    ext q
    obtain ⟨p, rfl⟩ := σ.μ.surjective q
    rw [σ.μ.injective.mem_set_image]
    change (σ.μ p ∈ surface (σ.map a) ∧ (σ.μ p).under ∈ bad (σ.map a) ∧
        σ.ρ u ∈ near {(σ.μ p).under}) ↔ (p ∈ surface a ∧ p.under ∈ bad a ∧ u ∈ near {p.under})
    rw [σ.surface_map, σ.bad_map, σ.under, σ.μ.injective.mem_set_image,
      σ.π.injective.mem_set_image, ← Set.image_singleton, σ.near_image,
      σ.ρ.injective.mem_set_image]
  rw [e, Set.ncard_image_of_injective _ σ.μ.injective]

theorem support_map (a : Cell k → Col) (u : Cell k) :
    σ.ρ u ∈ Groups.support (σ.map a) ↔ u ∈ Groups.support a := by
  have e : near (bad (σ.map a)) = σ.ρ '' near (bad a) := by rw [σ.bad_map, σ.near_image]
  have f : (near (bad (σ.map a))).Finite ↔ (near (bad a)).Finite := by
    rw [e, Set.finite_image_iff σ.ρ.injective.injOn]
  unfold Groups.support
  by_cases h : (near (bad a)).Finite
  · rw [dif_pos h, dif_pos (f.2 h), Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, e,
      σ.ρ.injective.mem_set_image]
  · rw [dif_neg h, dif_neg (mt f.1 h)]
    simp

theorem load_map (G : Finset (Cell k → Col)) (u : Cell k) :
    Groups.load Groups.plaqs (G.image σ.map) (σ.ρ u) = Groups.load Groups.plaqs G u := by
  unfold Groups.load
  rw [sum_image σ.map.injective.injOn]
  exact sum_congr rfl fun b _ ↦ σ.plaqs_map b u

theorem close_map (B : Finset (Cell k → Col)) (b b' : Cell k → Col) :
    Groups.Close Groups.plaqs (Groups.root k) (B.image σ.map) (σ.map b) (σ.map b') ↔
      Groups.Close Groups.plaqs (Groups.root k) B b b' := by
  unfold Groups.Close
  constructor
  · rintro ⟨u, u', hu, hu', h⟩
    obtain ⟨v, rfl⟩ := σ.ρ.surjective u
    obtain ⟨v', rfl⟩ := σ.ρ.surjective u'
    rw [σ.plaqs_map] at hu hu'
    rw [σ.load_map, σ.load_map, σ.dist] at h
    exact ⟨v, v', hu, hu', h⟩
  · rintro ⟨u, u', hu, hu', h⟩
    refine ⟨σ.ρ u, σ.ρ u', ?_, ?_, ?_⟩
    · rwa [σ.plaqs_map]
    · rwa [σ.plaqs_map]
    · rwa [σ.load_map, σ.load_map, σ.dist]

theorem isStd_map {G : Finset (Cell k → Col)} (h : Groups.IsStd Groups.plaqs (Groups.root k) G) :
    Groups.IsStd Groups.plaqs (Groups.root k) (G.image σ.map) := by
  obtain ⟨b, hb, hG⟩ := h
  refine ⟨σ.map b, mem_image_of_mem _ hb, fun c ↦ ?_⟩
  obtain ⟨c, rfl⟩ := σ.map.surjective c
  rw [σ.map.injective.mem_finset_image, hG]
  refine (rtg_image σ.map (fun p q ↦ ?_) b c).symm
  unfold Groups.Link
  rw [σ.map.injective.mem_finset_image, σ.map.injective.mem_finset_image, σ.close_map]

theorem groupExcess_map (G : Finset (Cell k → Col)) :
    groupExcess (G.image σ.map) = groupExcess G := by
  unfold groupExcess
  rw [sum_image σ.map.injective.injOn]
  exact sum_congr rfl fun b _ ↦ σ.excess_map b

theorem isConfig_map {g g' : Cell k → ℤ} (hg : ∀ x, σ.κ (flat (g x)) = flat (g' (σ.ρ x)))
    {a : Cell k → Col} (h : IsConfig g a) : IsConfig g' (σ.map a) := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := σ.ρ.surjective y
    rw [σ.map_apply]
    exact σ.column _ (h.column x)
  · refine (h.finite.image σ.ρ).subset fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := σ.ρ.surjective y
    refine Set.mem_image_of_mem _ fun e ↦ hy ?_
    rw [σ.map_apply, e, hg]

/-! ## Symmetries that keep the level zero -/

variable (h0 : σ.κ (flat 0) = flat 0)

include h0 in
theorem isStandard_map {b : Cell k → Col} (h : IsStandard b) : IsStandard (σ.map b) where
  config := σ.isConfig_map (g := 0) (g' := 0) (fun _ ↦ h0) h.config
  wall := by
    rw [σ.bad_map]
    exact σ.isWall_image h.wall

include h0 in
theorem separate_map {G : Finset (Cell k → Col)} (h : Groups.Separate G) :
    Groups.Separate (G.image σ.map) := by
  constructor
  · rw [forall_mem_image]
    exact fun b hb ↦ σ.isStandard_map h0 (h.1 b hb)
  · rw [forall_mem_image]
    intro b hb
    rw [forall_mem_image]
    intro b' hb' hne
    have := h.2 b hb b' hb' fun e ↦ hne (e ▸ rfl)
    rw [σ.bad_map, σ.bad_map, σ.vset_image, σ.vset_image]
    exact (Set.disjoint_image_iff σ.ν.injective).2 this

include h0 in
theorem isAllowed_map {Q : Finset (Site k)} {M : ℕ} {G : Finset (Cell k → Col)}
    (h : IsAllowed Q M G) : IsAllowed (Q.image σ.ρ) M (G.image σ.map) where
  std := σ.isStd_map h.std
  separate := σ.separate_map h0 h.separate
  connected := by
    rw [forall_mem_image]
    exact fun b hb ↦ σ.isInterface_map (h.connected b hb)
  outside := by
    rw [forall_mem_image]
    intro b hb y hy
    obtain ⟨x, rfl⟩ := σ.ρ.surjective y
    rw [σ.ρ.injective.mem_finset_image] at hy
    rw [σ.map_apply, h.outside b hb x hy, h0]
  cap := by
    rw [σ.groupExcess_map]
    exact h.cap

end CellSym

/-! ## Translations -/

section Shift

variable {k : ℕ} (w : Cell k)

/-- The translation of the pieces. -/
def shiftPiece : Piece k ≃ Piece k where
  toFun p := match p with
    | .cell x => .cell (x + w)
    | .face x i => .face (x + w) i
  invFun p := match p with
    | .cell x => .cell (x - w)
    | .face x i => .face (x - w) i
  left_inv p := by cases p <;> simp
  right_inv p := by cases p <;> simp

/-- The translation of the plaquettes. -/
def shiftPlaq : Plaq k ≃ Plaq k where
  toFun p := match p with
    | .hor x z => .hor (x + w) z
    | .ver x i z => .ver (x + w) i z
  invFun p := match p with
    | .hor x z => .hor (x - w) z
    | .ver x i z => .ver (x - w) i z
  left_inv p := by cases p <;> simp
  right_inv p := by cases p <;> simp

theorem mem_flatEdge_shift {x : Cell k} {i : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ flatEdge x i z) : shiftPlaq w p ∈ flatEdge (x + w) i z := by
  have e : x + w + dir i = x + dir i + w := by abel
  simp only [flatEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rw [e]
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem mem_uprightEdge_shift {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ uprightEdge x i j z) : shiftPlaq w p ∈ uprightEdge (x + w) i j z := by
  have ei : x + w + dir i = x + dir i + w := by abel
  have ej : x + w + dir j = x + dir j + w := by abel
  simp only [uprightEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rw [ei, ej]
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem adjacent_shift {p q : Plaq k} (h : Adjacent p q) :
    Adjacent (shiftPlaq w p) (shiftPlaq w q) := by
  rcases h with ⟨x, i, z, hp, hq⟩ | ⟨x, i, j, z, hij, hp, hq⟩
  · exact Or.inl ⟨_, i, z, mem_flatEdge_shift w hp, mem_flatEdge_shift w hq⟩
  · exact Or.inr ⟨_, i, j, z, hij, mem_uprightEdge_shift w hp, mem_uprightEdge_shift w hq⟩

theorem shiftPlaq_neg (p : Plaq k) : shiftPlaq (-w) (shiftPlaq w p) = p := by
  cases p <;> simp [shiftPlaq]

/-- The translation by `w`. -/
def CellSym.shiftBy : CellSym k where
  ρ := Equiv.addRight w
  π := shiftPiece w
  ν := Equiv.addRight w
  μ := shiftPlaq w
  κ := Equiv.refl Col
  verts p v := by
    have e : ∀ x : Cell k, ∀ j, ((x + w) j ≤ (v + w) j ∧ (v + w) j ≤ (x + w) j + 1) ↔
        (x j ≤ v j ∧ v j ≤ x j + 1) := by
      intro x j
      simp only [Pi.add_apply]
      omega
    cases p with
    | cell x => exact forall_congr' (e x)
    | face x i =>
      refine and_congr ?_ (forall_congr' (e x))
      change (v + w) i = (x + w) i + 1 ↔ v i = x i + 1
      simp only [Pi.add_apply]
      omega
  cell _ := rfl
  under q := by cases q <;> rfl
  adj p q := by
    refine ⟨fun h ↦ ?_, adjacent_shift w⟩
    have := adjacent_shift (-w) h
    rwa [shiftPlaq_neg, shiftPlaq_neg] at this
  gap u v := by
    unfold Groups.gap
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]
  dist u v := by
    rw [Equiv.coe_addRight]
    exact dist_add_right u v w
  regular _ := Iff.rfl
  column _ h := h
  surf a p := by
    have e : ∀ x : Cell k, (Equiv.addRight w).symm (x + w) = x := fun x ↦ by
      simp
    have d : ∀ (x : Cell k) i, x + w + dir i = x + dir i + w := fun x i ↦ by abel
    cases p with
    | hor x z =>
      change (a ((Equiv.addRight w).symm (x + w)) (z - 1) ≠
        a ((Equiv.addRight w).symm (x + w)) z) ↔ _
      rw [e]
      exact Iff.rfl
    | ver x i z =>
      change (a ((Equiv.addRight w).symm (x + w)) z ≠
        a ((Equiv.addRight w).symm (x + w + dir i)) z) ↔ _
      rw [d, e, e]
      exact Iff.rfl
  isBad a p := by
    have e : ∀ x : Cell k, (Equiv.addRight w).symm (x + w) = x := fun x ↦ by
      simp
    have d : ∀ (x : Cell k) i, x + w + dir i = x + dir i + w := fun x i ↦ by abel
    cases p with
    | cell x =>
      change (¬ Regular (a ((Equiv.addRight w).symm (x + w)))) ↔ _
      rw [e]
      exact Iff.rfl
    | face x i =>
      change (a ((Equiv.addRight w).symm (x + w)) ≠
        a ((Equiv.addRight w).symm (x + w + dir i))) ↔ _
      rw [d, e, e]
      exact Iff.rfl

end Shift

/-! ## The mirror image -/

section Mirror

variable {k : ℕ}

/-- The mirror image of the cells: the coordinates in reverse order, and reflected. -/
def mirrorCell : Cell k ≃ Cell k :=
  Function.Involutive.toPerm (fun x i ↦ -x i.rev - 1) fun x ↦ funext fun i ↦ by
    simp only [Fin.rev_rev]
    omega

/-- The mirror image of the vertices. -/
def mirrorVert : Cell k ≃ Cell k :=
  Function.Involutive.toPerm (fun x i ↦ -x i.rev) fun x ↦ funext fun i ↦ by
    simp only [Fin.rev_rev, neg_neg]

theorem mirrorCell_apply (x : Cell k) (i : Fin k) : mirrorCell x i = -x i.rev - 1 := rfl

theorem mirrorVert_apply (x : Cell k) (i : Fin k) : mirrorVert x i = -x i.rev := rfl

theorem mirrorCell_mirrorCell (x : Cell k) : mirrorCell (mirrorCell x) = x := by
  funext i
  simp only [mirrorCell_apply, Fin.rev_rev]
  omega

theorem mirrorCell_symm (x : Cell k) : mirrorCell.symm x = mirrorCell x := by
  rw [Equiv.symm_apply_eq, mirrorCell_mirrorCell]

theorem dir_apply (i j : Fin k) : dir i j = if j = i then (1 : ℤ) else 0 := by
  unfold dir
  rw [Pi.single_apply]

theorem mirrorCell_add_dir (x : Cell k) (i : Fin k) :
    mirrorCell (x + dir i) + dir i.rev = mirrorCell x := by
  funext j
  have h : j = i.rev ↔ j.rev = i := by
    constructor
    · intro e
      rw [e, Fin.rev_rev]
    · intro e
      rw [← e, Fin.rev_rev]
  simp only [Pi.add_apply, mirrorCell_apply, dir_apply, h]
  split_ifs <;> omega

/-- The mirror image of the pieces. -/
def mirrorPiece : Piece k ≃ Piece k :=
  Function.Involutive.toPerm
    (fun p ↦ match p with
      | .cell x => .cell (mirrorCell x)
      | .face x i => .face (mirrorCell (x + dir i)) i.rev)
    fun p ↦ by
      cases p with
      | cell x => exact congrArg _ (mirrorCell_mirrorCell x)
      | face x i =>
        change Piece.face (mirrorCell (mirrorCell (x + dir i) + dir i.rev)) i.rev.rev = _
        rw [mirrorCell_add_dir, mirrorCell_mirrorCell, Fin.rev_rev]

/-- The mirror image of the plaquettes, shifted up by `c`. -/
def mirrorPlaqFun (c : ℤ) : Plaq k → Plaq k
  | .hor x z => .hor (mirrorCell x) (c - z)
  | .ver x i z => .ver (mirrorCell (x + dir i)) i.rev (c - 1 - z)

theorem mirrorPlaqFun_mirrorPlaqFun (c : ℤ) (p : Plaq k) :
    mirrorPlaqFun c (mirrorPlaqFun c p) = p := by
  cases p with
  | hor x z =>
    change Plaq.hor (mirrorCell (mirrorCell x)) (c - (c - z)) = _
    rw [mirrorCell_mirrorCell, sub_sub_cancel]
  | ver x i z =>
    change Plaq.ver (mirrorCell (mirrorCell (x + dir i) + dir i.rev)) i.rev.rev
      (c - 1 - (c - 1 - z)) = _
    rw [mirrorCell_add_dir, mirrorCell_mirrorCell, Fin.rev_rev, sub_sub_cancel]

def mirrorPlaq (c : ℤ) : Plaq k ≃ Plaq k :=
  Function.Involutive.toPerm (mirrorPlaqFun c) (mirrorPlaqFun_mirrorPlaqFun c)

/-- The mirror image of a column, with the heights `h ↦ c - h`. -/
def mirrorCol (c : ℤ) : Col ≃ Col :=
  Function.Involutive.toPerm (fun a z ↦ 1 - a (c - 1 - z)) fun a ↦ funext fun z ↦ by
    change 1 - (1 - a (c - 1 - (c - 1 - z))) = a z
    rw [sub_sub_cancel, sub_sub_cancel]

theorem mirrorCol_apply (c : ℤ) (a : Col) (z : ℤ) : mirrorCol c a z = 1 - a (c - 1 - z) := rfl

theorem mirrorCol_flat (c h : ℤ) : mirrorCol c (flat h) = flat (c - h) := by
  funext z
  rw [mirrorCol_apply]
  unfold flat
  split_ifs <;> omega

theorem regular_mirrorCol (c : ℤ) (a : Col) : Regular (mirrorCol c a) ↔ Regular a := by
  have h : ∀ a, Regular a → Regular (mirrorCol c a) := by
    rintro a ⟨h, rfl⟩
    exact ⟨c - h, mirrorCol_flat c h⟩
  refine ⟨fun ha ↦ ?_, h a⟩
  have e : mirrorCol c (mirrorCol c a) = a :=
    (mirrorCol c).left_inv a
  exact e ▸ h _ ha

theorem isColumn_mirrorCol (c : ℤ) (a : Col) (h : IsColumn a) : IsColumn (mirrorCol c a) := by
  refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · rw [mirrorCol_apply]
    rcases h.zero_or_one (c - 1 - z) with e | e <;> rw [e] <;> norm_num
  · obtain ⟨m, hm⟩ := h.above
    refine ⟨c - m, fun z hz ↦ ?_⟩
    rw [mirrorCol_apply, hm _ (by omega), sub_zero]
  · obtain ⟨m, hm⟩ := h.below
    refine ⟨c - m, fun z hz ↦ ?_⟩
    rw [mirrorCol_apply, hm _ (by omega), sub_self]

theorem mem_flatEdge_mirror (c : ℤ) {x : Cell k} {i : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ flatEdge x i z) :
    mirrorPlaqFun c p ∈ flatEdge (mirrorCell (x + dir i)) i.rev (c - z) := by
  have e := mirrorCell_add_dir x i
  simp only [flatEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rw [e]
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · refine Or.inr (Or.inr (Or.inr ?_))
    change Plaq.ver _ _ (c - 1 - (z - 1)) = _
    congr 1
    omega
  · refine Or.inr (Or.inr (Or.inl ?_))
    change Plaq.ver _ _ (c - 1 - z) = _
    congr 1
    omega

theorem mem_uprightEdge_mirror (c : ℤ) {x : Cell k} {i j : Fin k} {z : ℤ} {p : Plaq k}
    (h : p ∈ uprightEdge x i j z) :
    mirrorPlaqFun c p ∈
      uprightEdge (mirrorCell (x + dir i + dir j)) i.rev j.rev (c - 1 - z) := by
  have ei : mirrorCell (x + dir i + dir j) + dir i.rev = mirrorCell (x + dir j) := by
    rw [add_right_comm]
    exact mirrorCell_add_dir _ i
  have ej : mirrorCell (x + dir i + dir j) + dir j.rev = mirrorCell (x + dir i) :=
    mirrorCell_add_dir _ j
  have e' : x + dir j + dir i = x + dir i + dir j := add_right_comm _ _ _
  simp only [uprightEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rw [ei, ej]
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · refine Or.inl ?_
    change Plaq.ver (mirrorCell (x + dir j + dir i)) _ _ = _
    rw [e']

theorem adjacent_mirror (c : ℤ) {p q : Plaq k} (h : Adjacent p q) :
    Adjacent (mirrorPlaqFun c p) (mirrorPlaqFun c q) := by
  rcases h with ⟨x, i, z, hp, hq⟩ | ⟨x, i, j, z, hij, hp, hq⟩
  · exact Or.inl ⟨_, _, _, mem_flatEdge_mirror c hp, mem_flatEdge_mirror c hq⟩
  · exact Or.inr ⟨_, _, _, _, fun e ↦ hij (Fin.rev_injective e),
      mem_uprightEdge_mirror c hp, mem_uprightEdge_mirror c hq⟩

theorem gap_mirrorCell (u v : Cell k) :
    Groups.gap (mirrorCell u) (mirrorCell v) = Groups.gap u v := by
  have h : ∀ u v : Cell k, Groups.gap (mirrorCell u) (mirrorCell v) ≤ Groups.gap u v := by
    intro u v
    refine Groups.gap_le_iff.2 fun j ↦ ?_
    have := Groups.gap_le_iff.1 (le_refl (Groups.gap u v)) j.rev
    simp only [mirrorCell_apply]
    omega
  refine le_antisymm (h u v) ?_
  have := h (mirrorCell u) (mirrorCell v)
  rwa [mirrorCell_mirrorCell, mirrorCell_mirrorCell] at this

theorem dist_mirrorCell (u v : Cell k) : dist (mirrorCell u) (mirrorCell v) = dist u v := by
  have h : ∀ u v : Cell k, dist (mirrorCell u) (mirrorCell v) ≤ dist u v := by
    intro u v
    refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
    have e : dist (mirrorCell u j) (mirrorCell v j) = dist (u j.rev) (v j.rev) := by
      rw [Int.dist_eq, Int.dist_eq, mirrorCell_apply, mirrorCell_apply, ← abs_neg]
      congr 1
      push_cast
      ring
    rw [e]
    exact dist_le_pi_dist u v j.rev
  refine le_antisymm (h u v) ?_
  have := h (mirrorCell u) (mirrorCell v)
  rwa [mirrorCell_mirrorCell, mirrorCell_mirrorCell] at this

/-- The mirror image with the heights `h ↦ c - h`.  `c = 0` for the standard walls, `c = 1` for
the base. -/
def CellSym.mirror (c : ℤ) : CellSym k where
  ρ := mirrorCell
  π := mirrorPiece
  ν := mirrorVert
  μ := mirrorPlaq c
  κ := mirrorCol c
  verts p v := by
    have e : ∀ (x : Cell k), (∀ j, mirrorCell x j ≤ mirrorVert v j ∧
        mirrorVert v j ≤ mirrorCell x j + 1) ↔ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1 := by
      intro x
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · have := h j.rev
        simp only [mirrorCell_apply, mirrorVert_apply, Fin.rev_rev] at this
        omega
      · have := h j.rev
        simp only [mirrorCell_apply, mirrorVert_apply]
        omega
    cases p with
    | cell x => exact e x
    | face x i =>
      have at_i : mirrorCell (x + dir i) i.rev = -x i - 2 := by
        simp only [mirrorCell_apply, Fin.rev_rev, Pi.add_apply, dir_apply, if_true]
        omega
      have off : ∀ j, j ≠ i.rev → mirrorCell (x + dir i) j = mirrorCell x j := by
        intro j hj
        have h : j.rev ≠ i := fun h ↦ hj (by rw [← h, Fin.rev_rev])
        simp only [mirrorCell_apply, Pi.add_apply, dir_apply, if_neg h, add_zero]
      have at_x : mirrorCell x i.rev = -x i - 1 := by
        simp only [mirrorCell_apply, Fin.rev_rev]
      have at_v : mirrorVert v i.rev = -v i := by
        simp only [mirrorVert_apply, Fin.rev_rev]
      change (mirrorVert v i.rev = mirrorCell (x + dir i) i.rev + 1 ∧
          ∀ j, mirrorCell (x + dir i) j ≤ mirrorVert v j ∧
            mirrorVert v j ≤ mirrorCell (x + dir i) j + 1) ↔
        (v i = x i + 1 ∧ ∀ j, x j ≤ v j ∧ v j ≤ x j + 1)
      rw [at_i, at_v]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hv : v i = x i + 1 := by omega
        refine ⟨hv, (e x).1 fun j ↦ ?_⟩
        by_cases hj : j = i.rev
        · rw [hj, at_x, at_v]
          omega
        · rw [← off j hj]
          exact h₂ j
      · rintro ⟨h₁, h₂⟩
        refine ⟨by omega, fun j ↦ ?_⟩
        by_cases hj : j = i.rev
        · rw [hj, at_i, at_v]
          omega
        · rw [off j hj]
          exact (e x).2 h₂ j
  cell _ := rfl
  under q := by cases q <;> rfl
  adj p q := by
    change Adjacent (mirrorPlaqFun c p) (mirrorPlaqFun c q) ↔ _
    refine ⟨fun h ↦ ?_, adjacent_mirror c⟩
    have := adjacent_mirror c h
    rwa [mirrorPlaqFun_mirrorPlaqFun, mirrorPlaqFun_mirrorPlaqFun] at this
  gap := gap_mirrorCell
  dist := dist_mirrorCell
  regular := regular_mirrorCol c
  column := isColumn_mirrorCol c
  surf a p := by
    have e : ∀ x : Cell k, mirrorCell.symm (mirrorCell x) = x := Equiv.symm_apply_apply _
    cases p with
    | hor x z =>
      change (mirrorCol c (a (mirrorCell.symm (mirrorCell x))) (c - z - 1) ≠
        mirrorCol c (a (mirrorCell.symm (mirrorCell x))) (c - z)) ↔ a x (z - 1) ≠ a x z
      rw [e, mirrorCol_apply, mirrorCol_apply, show c - 1 - (c - z - 1) = z by ring,
        show c - 1 - (c - z) = z - 1 by ring]
      omega
    | ver x i z =>
      change (mirrorCol c (a (mirrorCell.symm (mirrorCell (x + dir i)))) (c - 1 - z) ≠
        mirrorCol c (a (mirrorCell.symm (mirrorCell (x + dir i) + dir i.rev))) (c - 1 - z)) ↔
          a x z ≠ a (x + dir i) z
      rw [mirrorCell_add_dir, e, e, mirrorCol_apply, mirrorCol_apply,
        show c - 1 - (c - 1 - z) = z by ring]
      omega
  isBad a p := by
    have e : ∀ x : Cell k, mirrorCell.symm (mirrorCell x) = x := Equiv.symm_apply_apply _
    cases p with
    | cell x =>
      change (¬ Regular (mirrorCol c (a (mirrorCell.symm (mirrorCell x))))) ↔ _
      rw [e, regular_mirrorCol]
      exact Iff.rfl
    | face x i =>
      change (mirrorCol c (a (mirrorCell.symm (mirrorCell (x + dir i)))) ≠
        mirrorCol c (a (mirrorCell.symm (mirrorCell (x + dir i) + dir i.rev)))) ↔
          a x ≠ a (x + dir i)
      rw [mirrorCell_add_dir, e, e]
      exact (mirrorCol c).injective.ne_iff.trans ne_comm

end Mirror

end ColdIsing.Stepped
