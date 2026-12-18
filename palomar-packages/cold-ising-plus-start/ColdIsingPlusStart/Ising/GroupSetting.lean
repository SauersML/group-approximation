/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.CappedGroups
public import ColdIsingPlusStart.Ising.SweepPaths

/-!
# The setting of `Ising/SweepPaths` for the groups of walls of an interface

Let `U` be an interface with the flat ground state and `G` one of its groups of walls.  The columns
of `U` are those of `remove U G`, shifted over each cell by the height of the configuration that
consists of `G` alone, except over the irregular cells of `G`.  Here it is shown that this is the
situation described by `SweepPaths.Setting`.

* `signs`: the columns of `Ising/Walls/Defs`, with values in `ZMod 2`.
* `rise G`, `covered G`, `nearCells G`, `irregular G`: the height of the group over each cell, the
  cells over which it changes the ground state, the cells near its walls, its irregular cells.
* `around_group`: **around each vertex either all cells are near the group, or all of them are
  regular and the height of the group is constant.**
* `floorOf`: the height of the floor on which the group stands.
* `setting`: the setting.  What remains as a hypothesis are bounds: for the heights and the sizes of
  the groups, for the distance from the level, and for the number of plaquettes near a group.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupSetting

open Walls (Cell Col Piece Facts Regular bad near vset dir height shift facts_of_two_le)
open Walls.Compose (height_flat isConfig_compose compose_congr)
open Groups (Separate IsGroup plaqs root mem_support)
open Contours (Site spins bd ind NoBubble)
open Frame (ground columns wallsOf groupsOf remove flatInterfaces columns_remove eq_of_remove_eq
  mem_groupsOf walls_of_interface)
open Stack (stack)

/-! ## 1. Columns with values in `ZMod 2` -/

section Signs

variable {k : ℕ}

/-- The columns `a` with values in `ZMod 2`. -/
def signs (a : Cell k → Col) (v : Site k) (z : ℤ) : ZMod 2 :=
  ((a v z : ℤ) : ZMod 2)

theorem signs_of_flat {a : Cell k → Col} {v : Site k} {T : ℤ} (h : a v = Walls.flat T) :
    signs a v = Slide.flat T := by
  funext z
  change ((a v z : ℤ) : ZMod 2) = if z < T then 1 else 0
  rw [h]
  change (((if z < T then 1 else 0 : ℤ)) : ZMod 2) = if z < T then 1 else 0
  by_cases hz : z < T
  · rw [ite_eq_left hz, ite_eq_left hz, Int.cast_one]
  · rw [ite_eq_right hz, ite_eq_right hz, Int.cast_zero]

/-- The columns of a set of sites belong to its spins. -/
theorem stack_columns (U : Finset (Site (k + 1))) :
    stack (signs (columns U)) = spins (ground k) U := by
  funext x
  have e : (Fin.cons (x 0) (Fin.tail x) : Site (k + 1)) = x := Fin.cons_self_tail x
  change ((((spins (ground k) U (Fin.cons (x 0) (Fin.tail x) : Site (k + 1))).val : ℕ) : ℤ) :
    ZMod 2) = spins (ground k) U x
  rw [e, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem spins_injective {η : Site (k + 1) → ZMod 2} {U V : Finset (Site (k + 1))}
    (h : spins η U = spins η V) : U = V := by
  refine Contours.ext_ind fun x ↦ ?_
  have h₁ : η x + ind U x = η x + ind V x := congrFun h x
  exact add_left_cancel h₁

end Signs

/-! ## 2. The cells of a group -/

section Cells

variable {k : ℕ} {F G : Finset (Cell k → Col)}

/-- The height of the group over each cell. -/
noncomputable def rise (G : Finset (Cell k → Col)) (x : Site k) : ℤ :=
  height (Groups.conf G x)

open scoped Classical in
/-- The cells near the walls of the group. -/
noncomputable def nearCells (G : Finset (Cell k → Col)) : Finset (Site k) :=
  G.biUnion Groups.support

theorem mem_nearCells (hG : Separate G) {x : Site k} :
    x ∈ nearCells G ↔ ∃ b ∈ G, x ∈ near (bad b) := by
  unfold nearCells
  rw [Finset.mem_biUnion]
  exact exists_congr fun b ↦ and_congr_right fun hb ↦ mem_support (hG.1 b hb).config

/-- The irregular cells of the group. -/
def irregular (G : Finset (Cell k → Col)) : Set (Site k) :=
  {x | ∃ b ∈ G, ¬ Regular (b x)}

open scoped Classical in
/-- The cells over which the group changes the ground state. -/
noncomputable def covered (G : Finset (Cell k → Col)) : Finset (Site k) :=
  if h : {x | Groups.conf G x ≠ Walls.flat 0}.Finite then h.toFinset else ∅

theorem mem_covered (hk : 2 ≤ k) (hG : Separate G) {x : Site k} :
    x ∈ covered G ↔ Groups.conf G x ≠ Walls.flat 0 := by
  have h : {x | Groups.conf G x ≠ Walls.flat 0}.Finite :=
    (isConfig_compose (facts_of_two_le hk) hG.isFamily).finite
  unfold covered
  rw [dite_eq_left h, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem mem_covered_of_rise (hk : 2 ≤ k) (hG : Separate G) {x : Site k} (h : rise G x ≠ 0) :
    x ∈ covered G := by
  refine (mem_covered hk hG).2 fun e ↦ h ?_
  unfold rise
  rw [e]
  exact height_flat 0

/-- A function on the cells that does not change across the faces at a vertex is constant on the
cells around this vertex. -/
theorem const_around {A : Type*} {f : Site k → A} {u : Site k}
    (h : ∀ x i, Stack.Around u x → Stack.Around u (x + dir i) → f x = f (x + dir i)) {v : Site k}
    (hv : Stack.Around u v) : f v = f u := by
  obtain ⟨w, hw⟩ : ∃ w : Finset (Fin k) → Site k, ∀ S j, w S j = if j ∈ S then v j else u j :=
    ⟨fun S j ↦ if j ∈ S then v j else u j, fun _ _ ↦ rfl⟩
  have hin : ∀ S j, j ∈ S → w S j = v j := fun S j hj ↦ (hw S j).trans (ite_eq_left hj)
  have hnot : ∀ S j, j ∉ S → w S j = u j := fun S j hj ↦ (hw S j).trans (ite_eq_right hj)
  have haround : ∀ S, Stack.Around u (w S) := by
    intro S j
    by_cases hj : j ∈ S
    · rw [hin S j hj]
      exact hv j
    · rw [hnot S j hj]
      constructor <;> omega
  have key : ∀ S : Finset (Fin k), f (w S) = f u := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact congrArg f (funext fun j ↦ hnot ∅ j (Finset.notMem_empty j))
    | insert i S hi ih =>
      have hother : ∀ j, j ≠ i → w (insert i S) j = w S j := by
        intro j hj
        by_cases hjS : j ∈ S
        · rw [hin S j hjS, hin _ j (Finset.mem_insert_of_mem hjS)]
        · rw [hnot S j hjS, hnot _ j fun h' ↦ hjS ((Finset.mem_insert.1 h').resolve_left hj)]
      have h₁ : v i = u i ∨ v i = u i + 1 := by
        have h₂ := hv i
        omega
      rcases h₁ with e | e
      · have e' : w (insert i S) = w S := by
          funext j
          by_cases hj : j = i
          · rw [hj, hin _ i (Finset.mem_insert_self i S), hnot S i hi, e]
          · exact hother j hj
        rw [e', ih]
      · have e' : w (insert i S) = w S + dir i := by
          funext j
          change w (insert i S) j = w S j + (Pi.single i 1 : Site k) j
          by_cases hj : j = i
          · rw [hj, hin _ i (Finset.mem_insert_self i S), hnot S i hi, e, Pi.single_eq_same]
          · rw [hother j hj, Pi.single_eq_of_ne hj, add_zero]
        have h₂ : Stack.Around u (w S + dir i) := by
          rw [← e']
          exact haround _
        rw [e', ← h (w S) i (haround S) h₂, ih]
  have e : w Finset.univ = v := funext fun j ↦ hin _ j (Finset.mem_univ j)
  rw [← e]
  exact key _

/-- **Around a vertex** either all cells are near the group, or all of them are regular and the
height of the group is the same over all of them. -/
theorem around_group (hk : 2 ≤ k) (hG : Separate G) (u : Site k) :
    (∀ v, Stack.Around u v → v ∈ (nearCells G : Set (Site k))) ∨
      (∀ v, Stack.Around u v → v ∉ irregular G) ∧
        ∀ v w, Stack.Around u v → Stack.Around u w → rise G v = rise G w := by
  have P : Facts k := facts_of_two_le hk
  -- the vertex
  obtain ⟨p, hp⟩ : ∃ p : Cell k, ∀ j, p j = u j + 1 := ⟨fun j ↦ u j + 1, fun _ ↦ rfl⟩
  have hverts : ∀ v : Cell k, Stack.Around u v → p ∈ (Piece.cell v).verts := by
    intro v hv
    change ∀ j, v j ≤ p j ∧ p j ≤ v j + 1
    intro j
    have h₁ := hv j
    rw [hp]
    constructor <;> omega
  by_cases h : ∃ b ∈ G, p ∈ vset (bad b)
  · obtain ⟨b, hb, h'⟩ := h
    exact Or.inl fun v hv ↦
      Finset.mem_coe.2 ((mem_nearCells hG).2 ⟨b, hb, p, h', hverts v hv⟩)
  · have hreg : ∀ v, Stack.Around u v → v ∉ irregular G := by
      intro v hv h'
      obtain ⟨b, hb, hr⟩ := h'
      exact h ⟨b, hb, Piece.cell v, hr, hverts v hv⟩
    have hconst : ∀ v, Stack.Around u v → Groups.conf G v = Groups.conf G u := by
      intro v hv
      refine compose_congr P hG.isFamily fun b hb ↦ ?_
      rcases (@Finset.mem_insert _ (_) _ _ _).1 hb with e | hb
      · rw [e]
      · refine const_around (f := b) (fun x i hx hx' ↦ ?_) hv
        by_contra hne
        exact h ⟨b, hb, Piece.face x i, hne, P.mem_face.2 ⟨hverts x hx, hverts _ hx'⟩⟩
    exact Or.inr ⟨hreg, fun v w hv hw ↦
      congrArg height ((hconst v hv).trans (hconst w hw).symm)⟩

open scoped Classical in
/-- Over a regular cell of the group, removing the group shifts the column by its height. -/
theorem conf_eq_shift (hk : 2 ≤ k) (hF : Separate F) (hG : G ⊆ F) {x : Site k}
    (hx : x ∉ irregular G) :
    Groups.conf F x = shift (rise G x) (Groups.conf (F \ G) x) := by
  have P : Facts k := facts_of_two_le hk
  have h : ∀ b ∈ G, Regular (b x) := by
    intro b hb
    by_contra h'
    exact hx ⟨b, hb, h'⟩
  have e : rise G x = ∑ b ∈ G, height (b x) := by
    unfold rise
    rw [Groups.conf_of_regular P (hF.subset hG) h]
    exact height_flat _
  rw [e]
  exact Groups.conf_sdiff P hF G hG h

open scoped Classical in
/-- The height of the floor on which the group `G` stands among the walls `F`. -/
noncomputable def floorOf (F G : Finset (Cell k → Col)) : ℤ :=
  if h : ∃ T : ℤ, ∀ b ∈ G, ∀ x ∈ near (bad b), Groups.conf (F \ G) x = Walls.flat T then h.choose
  else 0

open scoped Classical in
theorem floorOf_spec (hk : 2 ≤ k) (hF : Separate F) (hG : IsGroup plaqs (root k) F G) :
    ∀ b ∈ G, ∀ x ∈ near (bad b), Groups.conf (F \ G) x = Walls.flat (floorOf F G) := by
  have h : ∃ T : ℤ, ∀ b ∈ G, ∀ x ∈ near (bad b), Groups.conf (F \ G) x = Walls.flat T := by
    obtain ⟨T, hT, _⟩ := Groups.exists_floor hk hF hG
    exact ⟨T, fun b hb x hx ↦ (hT b hb x hx).1⟩
  unfold floorOf
  rw [dite_eq_left h]
  exact h.choose_spec

end Cells

/-! ## 3. The setting -/

section Main

variable {m : ℕ}

/-- What the labels know about an interface and one of its groups: the group and its floor. -/
noncomputable def key
    (i : (_ : Finset (Site (m + 1 + 1))) × Finset (Cell (m + 1) → Col)) :
    Finset (Cell (m + 1) → Col) × ℤ :=
  (i.2, floorOf (wallsOf i.1) i.2)

/-- **The setting for the groups of the interfaces in `𝒯`.** -/
theorem setting (hk : 2 ≤ m + 1) {Λ₀ D : Finset (Site (m + 1 + 1))}
    {𝒯 : Finset (Finset (Site (m + 1 + 1)))} (h𝒯 : 𝒯 ⊆ flatInterfaces Λ₀) {H B R M N : ℕ}
    (hD : ∀ i ∈ 𝒯.sigma groupsOf, remove i.1 i.2 ⊆ D)
    (hH : ∀ i ∈ 𝒯.sigma groupsOf, ∀ v, |rise i.2 v| ≤ H)
    (hR : ∀ i ∈ 𝒯.sigma groupsOf, (covered i.2).card ≤ R)
    (hB : ∀ i ∈ 𝒯.sigma groupsOf, Slide.Window B (signs (columns (remove i.1 i.2))))
    (hroom : ∀ i ∈ 𝒯.sigma groupsOf, ∀ x ∉ D, Fin.tail x ∈ covered i.2 →
      x 0 < -((B : ℤ) + H + 1) ∨ (B : ℤ) + H + 1 ≤ x 0)
    (hM : ∀ (u : Site (m + 1)) (A : Finset (Finset (Cell (m + 1) → Col) × ℤ)),
      (∀ q ∈ A, ∃ i ∈ 𝒯.sigma groupsOf, key i = q ∧ u ∈ covered q.1) → A.card ≤ M)
    (hN : ∀ i ∈ 𝒯.sigma groupsOf, ∀ l : Slide.Label m, Slide.Good (rise i.2) (covered i.2) H B l →
      ∀ Q ⊆ SweepPaths.nearby (nearCells i.2 ∪ Slide.slice (rise i.2) (covered i.2) l) 3,
        Slide.area Q (Slide.raised (signs (columns (remove i.1 i.2))) (rise i.2)) ≤ (N : ℕ∞)) :
    SweepPaths.Setting (ground (m + 1)) D (𝒯.sigma groupsOf) key (fun q ↦ rise q.1)
      (fun q ↦ covered q.1) (fun q ↦ nearCells q.1) (fun q ↦ irregular q.1) (fun q ↦ q.2)
      (fun i ↦ signs (columns (remove i.1 i.2))) (fun i ↦ signs (columns i.1)) H B R M N := by
  have hdata : ∀ i ∈ 𝒯.sigma groupsOf, i.1 ∈ flatInterfaces Λ₀ ∧ i.2 ∈ groupsOf i.1 ∧
      Separate (wallsOf i.1) ∧ IsGroup plaqs (root (m + 1)) (wallsOf i.1) i.2 ∧
        Separate i.2 := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.1 hi
    have h₃ := (walls_of_interface hk (h𝒯 h₁)).1
    have h₄ := mem_groupsOf.1 h₂
    exact ⟨h𝒯 h₁, h₂, h₃, h₄, h₃.subset h₄.subset⟩
  refine
    { support := fun i hi v hv ↦ mem_covered_of_rise hk (hdata i hi).2.2.2.2 hv
      height := hH
      size := hR
      parts := fun i hi u ↦ around_group hk (hdata i hi).2.2.2.2 u
      floor := fun i hi v hv ↦ ?_
      moved := fun i hi v hv z ↦ ?_
      interface := fun i hi ↦ ?_
      window := hB
      ground := fun i hi x hx ↦ ?_
      room := hroom
      distinct := fun i hi j hj hij ha ↦ ?_
      few := fun u ↦ hM u _ fun q hq ↦ ?_
      load := hN }
  · -- near the group the other walls are flat
    obtain ⟨hU, _, hF, hG, hG'⟩ := hdata i hi
    obtain ⟨b, hb, hvb⟩ := (mem_nearCells hG').1 (Finset.mem_coe.1 hv)
    refine signs_of_flat ?_
    rw [columns_remove hk hU i.2]
    exact floorOf_spec hk hF hG b hb v hvb
  · -- outside the irregular cells the columns are shifted
    obtain ⟨hU, _, hF, hG, _⟩ := hdata i hi
    have h₁ := conf_eq_shift hk hF hG.subset hv
    rw [(walls_of_interface hk hU).2.1, ← columns_remove hk hU i.2] at h₁
    change ((columns i.1 v z : ℤ) : ZMod 2) = _
    rw [h₁]
    rfl
  · -- the interface has no bubbles
    have h₁ := (hdata i hi).1
    unfold flatInterfaces at h₁
    rw [stack_columns]
    exact ((@Finset.mem_filter _ _ (_) _ _).1 h₁).2
  · -- outside the region there is the ground state
    have h₁ : x ∉ remove i.1 i.2 := fun h' ↦ hx (hD i hi h')
    rw [stack_columns]
    change ground (m + 1) x + ind (remove i.1 i.2) x = ground (m + 1) x
    rw [Contours.ind_of_notMem h₁, add_zero]
  · -- the group and the rest determine the interface
    obtain ⟨hU, hGU, _⟩ := hdata i hi
    obtain ⟨hV, hGV, _⟩ := hdata j hj
    have h₁ : i.2 = j.2 := congrArg Prod.fst hij
    have h₂ : spins (ground (m + 1)) (remove i.1 i.2) =
        spins (ground (m + 1)) (remove j.1 j.2) := by
      rw [← stack_columns, ← stack_columns]
      exact congrArg stack ha
    have h₃ := spins_injective h₂
    rw [← h₁] at h₃ hGV
    exact Sigma.ext (eq_of_remove_eq hk hU hV hGU hGV h₃) (heq_of_eq h₁)
  · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, hi, e⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 h₁
    exact ⟨i, hi, e, h₂⟩

/-- **The paths of step B end at the interface without the group.** -/
theorem eq_remove {U V : Finset (Site (m + 1 + 1))} {G : Finset (Cell (m + 1) → Col)}
    (h : spins (ground (m + 1)) V = stack (signs (columns (remove U G)))) : V = remove U G := by
  rw [stack_columns] at h
  exact spins_injective h

end Main

end ColdIsing.GroupSetting
