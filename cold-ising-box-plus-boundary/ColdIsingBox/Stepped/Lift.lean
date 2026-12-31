/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Graft
public import ColdIsingBox.Ising.CappedGroups
public import ColdIsingBox.Ising.GroupSetting
public import ColdIsingBox.Ising.RearrangePaths

/-!
# Flat flip paths, carried to the stepped boundary condition

Let `U` be a stepped interface and `G` one of its standard groups.  Let `flatOf g U` be the flat
interface made by *all* finite walls of `U`, those of the special group included.

* `base_regular`: the base is flat at each cell which `G` covers or where `G` is irregular.  So the
  special walls nested inside `G` cause no difficulty: they belong to the flat interface.
* `mem_groupsOf_flatOf`: `G` is a group of `flatOf g U`.
* `lift_flatOf`, `lift_remove_flatOf`: grafting onto the base carries `flatOf g U` to `U`, and
  `remove (flatOf g U) G` to `removeW g U G`.
* `lift_path`: a path of single flips of flat interfaces which changes only cells where the base is
  flat is carried to a path of single flips of stepped interfaces.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site spins ind)

variable {k : ℕ} {g : Cell k → ℤ} {b₀ : Cell k → Col} {F G : Finset (Cell k → Col)}
  {U W W' Λ : Finset (Site (k + 1))}

/-! ## 1. The base is flat where a group acts -/

/-- **Near a bad piece of the base a group of walls does nothing.** -/
theorem base_flat (hk : 2 ≤ k) (hF : IsFamily g b₀ F) (hG : G ⊆ F) {x : Cell k}
    (hx : x ∈ near (bad b₀)) :
    x ∉ GroupSetting.irregular G ∧ Groups.conf G x = Walls.flat 0 := by
  have P : Facts k := facts_of_two_le hk
  have hGs : Groups.Separate G :=
    ⟨fun b hb ↦ hF.standard b (hG hb), fun b hb b' hb' h ↦ hF.apart b (hG hb) b' (hG hb') h⟩
  obtain ⟨v, ⟨p, hp, hvp⟩, hvx⟩ := hx
  obtain ⟨w, hw, hpw⟩ := P.exists_wall hp
  have hxw : x ∈ near w := ⟨v, ⟨p, hpw, hvp⟩, hvx⟩
  have hvs : vset w ⊆ vset (bad b₀) := by
    rintro u ⟨q, hq, h⟩
    exact ⟨q, P.subset hw hq, h⟩
  have hreg : ∀ y ∈ near w, ∀ b ∈ G, Regular (b y) := fun y hy b hb ↦
    regular_of_near (b := b) (w := w) ((hF.apart_base b (hG hb)).symm.mono_right hvs) hy
  have hconst : ∀ y ∈ near w, Groups.conf G y = Groups.conf G x := by
    intro y hy
    refine P.const_near (f := Groups.conf G) hw (fun z i u hu huw ↦ ?_) y hy x hxw
    refine compose_congr P hGs.isFamily fun b hb ↦ ?_
    rcases (@Finset.mem_insert _ (_) _ _ _).1 hb with e | hb
    · rw [e]
    · by_contra hne
      exact Set.disjoint_left.1 (hF.apart_base b (hG hb)) (hvs huw)
        ⟨Piece.face z i, hne, hu⟩
  refine ⟨fun ⟨b, hb, hr⟩ ↦ hr (hreg x hxw b hb), ?_⟩
  by_contra hne
  have hfin : (near w).Finite :=
    (GroupSetting.covered G).finite_toSet.subset fun y hy ↦
      (GroupSetting.mem_covered hk hGs).2 (by rw [hconst y hy]; exact hne)
  have hwfin : w.Finite := by
    refine ((hfin.image Piece.cell).union
      (Set.finite_iUnion fun i : Fin k ↦ hfin.image fun y ↦ Piece.face y i)).subset fun q hq ↦ ?_
    cases q with
    | cell y => exact Or.inl ⟨y, P.near_cell hq, rfl⟩
    | face y i => exact Or.inr (Set.mem_iUnion.2 ⟨i, y, (P.near_face hq).1, rfl⟩)
  exact hF.infinite w hw hwfin

/-- **The base is flat wherever a finite wall group covers or is irregular.** -/
theorem base_regular (hk : 2 ≤ k) (hF : IsFamily g b₀ F) (hG : G ⊆ F) {x : Cell k}
    (hx : ¬ Regular (b₀ x)) :
    x ∉ GroupSetting.irregular G ∧ Groups.conf G x = Walls.flat 0 :=
  base_flat hk hF hG (near_of_irregular (facts_of_two_le hk) hx)

/-! ## 2. Restricting the family of walls -/

/-- A group stays a group if walls outside it are dropped. -/
theorem isGroup_restrict {ι : Type*} {n : ι → Cell k → ℕ} {r : ℕ → ℝ} {B B' H : Finset ι}
    (hr : ∀ m, 1 ≤ m → 1 ≤ r m) (hmono : Monotone r) (hH : Groups.IsGroup n r B H)
    (h₁ : H ⊆ B') (h₂ : B' ⊆ B) : Groups.IsGroup n r B' H := by
  have hload : ∀ c ∈ H, ∀ u, n c u ≠ 0 → Groups.load n B' u = Groups.load n B u := by
    intro c hc u hu
    refine le_antisymm (Finset.sum_le_sum_of_subset h₂) ?_
    rw [Groups.IsGroup.load_eq hr hH hc hu]
    exact Finset.sum_le_sum_of_subset h₁
  have hH' := hH
  obtain ⟨b, -, h⟩ := hH'
  have hbH : b ∈ H := (h b).2 Relation.ReflTransGen.refl
  refine ⟨b, h₁ hbH, fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · have key : ∀ d, Relation.ReflTransGen (Groups.Link n r B) b d →
        Relation.ReflTransGen (Groups.Link n r B') b d := by
      intro d hd
      induction hd with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d hbc hcd ih =>
        have hcH : c ∈ H := (h c).2 hbc
        have hdH : d ∈ H := (h d).2 (hbc.tail hcd)
        obtain ⟨-, -, u, u', hu, hu', hle⟩ := hcd
        refine ih.tail ⟨h₁ hcH, h₁ hdH, u, u', hu, hu', ?_⟩
        rw [hload c hcH u hu, hload d hdH u' hu']
        exact hle
    exact key c ((h c).1 hc)
  · induction hc with
    | refl => exact hbH
    | @tail c d _ hcd ih =>
      obtain ⟨-, hdB, u, u', hu, hu', hle⟩ := hcd
      refine (hH.mem_iff ih d).2 (Relation.ReflTransGen.single
        ⟨hH.subset ih, h₂ hdB, u, u', hu, hu', ?_⟩)
      rw [hload c ih u hu] at hle
      exact hle.trans (add_le_add le_rfl (hmono (Finset.sum_le_sum_of_subset h₂)))

theorem root_monotone (k : ℕ) : Monotone (Groups.root k) := fun _ _ h ↦
  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 h) (by positivity)

/-! ## 3. The flat interface of all finite walls, and the lift -/

/-- The flat interface made by all finite walls of `U`. -/
noncomputable def flatOf (g : Cell k → ℤ) (U : Finset (Site (k + 1))) : Finset (Site (k + 1)) :=
  sitesOf 0 (Groups.conf (walls g U))

/-- The stepped interface obtained from the flat one `W` by grafting it onto the base `b₀`. -/
noncomputable def lift (g : Cell k → ℤ) (b₀ : Cell k → Col) (W : Finset (Site (k + 1))) :
    Finset (Site (k + 1)) :=
  sitesOf g (graft b₀ (cols 0 W))

theorem frame_columns_eq (W : Finset (Site (k + 1))) : Frame.columns W = cols 0 W :=
  Frame.columns_eq W

theorem cols_flatOf (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    cols 0 (flatOf g U) = Groups.conf (walls g U) :=
  cols_sitesOf (isConfig_compose (facts_of_two_le hk) (separate_walls hk hg U).isFamily)

theorem wallsOf_flatOf (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    Frame.wallsOf (flatOf g U) = walls g U := by
  unfold Frame.wallsOf
  rw [frame_columns_eq, cols_flatOf hk hg]
  exact family_compose (facts_of_two_le hk) (separate_walls hk hg U).isFamily

/-- The flat interface is an interface. -/
theorem flatOf_mem (hk : 2 ≤ k) (hg : Tame g) (hU : IsInterface (cols g U)) :
    flatOf g U ∈ Frame.flatInterfaces (flatOf g U) := by
  have P := facts_of_two_le hk
  refine (Frame.mem_flatInterfaces hk).2 ⟨subset_rfl, ?_⟩
  have hc : IsConfig 0 (Groups.conf (walls g U)) :=
    isConfig_compose P (separate_walls hk hg U).isFamily
  rw [frame_columns_eq, cols_flatOf hk hg]
  refine (isInterface_iff_of_zero hk P hc).2 fun b hb ↦ ?_
  have e : Walls.family (Groups.conf (walls g U)) = walls g U :=
    family_compose P (separate_walls hk hg U).isFamily
  rw [e] at hb
  exact ((isInterface_iff hk P (isConfig_cols g U) (hg _ (isConfig_cols g U))).1 hU).2 b hb

/-- **A standard group of the stepped interface is a group of the flat one.** -/
theorem mem_groupsOf_flatOf (hk : 2 ≤ k) (hg : Tame g) (hG : G ∈ stdGroups g U) :
    G ∈ Frame.groupsOf (flatOf g U) := by
  refine Frame.mem_groupsOf.2 ?_
  rw [wallsOf_flatOf hk hg]
  exact isGroup_restrict (Groups.one_le_root hk) (root_monotone k) (isGroup_of_std hG)
    (stdGroups_subset hG) (Finset.subset_insert _ _)

theorem compose_empty (hk : 2 ≤ k) (b₀ : Cell k → Col) : compose b₀ ∅ = b₀ := by
  funext x
  rw [compose_of_mem (facts_of_two_le hk) (Finset.mem_insert_self b₀ ∅) fun b' hb' hne ↦
    absurd ((Finset.mem_insert.1 hb').resolve_right (Finset.notMem_empty b')) hne]
  have e : (insert b₀ (∅ : Finset (Cell k → Col))).erase b₀ = ∅ := by
    rw [Finset.erase_insert (Finset.notMem_empty b₀)]
  rw [e, Finset.sum_empty, shift_zero]

/-- Grafting the walls `F` onto the base gives the interface with these walls. -/
theorem graft_conf (hk : 2 ≤ k) (hF : IsFamily g b₀ F) :
    Compatible b₀ (Groups.conf F) ∧ compose b₀ F = graft b₀ (Groups.conf F) := by
  have hsep : Groups.Separate F := ⟨hF.standard, hF.apart⟩
  have h := graft_compose (facts_of_two_le hk) hF (subset_rfl : F ⊆ F) hsep
  rwa [Finset.sdiff_self, compose_empty hk] at h

theorem lift_flatOf (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    lift g (baseWall g U) (flatOf g U) = U := by
  refine eq_of_cols_eq (g := g) ?_
  unfold lift
  rw [cols_flatOf hk hg, ← (graft_conf hk (isFamily_walls hk hg U)).2, cols_eq_compose hk hg]
  exact cols_sitesOf (isConfig_cols g U)

/-- **Removal of a group commutes with the lift.** -/
theorem lift_remove_flatOf (hk : 2 ≤ k) (hg : Tame g) (hU : IsInterface (cols g U))
    (G : Finset (Cell k → Col)) :
    lift g (baseWall g U) (Frame.remove (flatOf g U) G) = removeW g U G := by
  have hF := isFamily_sdiff hk hg U G
  have e : cols 0 (Frame.remove (flatOf g U) G) = Groups.conf (walls g U \ G) := by
    rw [← frame_columns_eq, Frame.columns_remove hk (flatOf_mem hk hg hU) G,
      wallsOf_flatOf hk hg]
  unfold lift removeW
  rw [e, ← (graft_conf hk hF).2]

/-! ## 4. Paths -/

/-- The site of the stepped interface that belongs to the site `v` of the flat one. -/
noncomputable def upSite (b₀ : Cell k → Col) (v : Site (k + 1)) : Site (k + 1) :=
  Columns.site (Fin.tail v) (v 0 + height (b₀ (Fin.tail v)))

theorem cols_apply (g : Cell k → ℤ) (V : Finset (Site (k + 1))) (x : Cell k) (z : ℤ) :
    cols g V x z = (((Columns.ground g (Columns.site x z) + ind V (Columns.site x z)).val : ℕ) : ℤ) :=
  rfl

theorem cols_eq_iff_mem (g : Cell k → ℤ) (V V' : Finset (Site (k + 1))) (x : Cell k) (z : ℤ) :
    cols g V x z = cols g V' x z ↔ (Columns.site x z ∈ V ↔ Columns.site x z ∈ V') := by
  rw [cols_apply, cols_apply, Nat.cast_inj, (ZMod.val_injective 2).eq_iff, add_right_inj]
  unfold ind
  by_cases h : Columns.site x z ∈ V <;> by_cases h' : Columns.site x z ∈ V' <;> simp [h, h']

theorem site_tail (y : Site (k + 1)) : Columns.site (Fin.tail y) (y 0) = y :=
  Fin.cons_self_tail y

theorem site_eq_iff {x x' : Cell k} {z z' : ℤ} :
    Columns.site x z = Columns.site x' z' ↔ x = x' ∧ z = z' := by
  change (Fin.cons z x : Fin (k + 1) → ℤ) = Fin.cons z' x' ↔ _
  rw [Fin.cons_inj, and_comm]

theorem isConfig_graft (hk : 2 ≤ k) {a : Cell k → Col} (hb : IsConfig g b₀) (ha : IsConfig 0 a)
    (hc : Compatible b₀ a) : IsConfig g (graft b₀ a) where
  column x := by
    unfold graft
    split_ifs
    · exact isColumn_shift (ha.column x) _
    · exact isColumn_shift (hb.column x) _
  finite := by
    have P := facts_of_two_le hk
    refine (hb.finite.union ha.finite).subset fun x hx ↦ ?_
    by_contra h
    obtain ⟨h₁, h₂⟩ := not_or.1 h
    have e₁ : b₀ x = Walls.flat (g x) := not_not.1 h₁
    have e₂ : a x = Walls.flat 0 := not_not.1 h₂
    refine hx ?_
    unfold graft
    rw [if_pos ⟨g x, e₁⟩, e₁, e₂, height_flat, P.shift_flat, zero_add]

theorem eq_symmDiff_singleton {α : Type*} [DecidableEq α] {A B : Finset α} {p : α}
    (h : ∀ y, y ≠ p → (y ∈ B ↔ y ∈ A)) (hp : ¬ (p ∈ B ↔ p ∈ A)) : B = symmDiff A {p} := by
  ext y
  rw [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hy : y = p
  · subst hy
    tauto
  · have := h y hy
    tauto

/-- **One flip where the base is flat** is one flip of the stepped interface. -/
theorem lift_step (hk : 2 ≤ k) (hb : IsConfig g b₀) {v : Site (k + 1)}
    (e : W' = symmDiff W {v}) (hr : Regular (b₀ (Fin.tail v))) (hc : Compatible b₀ (cols 0 W)) :
    Compatible b₀ (cols 0 W') ∧ lift g b₀ W' = symmDiff (lift g b₀ W) {upSite b₀ v} := by
  have hmem : ∀ y, y ∈ W' ↔ ¬ (y ∈ W ↔ y = v) := by
    intro y
    rw [e, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  have hcols : ∀ x z, (x, z) ≠ (Fin.tail v, v 0) → cols 0 W' x z = cols 0 W x z := by
    intro x z h
    refine (cols_eq_iff_mem 0 W' W x z).2 ?_
    have hne : Columns.site x z ≠ v := by
      intro h'
      rw [← site_tail v, site_eq_iff] at h'
      exact h (by rw [h'.1, h'.2])
    rw [hmem]
    tauto
  have hc' : Compatible b₀ (cols 0 W') := by
    intro x
    by_cases hx : x = Fin.tail v
    · exact Or.inl (by rw [hx]; exact hr)
    · have h : cols 0 W' x = cols 0 W x := funext fun z ↦
        hcols x z fun h ↦ hx (congrArg Prod.fst h)
      rw [h]
      exact hc x
  refine ⟨hc', ?_⟩
  have e₁ : cols g (lift g b₀ W) = graft b₀ (cols 0 W) :=
    cols_sitesOf (isConfig_graft hk hb (isConfig_cols 0 W) hc)
  have e₂ : cols g (lift g b₀ W') = graft b₀ (cols 0 W') :=
    cols_sitesOf (isConfig_graft hk hb (isConfig_cols 0 W') hc')
  obtain ⟨p, hp⟩ : ∃ p, p = Columns.site (Fin.tail v) (v 0 + height (b₀ (Fin.tail v))) :=
    ⟨_, rfl⟩
  have hpe : upSite b₀ v = p := hp.symm
  rw [hpe]
  generalize lift g b₀ W = A at e₁ ⊢
  generalize lift g b₀ W' = B at e₂ ⊢
  refine eq_symmDiff_singleton (fun y hy ↦ ?_) ?_
  · have h := graft_change (c := b₀) (a := cols 0 W) (a' := cols 0 W') hr hcols (Fin.tail y)
      (y 0) (fun h ↦ hy (by
        obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ h
        rw [hp, ← h₂, ← h₁, site_tail])) hc hc'
    rw [← e₁, ← e₂, cols_eq_iff_mem, site_tail] at h
    exact h
  · intro h
    have h₁ : cols g B (Fin.tail v) (v 0 + height (b₀ (Fin.tail v))) =
        cols g A (Fin.tail v) (v 0 + height (b₀ (Fin.tail v))) :=
      (cols_eq_iff_mem _ _ _ _ _).2 (by rw [← hp]; exact h)
    have h₂ : ∀ a : Cell k → Col,
        graft b₀ a (Fin.tail v) (v 0 + height (b₀ (Fin.tail v))) = a (Fin.tail v) (v 0) := by
      intro a
      unfold graft
      rw [if_pos hr]
      change a (Fin.tail v) (v 0 + height (b₀ (Fin.tail v)) - height (b₀ (Fin.tail v))) = _
      rw [add_sub_cancel_right]
    rw [e₁, e₂, h₂, h₂, cols_eq_iff_mem, site_tail, hmem] at h₁
    have h₃ : v = v := rfl
    tauto

/-- **A path of single flips where the base is flat** is carried to a path of single flips. -/
theorem lift_path (hk : 2 ≤ k) (hb : IsConfig g b₀) {len : ℕ} {V : ℕ → Finset (Site (k + 1))}
    {v : ℕ → Site (k + 1)} (hstep : ∀ j < len, V (j + 1) = V j ∨ V (j + 1) = symmDiff (V j) {v j})
    (hreg : ∀ j < len, V (j + 1) ≠ V j → Regular (b₀ (Fin.tail (v j))))
    (h₀ : Compatible b₀ (cols 0 (V 0))) :
    (∀ j ≤ len, Compatible b₀ (cols 0 (V j))) ∧
      ∀ j < len, lift g b₀ (V (j + 1)) = lift g b₀ (V j) ∨
        lift g b₀ (V (j + 1)) = symmDiff (lift g b₀ (V j)) {upSite b₀ (v j)} := by
  have key : ∀ j < len, Compatible b₀ (cols 0 (V j)) →
      Compatible b₀ (cols 0 (V (j + 1))) ∧
        (lift g b₀ (V (j + 1)) = lift g b₀ (V j) ∨
          lift g b₀ (V (j + 1)) = symmDiff (lift g b₀ (V j)) {upSite b₀ (v j)}) := by
    intro j hj hc
    by_cases h : V (j + 1) = V j
    · rw [h]
      exact ⟨hc, Or.inl rfl⟩
    · have h' := lift_step hk hb ((hstep j hj).resolve_left h) (hreg j hj h) hc
      exact ⟨h'.1, Or.inr h'.2⟩
  have hcomp : ∀ j ≤ len, Compatible b₀ (cols 0 (V j)) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ h₀
    | succ j ih => exact fun hj ↦ (key j hj (ih (Nat.le_of_succ_le hj))).1
  exact ⟨hcomp, fun j hj ↦ (key j hj (hcomp j hj.le)).2⟩

/-- **The first part of the flat removal paths is carried over.**  It makes the columns over the
group flat, and ends at the lift of the rearranged interface. -/
theorem lift_first_part (hk : 2 ≤ k) (hg : Tame g) (hU : IsInterface (cols g U))
    (hG : G ∈ stdGroups g U) :
    let i : Frame.Pairs k := ⟨flatOf g U, G⟩
    lift g (baseWall g U) (RearrangePaths.path i 0) = U ∧
      ∀ j < RearrangePaths.steps i,
        lift g (baseWall g U) (RearrangePaths.path i (j + 1)) =
            lift g (baseWall g U) (RearrangePaths.path i j) ∨
          lift g (baseWall g U) (RearrangePaths.path i (j + 1)) =
            symmDiff (lift g (baseWall g U) (RearrangePaths.path i j))
              {upSite (baseWall g U) (RearrangePaths.flipped i j)} := by
  intro i
  have P := facts_of_two_le hk
  have hF := isFamily_walls hk hg U
  have h0 : RearrangePaths.path i 0 = flatOf g U := RearrangePaths.path_zero i
  refine ⟨by rw [h0]; exact lift_flatOf hk hg U, ?_⟩
  refine (lift_path (g := g) hk hF.config (len := RearrangePaths.steps i)
    (V := RearrangePaths.path i) (v := RearrangePaths.flipped i)
    (fun j hj ↦ Or.inr (RearrangePaths.path_succ hj)) (fun j hj _ ↦ ?_) ?_).2
  · have hsep : Groups.Separate G :=
      ⟨fun b hb ↦ hF.standard b (stdGroups_subset hG hb),
        fun b hb b' hb' h ↦ hF.apart b (stdGroups_subset hG hb) b' (stdGroups_subset hG hb') h⟩
    have h := RearrangePaths.flipped_mem hj
    rw [← site_tail (RearrangePaths.flipped i j)] at h
    have hirr := RearrangePaths.irregular_of_mem_flips P hsep h
    by_contra hb
    refine (base_regular hk hF (stdGroups_subset hG) hb).1 ?_
    by_contra hcon
    refine hirr ?_
    have hr : ∀ b ∈ G, Regular (b (Fin.tail (RearrangePaths.flipped i j))) := fun b hb' ↦ by
      by_contra h'
      exact hcon ⟨b, hb', h'⟩
    exact ⟨_, Groups.conf_of_regular P hsep hr⟩
  · rw [h0, cols_flatOf hk hg]
    exact (graft_conf hk hF).1

/-- **The second part of the flat removal paths is carried over.**  Here `V` is a path of single
flips whose states agree, outside the cells that `G` covers, with a state compatible with the base,
as in `SweepPaths.Setting.exists_labelled`. -/
theorem lift_second_part (hk : 2 ≤ k) (hF : IsFamily g b₀ F) (hG : G ⊆ F) {len : ℕ}
    {V : ℕ → Finset (Site (k + 1))} {v : ℕ → Site (k + 1)} {η a : Site (k + 1) → ZMod 2}
    (hstep : ∀ j < len, V (j + 1) = V j ∨ V (j + 1) = symmDiff (V j) {v j})
    (hout : ∀ j ≤ len, ∀ y : Site (k + 1), Fin.tail y ∉ GroupSetting.covered G → spins η (V j) y = a y)
    (h₀ : Compatible b₀ (cols 0 (V 0))) :
    (∀ j ≤ len, Compatible b₀ (cols 0 (V j))) ∧
      ∀ j < len, lift g b₀ (V (j + 1)) = lift g b₀ (V j) ∨
        lift g b₀ (V (j + 1)) = symmDiff (lift g b₀ (V j)) {upSite b₀ (v j)} := by
  have hGs : Groups.Separate G :=
    ⟨fun b hb ↦ hF.standard b (hG hb), fun b hb b' hb' h ↦ hF.apart b (hG hb) b' (hG hb') h⟩
  refine lift_path (g := g) hk hF.config hstep (fun j hj hne ↦ ?_) h₀
  have hv : Fin.tail (v j) ∈ GroupSetting.covered G := by
    by_contra h
    refine hne ?_
    have e : V (j + 1) = symmDiff (V j) {v j} := (hstep j hj).resolve_left hne
    have h₁ : spins η (V (j + 1)) (v j) = spins η (V j) (v j) :=
      (hout (j + 1) hj (v j) h).trans (hout j hj.le (v j) h).symm
    have h₂ : ind (V (j + 1)) (v j) = ind (V j) (v j) := add_left_cancel h₁
    have h₃ : v j ∈ V (j + 1) ↔ v j ∈ V j := by
      unfold ind at h₂
      by_cases a₁ : v j ∈ V (j + 1) <;> by_cases a₂ : v j ∈ V j <;> simp_all
    rw [e, Finset.mem_symmDiff, Finset.mem_singleton] at h₃
    tauto
  by_contra hb
  exact (GroupSetting.mem_covered hk hGs).1 hv (base_regular hk hF hG hb).2

end ColdIsing.Stepped
