/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Gain
public import ColdIsingBox.Ising.GroupRemoval
public import ColdIsingBox.Stepped.Groups

/-!
# Interfaces over a stepped ground state: walls, removal of walls, energy

The ground state has the heights `g`, which take the values `0` and `1` (a staircase).  A finite
set `U` of sites is the set where the spins differ from the ground state.  Its columns are a base,
which holds the infinite walls, and finitely many standard walls of the flat ground state.

* `cols_eq_compose`: the two together give back the columns.
* `flat_outside`: the standard walls are flat outside the base `Q` of the box.
* `cols_remove`, `walls_remove`, `base_remove`, `isInterface_remove`, `remove_mem`: standard walls
  can be removed; the others and the base stay.
* `gain_remove`: the number of plaquettes drops by the excess of the removed walls.  So the energy
  splits into that of the base and that of the standard walls.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd spins cost touching NoBubble Escapes)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder mem_cylinder InSlab)

variable {k : ℕ} {g : Cell k → ℤ} {U : Finset (Site (k + 1))} {A : Finset (Cell k → Col)}

/-- The columns of the interface `U` over the ground state with the heights `g`. -/
def cols (g : Cell k → ℤ) (U : Finset (Site (k + 1))) : Cell k → Col :=
  Columns.columns (spins (ground g) U)

/-- The standard walls. -/
noncomputable def walls (g : Cell k → ℤ) (U : Finset (Site (k + 1))) : Finset (Cell k → Col) :=
  Walls.family (cols g U)

/-- The base: the columns without the standard walls. -/
noncomputable def baseWall (g : Cell k → ℤ) (U : Finset (Site (k + 1))) : Cell k → Col :=
  Walls.rest (cols g U)

open scoped Classical in
/-- The finite set of sites with the columns `a`; the value `∅` if there is none. -/
noncomputable def sitesOf (g : Cell k → ℤ) (a : Cell k → Col) : Finset (Site (k + 1)) :=
  if h : ∃ W : Finset (Site (k + 1)), cols g W = a then h.choose else ∅

/-- The interface without the standard walls in `A`. -/
noncomputable def removeW (g : Cell k → ℤ) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) : Finset (Site (k + 1)) :=
  sitesOf g (compose (baseWall g U) (walls g U \ A))

open scoped Classical in
/-- The interfaces in `Λ`: the configurations without bubbles. -/
noncomputable def stepInterfaces (g : Cell k → ℤ) (Λ : Finset (Site (k + 1))) :
    Finset (Finset (Site (k + 1))) :=
  Λ.powerset.filter fun U ↦ NoBubble (bd (spins (ground g) U))

open scoped Classical in
theorem mem_stepInterfaces (hk : 2 ≤ k) {Λ : Finset (Site (k + 1))} :
    U ∈ stepInterfaces g Λ ↔ U ⊆ Λ ∧ IsInterface (cols g U) := by
  unfold stepInterfaces cols
  rw [Finset.mem_filter, Finset.mem_powerset, Columns.isInterface_columns_iff hk]

theorem isConfig_cols (g : Cell k → ℤ) (U : Finset (Site (k + 1))) : IsConfig g (cols g U) :=
  Columns.isConfig_columns g U

theorem spinsOf_cols (g : Cell k → ℤ) (U : Finset (Site (k + 1))) :
    Columns.spinsOf (cols g U) = spins (ground g) U :=
  Columns.spinsOf_columns _

theorem isFamily_walls (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    IsFamily g (baseWall g U) (walls g U) :=
  (family_of_config (facts_of_two_le hk) hg (isConfig_cols g U)).1

theorem cols_eq_compose (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    compose (baseWall g U) (walls g U) = cols g U :=
  (family_of_config (facts_of_two_le hk) hg (isConfig_cols g U)).2

/-- The standard walls are standard, with disjoint sets of vertices. -/
theorem separate_walls (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    Groups.Separate (walls g U) :=
  ⟨(isFamily_walls hk hg U).standard, (isFamily_walls hk hg U).apart⟩

theorem cols_sitesOf {a : Cell k → Col} (ha : IsConfig g a) : cols g (sitesOf g a) = a := by
  have h : ∃ W : Finset (Site (k + 1)), cols g W = a := (Columns.existsUnique_sites ha).exists
  unfold sitesOf
  rw [dite_eq_left h]
  exact h.choose_spec

/-! ## Removal of walls -/

theorem isFamily_sdiff (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) : IsFamily g (baseWall g U) (walls g U \ A) :=
  isFamily_subset (isFamily_walls hk hg U) Finset.sdiff_subset

theorem cols_remove (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) :
    cols g (removeW g U A) = compose (baseWall g U) (walls g U \ A) :=
  cols_sitesOf (isConfig_compose (facts_of_two_le hk) (isFamily_sdiff hk hg U A))

theorem walls_remove (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) : walls g (removeW g U A) = walls g U \ A := by
  unfold walls
  rw [cols_remove hk hg]
  exact family_compose (facts_of_two_le hk) (isFamily_sdiff hk hg U A)

theorem base_remove (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) : baseWall g (removeW g U A) = baseWall g U := by
  unfold baseWall
  rw [cols_remove hk hg]
  exact rest_compose (facts_of_two_le hk) (isFamily_sdiff hk hg U A)

theorem isInterface_remove (hk : 2 ≤ k) (hg : Tame g) (hU : IsInterface (cols g U))
    (A : Finset (Cell k → Col)) : IsInterface (cols g (removeW g U A)) := by
  have P := facts_of_two_le hk
  have hV := isConfig_cols g (removeW g U A)
  refine (isInterface_iff hk P hV (hg _ hV)).2 ?_
  have h := (isInterface_iff hk P (isConfig_cols g U) (hg _ (isConfig_cols g U))).1 hU
  change IsInterface (baseWall g (removeW g U A)) ∧
    ∀ b ∈ walls g (removeW g U A), IsInterface b
  rw [base_remove hk hg, walls_remove hk hg]
  exact ⟨h.1, fun b hb ↦ h.2 b (Finset.mem_sdiff.1 hb).1⟩

/-! ## Outside the base of the box -/

section Outside

variable {Q : Finset (Site k)} {p q : ℕ}

/-- Outside the base of the box the columns are those of the ground state. -/
theorem cols_outside (hU : U ⊆ cylinder Q p q) {x : Cell k} (hx : x ∉ Q) :
    cols g U x = flat (g x) := by
  funext z
  refine Columns.columns_spins_iff.2 fun h ↦ hx ?_
  have h' := (mem_cylinder.1 (hU h)).2
  have e : (Fin.tail (Columns.site x z) : Cell k) = x := Fin.tail_cons (α := fun _ ↦ ℤ) z x
  rwa [e] at h'

/-- **The standard walls are flat outside the base**, if from each cell outside a line leads to
infinity outside, along which the ground state does not change. -/
theorem flat_outside (hk : 2 ≤ k) (hg : Tame g) (h01 : ∀ x, g x = 0 ∨ g x = 1)
    (hout : Escapes (fun x ↦ (g x : ZMod 2)) Q) (hU : U ⊆ cylinder Q p q)
    {b : Cell k → Col} (hb : b ∈ walls g U) {x : Cell k} (hx : x ∉ Q) : b x = flat 0 := by
  have P := facts_of_two_le hk
  have hF := isFamily_walls hk hg U
  have hbc := (hF.standard b hb).config
  have hinj : ∀ y z : Cell k, ((g y : ℤ) : ZMod 2) = (g z : ZMod 2) → g y = g z := by
    intro y z h
    rcases h01 y with h₁ | h₁ <;> rcases h01 z with h₂ | h₂ <;>
      simp only [h₁, h₂, Int.cast_zero, Int.cast_one] at h ⊢ <;>
      first | exact absurd h (by decide) | rfl
  -- a face between two cells outside with the same ground state is not bad for `b`
  have hface : ∀ (y : Cell k) (i : Fin k), y ∉ Q → y + dir i ∉ Q → g y = g (y + dir i) →
      b y = b (y + dir i) := by
    intro y i hy hy' e
    refine eq_of_notMem fun h ↦ ?_
    have h' := bad_subset_compose P hF (Finset.mem_insert_of_mem hb) h
    rw [cols_eq_compose hk hg] at h'
    refine h' ?_
    rw [cols_outside hU hy, cols_outside hU hy', e]
  obtain ⟨R, hR⟩ : ∃ R : ℤ, ∀ y, b y ≠ flat 0 → ∀ j, |y j| ≤ R := by
    obtain ⟨R, hR⟩ := (hbc.finite.image fun y ↦ ∑ j, |y j|).bddAbove
    refine ⟨R, fun y hy j ↦ le_trans ?_ (hR ⟨y, hy, rfl⟩)⟩
    exact Finset.single_le_sum (f := fun j ↦ |y j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  -- along a line outside on which `b` does not change from one cell to the next
  have hend : ∀ (i : Fin k) (s : ℤ), (s = 1 ∨ s = -1) →
      (∀ n : ℕ, b (x + Pi.single i (s * n)) = b (x + Pi.single i (s * (n + 1 : ℕ)))) →
      b x = flat 0 := by
    intro i s hs hstep
    have hall : ∀ n : ℕ, b x = b (x + Pi.single i (s * n)) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, mul_zero, Pi.single_zero, add_zero]
      | succ n ih => exact ih.trans (hstep n)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, R + |x i| < n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R + |x i|)
      exact ⟨n, hn⟩
    rw [hall n]
    by_contra hne
    have h := hR _ hne i
    rw [Pi.add_apply, Pi.single_eq_same] at h
    have h₁ := abs_le.1 h
    have h₂ := le_abs_self (x i)
    have h₃ := neg_abs_le (x i)
    rcases hs with rfl | rfl <;> omega
  obtain ⟨i, h | h⟩ := hout x hx
  · refine hend i 1 (Or.inl rfl) fun n ↦ ?_
    have e : x + Pi.single i (1 * ((n + 1 : ℕ) : ℤ)) =
        x + Pi.single i (1 * (n : ℤ)) + dir i := by
      rw [add_assoc, dir, ← Pi.single_add, Nat.cast_add, Nat.cast_one, one_mul, one_mul]
    rw [e, one_mul]
    have e' : x + Pi.single i (n : ℤ) + dir i = x + Pi.single i ((n + 1 : ℕ) : ℤ) := by
      rw [add_assoc, dir, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
    refine hface _ i (h n).1 (e' ▸ (h (n + 1)).1) (hinj _ _ ?_)
    rw [e']
    exact (h n).2.trans (h (n + 1)).2.symm
  · refine hend i (-1) (Or.inr rfl) fun n ↦ ?_
    have e₁ : (-1) * (n : ℤ) = -(n : ℤ) := neg_one_mul _
    have e₂ : (-1) * ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := neg_one_mul _
    rw [e₁, e₂]
    have e' : x + Pi.single i (-((n + 1 : ℕ) : ℤ)) + dir i = x + Pi.single i (-(n : ℤ)) := by
      rw [add_assoc, dir, ← Pi.single_add]
      have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [e]
    have h' := hface _ i (h (n + 1)).1 (by rw [e']; exact (h n).1) (hinj _ _ (by
      rw [e']
      exact (h (n + 1)).2.trans (h n).2.symm))
    rw [e'] at h'
    exact h'.symm

/-- Outside the base of the box the base of the configuration is the ground state. -/
theorem base_outside (hk : 2 ≤ k) (hg : Tame g) (h01 : ∀ x, g x = 0 ∨ g x = 1)
    (hout : Escapes (fun x ↦ (g x : ZMod 2)) Q) (hU : U ⊆ cylinder Q p q)
    {x : Cell k} (hx : x ∉ Q) : baseWall g U x = flat (g x) := by
  have P := facts_of_two_le hk
  have hF := isFamily_walls hk hg U
  have h0 : ∀ b ∈ walls g U, b x = flat 0 := fun b hb ↦ flat_outside hk hg h01 hout hU hb hx
  have h := compose_of_mem P (Finset.mem_insert_self (baseWall g U) (walls g U)) (x := x)
    fun b' hb' hne ↦ by
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact absurd e hne
      · exact ⟨0, h0 b' hb'⟩
  have hsum : ∑ b ∈ (insert (baseWall g U) (walls g U)).erase (baseWall g U), height (b x) = 0 := by
    rw [Finset.erase_insert (notMem_base P hF)]
    exact Finset.sum_eq_zero fun b hb ↦ by rw [h0 b hb, height_flat]
  rw [hsum, shift_zero, cols_eq_compose hk hg, cols_outside hU hx] at h
  exact h.symm

/-- **Removing walls keeps the interface in the long cylinder**, if it stays away from the ends. -/
theorem remove_mem (hk : 2 ≤ k) (hg : Tame g) (h01 : ∀ x, g x = 0 ∨ g x = 1)
    (hout : Escapes (fun x ↦ (g x : ZMod 2)) Q) {H : ℕ}
    (hU : U ∈ stepInterfaces g (cylinder Q H H)) (A : Finset (Cell k → Col)) {r : ℝ}
    (hr : r ≤ H) (hs : InSlab r (removeW g U A)) :
    removeW g U A ∈ stepInterfaces g (cylinder Q H H) := by
  have P := facts_of_two_le hk
  obtain ⟨hsub, hi⟩ := (mem_stepInterfaces hk).1 hU
  refine (mem_stepInterfaces hk).2 ⟨fun y hy ↦ ?_, isInterface_remove hk hg hi A⟩
  obtain ⟨h₁, h₂⟩ := hs y hy
  have h₃ : -(H : ℝ) ≤ ((y 0 : ℤ) : ℝ) := by linarith
  have h₄ : ((y 0 : ℤ) : ℝ) + 1 ≤ (H : ℝ) := by linarith
  have h₅ : -(H : ℤ) ≤ y 0 := by exact_mod_cast h₃
  have h₆ : y 0 + 1 ≤ (H : ℤ) := by exact_mod_cast h₄
  refine mem_cylinder.2 ⟨⟨h₅, by omega⟩, ?_⟩
  by_contra hcon
  have hall : ∀ b ∈ insert (baseWall g U) (walls g U \ A), Regular (b (Fin.tail y)) := by
    intro b hb
    rcases Finset.mem_insert.1 hb with e | hb
    · rw [e, base_outside hk hg h01 hout hsub hcon]
      exact ⟨_, rfl⟩
    · exact ⟨0, flat_outside hk hg h01 hout hsub (Finset.mem_sdiff.1 hb).1 hcon⟩
  have hc : cols g (removeW g U A) (Fin.tail y) = flat (g (Fin.tail y)) := by
    rw [cols_remove hk hg]
    refine compose_eq_ground P (isFamily_sdiff hk hg U A)
      (base_outside hk hg h01 hout hsub hcon) fun b hb ↦ ?_
    exact flat_outside hk hg h01 hout hsub (Finset.mem_sdiff.1 hb).1 hcon
  have h := Columns.columns_spins_iff.1 (congrFun hc (y 0))
  have e : Columns.site (Fin.tail y) (y 0) = y := Fin.cons_self_tail y
  exact h (e.symm ▸ hy)

end Outside

/-! ## The energy -/

section Energy

/-- The plaquettes of the columns of `U` are the pairs of neighbours with unequal spins. -/
theorem plaq_mem_iff (g : Cell k → ℤ) (U : Finset (Site (k + 1))) (b : Bond (k + 1)) :
    Columns.plaq b ∈ Walls.surface (cols g U) ↔ bd (spins (ground g) U) b ≠ 0 := by
  have h := Columns.mem_surface_iff (a := cols g U) (Columns.columns_zero_or_one _) b
  rw [spinsOf_cols] at h
  exact h

/-- Pairs of neighbours outside `Λ` do not notice a change inside `Λ`. -/
theorem bd_outside (g : Cell k → ℤ) {Λ U : Finset (Site (k + 1))} (hU : U ⊆ Λ) {b : Bond (k + 1)}
    (hb : b ∉ touching Λ) : bd (spins (ground g) U) b = bd (ground g) b := by
  have h : ∀ x, x ∉ Λ → spins (ground g) U x = ground g x := fun x hx ↦ by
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
    {q ∈ Walls.surface (cols g U) | q.under ∈ T}.ncard = cost (ground g) Λ U +
      {q : Walls.Plaq k | q.under ∈ T ∧ Columns.bond q ∉ touching Λ ∧
        bd (ground g) (Columns.bond q) ≠ 0}.ncard := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Bond (k + 1)),
      A = (touching Λ).filter fun b ↦ bd (spins (ground g) U) b ≠ 0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Set (Walls.Plaq k), R = {q | q.under ∈ T ∧
      Columns.bond q ∉ touching Λ ∧ bd (ground g) (Columns.bond q) ≠ 0} := ⟨_, rfl⟩
  have hmA : ∀ b, b ∈ A ↔ b ∈ touching Λ ∧ bd (spins (ground g) U) b ≠ 0 := fun b ↦ by
    rw [hA]
    exact Finset.mem_filter
  have hmR : ∀ q, q ∈ R ↔ q.under ∈ T ∧ Columns.bond q ∉ touching Λ ∧
      bd (ground g) (Columns.bond q) ≠ 0 := fun q ↦ by
    rw [hR]
    exact Iff.rfl
  have hinj : Function.Injective (Columns.plaq : Bond (k + 1) → Walls.Plaq k) := fun b b' h ↦ by
    rw [← Columns.bond_plaq b, h, Columns.bond_plaq]
  have hsplit : {q ∈ Walls.surface (cols g U) | q.under ∈ T} =
      Columns.plaq '' (A : Set (Bond (k + 1))) ∪ R := by
    ext q
    have hq : q ∈ Walls.surface (cols g U) ↔ bd (spins (ground g) U) (Columns.bond q) ≠ 0 := by
      have h := plaq_mem_iff g U (Columns.bond q)
      rw [Columns.plaq_bond] at h
      exact h
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases ht : Columns.bond q ∈ touching Λ
      · exact Or.inl ⟨Columns.bond q, Finset.mem_coe.2 ((hmA _).2 ⟨ht, hq.1 h₁⟩),
          Columns.plaq_bond q⟩
      · have h₃ := hq.1 h₁
        rw [bd_outside g hU ht] at h₃
        exact Or.inr ((hmR q).2 ⟨h₂, ht, h₃⟩)
    · rintro (⟨b, hb, e⟩ | h)
      · have hb' := (hmA b).1 (Finset.mem_coe.1 hb)
        rw [← e]
        exact ⟨(plaq_mem_iff g U b).2 hb'.2, hT b hb'.1⟩
      · obtain ⟨h₁, h₂, h₃⟩ := (hmR q).1 h
        refine ⟨hq.2 ?_, h₁⟩
        rw [bd_outside g hU h₂]
        exact h₃
  have hdis : Disjoint (Columns.plaq '' (A : Set (Bond (k + 1)))) R := by
    rw [Set.disjoint_left]
    rintro q ⟨b, hb, e⟩ h
    have h₁ := ((hmR q).1 h).2.1
    rw [← e, Columns.bond_plaq] at h₁
    exact h₁ ((hmA b).1 (Finset.mem_coe.1 hb)).1
  have hfin : {q ∈ Walls.surface (cols g U) | q.under ∈ T}.Finite := by
    refine (T.finite_toSet.biUnion fun p _ ↦
      Walls.Compose.finite_fiber (isConfig_cols g U).column p).subset fun q hq ↦ ?_
    exact Set.mem_iUnion₂.2 ⟨q.under, Finset.mem_coe.2 hq.2, hq.1, rfl⟩
  have hRfin : R.Finite := hfin.subset fun q hq ↦ by
    rw [hsplit]
    exact Or.inr hq
  have e : cost (ground g) Λ U = A.card := (congrArg Finset.card hA).symm
  rw [hsplit, Set.ncard_union_eq hdis (A.finite_toSet.image _) hRfin,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, e, ← hR]

/-- **Removing standard walls lowers the number of plaquettes by their excess.** -/
theorem cost_remove (hk : 2 ≤ k) (hg : Tame g) {Λ : Finset (Site (k + 1))} (hU : U ⊆ Λ)
    (hA : A ⊆ walls g U) (hV : removeW g U A ⊆ Λ) :
    (cost (ground g) Λ U : ℤ) =
      cost (ground g) Λ (removeW g U A) + ∑ b ∈ A, excess b := by
  have P := facts_of_two_le hk
  have hF := isFamily_walls hk hg U
  obtain ⟨T, hT₁, hT₂⟩ : ∃ T : Finset (Walls.Piece k),
      (∀ b ∈ touching Λ, (Columns.plaq b).under ∈ T) ∧
        ∀ b ∈ walls g U, Walls.bad b ⊆ (T : Set (Walls.Piece k)) := by
    have hfin : ((⋃ b ∈ (walls g U : Set (Walls.Cell k → Walls.Col)), Walls.bad b) ∪
        (fun b : Bond (k + 1) ↦ (Columns.plaq b).under) ''
          (touching Λ : Set (Bond (k + 1)))).Finite :=
      ((walls g U).finite_toSet.biUnion fun b hb ↦
        Walls.Compose.finite_bad (hF.standard b (Finset.mem_coe.1 hb)).config).union
          ((touching Λ).finite_toSet.image _)
    refine ⟨hfin.toFinset, fun b hb ↦ ?_, fun b hb p hp ↦ ?_⟩
    · exact hfin.mem_toFinset.2 (Or.inr ⟨b, Finset.mem_coe.2 hb, rfl⟩)
    · exact Finset.mem_coe.2 (hfin.mem_toFinset.2
        (Or.inl (Set.mem_iUnion₂.2 ⟨b, Finset.mem_coe.2 hb, hp⟩)))
  have h₁ := Walls.Compose.ncard_compose P hF hT₂
  have h₂ := Walls.Compose.ncard_compose P (isFamily_sdiff hk hg U A) (Q := T)
    fun b hb ↦ hT₂ b (Finset.mem_sdiff.1 hb).1
  rw [cols_eq_compose hk hg, ncard_eq_cost hU hT₁] at h₁
  rw [← cols_remove hk hg, ncard_eq_cost hV hT₁] at h₂
  have h₃ := Finset.sum_sdiff (f := excess) hA
  push_cast at h₁ h₂
  linarith

end Energy

end ColdIsing.Stepped
