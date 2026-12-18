/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Bubbles
public import ColdIsingPlusStart.Ising.Columns
public import ColdIsingPlusStart.Ising.Walls.Energy

/-!
# Making the columns over a group of walls regular

Let `b` be a configuration with the flat ground state, for example some standard walls put
together, and let `a` be a configuration that is equal to `b`, shifted by `T`, near the bad pieces
of `b`.  Over each irregular cell of `b` the column of `a` is replaced by the regular column of the
same height.  The result is `straighten b a`.

The *height* of a column is the sum of its differences from `flat 0`.  So two columns that differ at
`n` places have heights that differ by at most `n` (`abs_height_sub_le`), and two regular columns
differ at exactly as many places as their heights say.  Hence over no piece of the base does the
number of plaquettes grow (`over_leveled_le`).  Everything else follows from this.

* `changed T b`: the finite set of the sites that change.  It depends on `b` and `T` only.
* `spins_changed`: changing the spins there leads from `a` to `straighten b a`.
* `card_bdry_changed_le`: **the boundary of this set has at most `2 * size b` plaquettes**, so at
  most three times the excess of `b` (`card_bdry_changed_le_excess`).
* `cost_changed_le`: **the number of plaquettes of the configuration does not grow.**
* `beginning V s`: the first `s` sites of a finite set `V`, in an order that depends on `V` only and
  in which the boundary of each beginning is at most twice as large as the boundary of `V`.
* `cost_beginning_le`: so, if the sites of `changed T b` are changed one after the other, there are
  at most `4 * size b` additional plaquettes at any time.
* `card_changed_le`: there are at most `(2 * size b) ^ 2` such steps.
* `straighten_eq_shift`: if `a` comes from a configuration `a'` by adding the walls of `b`, then
  `straighten b a` is `a'`, shifted in each column by the height of `b`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Rearrange

open ColdIsing.Walls ColdIsing.Walls.Compose
open ColdIsing.Columns (site exists_site spinsOf spinsOf_site plaq bond plaq_bond bond_plaq
  mem_surface_iff)
open Contours (Site Bond bd bdry ind spins cost touching)

variable {k : ℕ}

/-! ## 1. Heights -/

section Heights

/-- **Two columns that differ at `n` places have heights that differ by at most `n`.** -/
theorem abs_height_sub_le {s s' : Col} (hs : IsColumn s) (hs' : IsColumn s') :
    |height s - height s'| ≤ ({z | s z ≠ s' z}.ncard : ℤ) := by
  have hf := (finite_support hs).union (finite_support hs')
  have h₁ : height s = ∑ z ∈ hf.toFinset, (s z - flat 0 z) := by
    have e : height s = ∑ᶠ z, (s z - flat 0 z) := rfl
    rw [e]
    exact finsum_eq_sum_of_support_subset _ fun z hz ↦
      Finset.mem_coe.2 (hf.mem_toFinset.2 (Or.inl hz))
  have h₂ : height s' = ∑ z ∈ hf.toFinset, (s' z - flat 0 z) := by
    have e : height s' = ∑ᶠ z, (s' z - flat 0 z) := rfl
    rw [e]
    exact finsum_eq_sum_of_support_subset _ fun z hz ↦
      Finset.mem_coe.2 (hf.mem_toFinset.2 (Or.inr hz))
  have h₃ : ∀ z, |s z - flat 0 z - (s' z - flat 0 z)| ≤ if s z ≠ s' z then (1 : ℤ) else 0 := by
    intro z
    have e : s z - flat 0 z - (s' z - flat 0 z) = s z - s' z := by ring
    rw [e]
    by_cases h : s z = s' z
    · rw [ite_eq_right (not_not.2 h), h, sub_self, abs_zero]
    · rw [ite_eq_left h, abs_le]
      have h₄ := hs.zero_or_one z
      have h₅ := hs'.zero_or_one z
      omega
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ ↦ h₃ z).trans ?_)
  rw [Finset.sum_boole, Nat.cast_le, Set.ncard_eq_toFinset_card _ (finite_gaps hs hs')]
  exact Finset.card_le_card fun z hz ↦
    (finite_gaps hs hs').mem_toFinset.2 (Finset.mem_filter.1 hz).2

/-- Two regular columns differ only between their heights. -/
theorem ncard_flat_ne_le (h h' : ℤ) : {z | flat h z ≠ flat h' z}.ncard ≤ (h - h').natAbs := by
  have hsub : {z | flat h z ≠ flat h' z} ⊆ (↑(Finset.Ico (min h h') (max h h')) : Set ℤ) := by
    intro z hz
    have h₁ : ¬ (z < h ↔ z < h') := fun e ↦ hz (show flat h z = flat h' z from if_congr e rfl rfl)
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 (by omega))
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Int.card_Ico]
  omega

end Heights

/-! ## 2. Regular columns of the same heights -/

section Leveled

/-- Each column is replaced by the regular column of the same height. -/
noncomputable def leveled (c : Cell k → Col) : Cell k → Col := fun x ↦ flat (height (c x))

theorem isColumn_leveled (c : Cell k → Col) (x : Cell k) : IsColumn (leveled c x) :=
  isColumn_flat _

theorem leveled_of_regular {c : Cell k → Col} {x : Cell k} (h : Regular (c x)) :
    leveled c x = c x := by
  obtain ⟨m, hm⟩ := h
  change flat (height (c x)) = c x
  rw [hm, height_flat]

/-- **Over no piece of the base does the number of plaquettes grow.** -/
theorem over_leveled_le {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (p : Piece k) :
    platesOver (leveled c) p ≤ platesOver c p := by
  cases p with
  | cell x =>
    have e : platesOver (leveled c) (Piece.cell x) = 1 := by
      rw [over_cell]
      change (jumps (flat (height (c x)))).ncard = 1
      rw [jumps_flat, Set.ncard_singleton]
    rw [e, over_cell]
    by_cases hr : Regular (c x)
    · obtain ⟨m, hm⟩ := hr
      exact (show (jumps (c x)).ncard = 1 by rw [hm, jumps_flat, Set.ncard_singleton]).ge
    · exact le_trans (by norm_num) (three_le_jumps (hc x) hr)
  | face x i =>
    rw [over_face, over_face]
    refine (ncard_flat_ne_le (height (c x)) (height (c (x + dir i)))).trans (Int.ofNat_le.1 ?_)
    rw [Int.natCast_natAbs]
    exact abs_height_sub_le (hc x) (hc (x + dir i))

/-- All columns are shifted by `T`. -/
def raised (T : ℤ) (b : Cell k → Col) : Cell k → Col := fun x ↦ shift T (b x)

theorem isColumn_raised {b : Cell k → Col} (hb : ∀ x, IsColumn (b x)) (T : ℤ) (x : Cell k) :
    IsColumn (raised T b x) :=
  isColumn_shift (hb x) T

theorem regular_raised {T : ℤ} {b : Cell k → Col} {x : Cell k} (h : Regular (b x)) :
    Regular (raised T b x) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + T, funext fun z ↦ ?_⟩
  change b x (z - T) = flat (m + T) z
  have e : z - T - m = z - (m + T) := by ring
  rw [hm, ← flat_sub m, ← flat_sub (m + T), e]

theorem finite_over {c : Cell k → Col} (hc : ∀ x, IsColumn (c x)) (Q : Finset (Piece k)) :
    {q ∈ surface c | q.under ∈ Q}.Finite := by
  refine (Q.finite_toSet.biUnion fun p _ ↦ finite_fiber hc p).subset fun q hq ↦ ?_
  exact Set.mem_iUnion₂.2 ⟨q.under, Finset.mem_coe.2 hq.2, hq.1, rfl⟩

end Leveled

/-! ## 3. Changing the spins where two families of columns differ -/

section Change

theorem plaq_injective : Function.Injective (plaq : Bond (k + 1) → Plaq k) :=
  Function.LeftInverse.injective (g := bond) bond_plaq

variable {a c : Cell k → Col} {V : Finset (Site (k + 1))}

/-- If `V` is the set of the sites at which `a` and `c` differ, then changing the spins in `V` leads
from `a` to `c`. -/
theorem spins_eq (ha : ∀ x z, a x z = 0 ∨ a x z = 1) (hc : ∀ x z, c x z = 0 ∨ c x z = 1)
    (hV : ∀ x z, site x z ∈ V ↔ a x z ≠ c x z) : spins (spinsOf a) V = spinsOf c := by
  have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
  funext y
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e]
  change spinsOf a (site x z) + ind V (site x z) = spinsOf c (site x z)
  rw [spinsOf_site, spinsOf_site]
  by_cases h : a x z = c x z
  · rw [Contours.ind_of_notMem fun h' ↦ (hV x z).1 h' h, add_zero, h]
  · rw [Contours.ind_of_mem ((hV x z).2 h)]
    rcases ha x z with h₃ | h₃ <;> rcases hc x z with h₄ | h₄
    · exact absurd (h₃.trans h₄.symm) h
    · rw [h₃, h₄, Int.cast_zero, Int.cast_one, zero_add]
    · rw [h₃, h₄, Int.cast_zero, Int.cast_one, h₂]
    · exact absurd (h₃.trans h₄.symm) h

/-- The boundary of `V` consists of the plaquettes that belong to exactly one of `a` and `c`. -/
theorem mem_bdry_iff (ha : ∀ x z, a x z = 0 ∨ a x z = 1) (hc : ∀ x z, c x z = 0 ∨ c x z = 1)
    (hV : ∀ x z, site x z ∈ V ↔ a x z ≠ c x z) (β : Bond (k + 1)) :
    β ∈ bdry V ↔ ¬ (plaq β ∈ surface a ↔ plaq β ∈ surface c) := by
  have h₁ : ∀ s : ZMod 2, ¬ (s ≠ 0 ↔ s + 1 ≠ 0) := by decide
  rw [mem_surface_iff ha, mem_surface_iff hc, ← spins_eq ha hc hV, Contours.bd_spins]
  by_cases h : β ∈ bdry V
  · rw [Contours.ind_of_mem h]
    exact iff_of_true h (h₁ _)
  · rw [Contours.ind_of_notMem h, add_zero]
    exact iff_of_false h (not_not.2 Iff.rfl)

end Change

/-! ## 4. The sites that change, and their boundary -/

section Changed

variable {T : ℤ} {b : Cell k → Col}

/-- The sites at which a family of columns differs from the regular columns of the same heights. -/
def differs (c : Cell k → Col) : Set (Site (k + 1)) :=
  {y | c (Fin.tail y) (y 0) ≠ leveled c (Fin.tail y) (y 0)}

theorem finite_differs (hb : IsConfig 0 b) (T : ℤ) : (differs (raised T b)).Finite := by
  refine (hb.finite.biUnion
    (t := fun x ↦ site x '' {z | raised T b x z ≠ leveled (raised T b) x z}) fun x _ ↦
      (finite_gaps (isColumn_raised hb.column T x) (isColumn_leveled _ x)).image _).subset
    fun y hy ↦ ?_
  obtain ⟨x, z, e⟩ := exists_site y
  rw [e] at hy ⊢
  have hy' : raised T b x z ≠ leveled (raised T b) x z := hy
  have hx : b x ≠ flat ((0 : Cell k → ℤ) x) := by
    intro h
    have h₁ : leveled (raised T b) x = raised T b x := leveled_of_regular (regular_raised ⟨_, h⟩)
    exact hy' (congrFun h₁.symm z)
  exact Set.mem_biUnion (x := x) hx ⟨z, hy', rfl⟩

open scoped Classical in
/-- **The sites that change** if the columns of `b`, shifted by `T`, are replaced by the regular
columns of the same heights. -/
noncomputable def changed (T : ℤ) (b : Cell k → Col) : Finset (Site (k + 1)) :=
  if h : (differs (raised T b)).Finite then h.toFinset else ∅

theorem mem_changed (hb : IsConfig 0 b) {x : Cell k} {z : ℤ} :
    site x z ∈ changed T b ↔ raised T b x z ≠ leveled (raised T b) x z := by
  have h := finite_differs hb T
  have e : changed T b = h.toFinset := dite_eq_left h
  have h₁ : site x z ∈ changed T b ↔ site x z ∈ h.toFinset := by rw [e]
  exact h₁.trans h.mem_toFinset

/-- Only sites over irregular cells change. -/
theorem irregular_of_mem_changed (hb : IsConfig 0 b) {x : Cell k} {z : ℤ}
    (h : site x z ∈ changed T b) : ¬ Regular (b x) := by
  intro hr
  have h₁ : leveled (raised T b) x = raised T b x := leveled_of_regular (regular_raised hr)
  exact (mem_changed hb).1 h (congrFun h₁.symm z)

theorem mem_bdry_changed (hb : IsConfig 0 b) {β : Bond (k + 1)} : β ∈ bdry (changed T b) ↔
    ¬ (plaq β ∈ surface (raised T b) ↔ plaq β ∈ surface (leveled (raised T b))) :=
  mem_bdry_iff (fun x ↦ (isColumn_raised hb.column T x).zero_or_one)
    (fun x ↦ (isColumn_leveled (raised T b) x).zero_or_one)
    (fun _ _ ↦ mem_changed (T := T) hb) β

/-- The boundary of the set of these sites lies over the bad pieces of `b`. -/
theorem under_mem_bad (hb : IsConfig 0 b) {β : Bond (k + 1)} (hβ : β ∈ bdry (changed T b)) :
    (plaq β).under ∈ bad b := by
  by_contra hcon
  refine (mem_bdry_changed hb).1 hβ ?_
  cases hq : plaq β with
  | hor x z =>
    rw [hq] at hcon
    have h : Regular (b x) := not_not.1 hcon
    have e : leveled (raised T b) x = raised T b x := leveled_of_regular (regular_raised h)
    change raised T b x (z - 1) ≠ raised T b x z ↔
      leveled (raised T b) x (z - 1) ≠ leveled (raised T b) x z
    rw [e]
  | ver x i z =>
    rw [hq] at hcon
    have e : b x = b (x + dir i) := not_not.1 hcon
    have e₁ : raised T b x = raised T b (x + dir i) := congrArg (shift T) e
    have e₂ : leveled (raised T b) x = leveled (raised T b) (x + dir i) :=
      congrArg (fun s ↦ flat (height s)) e₁
    change raised T b x z ≠ raised T b (x + dir i) z ↔
      leveled (raised T b) x z ≠ leveled (raised T b) (x + dir i) z
    exact iff_of_false (fun h ↦ h (congrFun e₁ z)) fun h ↦ h (congrFun e₂ z)

/-- **The boundary of the set of the sites that change has at most `2 * size b` plaquettes.**  Each
of them is a plaquette of the old or of the new columns, over a bad piece of `b`. -/
theorem card_bdry_changed_le (P : Facts k) (hb : IsConfig 0 b) (T : ℤ) :
    (bdry (changed T b)).card ≤ 2 * size b := by
  have hu : ∀ x, IsColumn (raised T b x) := isColumn_raised hb.column T
  have hr : ∀ x, IsColumn (leveled (raised T b) x) := isColumn_leveled _
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Piece k), ∀ p, p ∈ Q ↔ p ∈ bad b :=
    ⟨(finite_bad hb).toFinset, fun p ↦ (finite_bad hb).mem_toFinset⟩
  have hsub : plaq '' (↑(bdry (changed T b)) : Set (Bond (k + 1))) ⊆
      {q ∈ surface (raised T b) | q.under ∈ Q} ∪
        {q ∈ surface (leveled (raised T b)) | q.under ∈ Q} := by
    rintro _ ⟨β, hβ, rfl⟩
    have hβ' : β ∈ bdry (changed T b) := Finset.mem_coe.1 hβ
    have h₁ : (plaq β).under ∈ Q := (hQ _).2 (under_mem_bad hb hβ')
    by_cases h₂ : plaq β ∈ surface (raised T b)
    · exact Or.inl ⟨h₂, h₁⟩
    · refine Or.inr ⟨?_, h₁⟩
      by_contra h₃
      exact (mem_bdry_changed hb).1 hβ' (iff_of_false h₂ h₃)
  have h₁ : ∑ p ∈ Q, platesOver (raised T b) p = size b := by
    rw [size_eq hb hQ]
    exact Finset.sum_congr rfl fun p hp ↦
      over_eq_of_shift P ((hQ p).1 hp) (t := T) fun x _ ↦ rfl
  have h₂ : ∑ p ∈ Q, platesOver (leveled (raised T b)) p ≤ ∑ p ∈ Q, platesOver (raised T b) p :=
    Finset.sum_le_sum fun p _ ↦ over_leveled_le hu p
  have h₃ : (plaq '' (↑(bdry (changed T b)) : Set (Bond (k + 1)))).ncard =
      (bdry (changed T b)).card := by
    rw [Set.ncard_image_of_injective _ plaq_injective, Set.ncard_coe_finset]
  have h₄ := (Set.ncard_le_ncard hsub ((finite_over hu Q).union (finite_over hr Q))).trans
    (Set.ncard_union_le _ _)
  rw [h₃, ncard_eq_sum_over hu Q, ncard_eq_sum_over hr Q] at h₄
  omega

/-- The same in terms of the excess. -/
theorem card_bdry_changed_le_excess (P : Facts k) (hb : IsConfig 0 b) (T : ℤ) :
    ((bdry (changed T b)).card : ℤ) ≤ 3 * excess b := by
  have h₁ : ((bdry (changed T b)).card : ℤ) ≤ 2 * (size b : ℤ) := by
    exact_mod_cast card_bdry_changed_le P hb T
  exact h₁.trans (two_mul_size_le hb)

end Changed

/-! ## 5. The configuration -/

section Straighten

variable {T : ℤ} {a b : Cell k → Col}

open scoped Classical in
/-- Over the irregular cells of `b` the columns of `a` are replaced by the regular columns of the
same heights. -/
noncomputable def straighten (b a : Cell k → Col) : Cell k → Col := fun x ↦
  if Regular (b x) then a x else flat (height (a x))

theorem straighten_of_regular {x : Cell k} (h : Regular (b x)) : straighten b a x = a x :=
  ite_eq_left h

theorem straighten_of_irregular {x : Cell k} (h : ¬ Regular (b x)) :
    straighten b a x = flat (height (a x)) :=
  ite_eq_right h

theorem isColumn_straighten (b : Cell k → Col) (ha : ∀ x, IsColumn (a x)) (x : Cell k) :
    IsColumn (straighten b a x) := by
  by_cases h : Regular (b x)
  · rw [straighten_of_regular h]
    exact ha x
  · rw [straighten_of_irregular h]
    exact isColumn_flat _

/-- Near the bad pieces of `b` all columns of the new configuration are the regular ones. -/
theorem straighten_eq (h : ∀ x ∈ near (bad b), a x = shift T (b x)) {x : Cell k}
    (hx : x ∈ near (bad b)) : straighten b a x = leveled a x := by
  by_cases hr : Regular (b x)
  · have h₁ : Regular (a x) := by
      rw [h x hx]
      exact regular_raised (T := T) hr
    rw [straighten_of_regular hr, leveled_of_regular h₁]
  · exact straighten_of_irregular hr

/-- **Over no piece of the base does the number of plaquettes of the configuration grow.** -/
theorem over_straighten_le (P : Facts k) (ha : ∀ x, IsColumn (a x))
    (h : ∀ x ∈ near (bad b), a x = shift T (b x)) (p : Piece k) :
    platesOver (straighten b a) p ≤ platesOver a p := by
  cases p with
  | cell x =>
    by_cases hr : Regular (b x)
    · exact le_of_eq (by rw [over_cell, over_cell, straighten_of_regular hr])
    · have h₁ := over_leveled_le ha (Piece.cell x)
      rw [over_cell, over_cell] at h₁
      rw [over_cell, over_cell, straighten_of_irregular hr]
      exact h₁
  | face x i =>
    by_cases hr : Regular (b x) ∧ Regular (b (x + dir i))
    · exact le_of_eq (by
        rw [over_face, over_face, straighten_of_regular hr.1, straighten_of_regular hr.2])
    · have hx : x ∈ near (bad b) ∧ x + dir i ∈ near (bad b) := by
        by_cases e : b x = b (x + dir i)
        · have h₁ : ¬ Regular (b x) := fun h₁ ↦ hr ⟨h₁, by rw [← e]; exact h₁⟩
          have h₂ : ¬ Regular (b (x + dir i)) := by
            rw [← e]
            exact h₁
          exact ⟨P.near_cell (w := bad b) (x := x) h₁,
            P.near_cell (w := bad b) (x := x + dir i) h₂⟩
        · exact P.near_face (w := bad b) (x := x) (i := i) e
      have h₁ := over_leveled_le ha (Piece.face x i)
      rw [over_face, over_face] at h₁
      rw [over_face, over_face, straighten_eq h hx.1, straighten_eq h hx.2]
      exact h₁

theorem mem_changed_iff (P : Facts k) (hb : IsConfig 0 b)
    (h : ∀ x ∈ near (bad b), a x = shift T (b x)) (x : Cell k) (z : ℤ) :
    site x z ∈ changed T b ↔ a x z ≠ straighten b a x z := by
  refine (mem_changed hb).trans ?_
  by_cases hr : Regular (b x)
  · have e : leveled (raised T b) x = raised T b x := leveled_of_regular (regular_raised hr)
    rw [straighten_of_regular hr, e]
    exact iff_of_false (fun h' ↦ h' rfl) fun h' ↦ h' rfl
  · have e : a x = raised T b x := h x (P.near_cell (w := bad b) (x := x) hr)
    rw [straighten_of_irregular hr, e]
    exact Iff.rfl

/-- **Changing the spins in `changed T b` leads from `a` to `straighten b a`.** -/
theorem spins_changed (P : Facts k) (hb : IsConfig 0 b) (ha : ∀ x, IsColumn (a x))
    (h : ∀ x ∈ near (bad b), a x = shift T (b x)) :
    spins (spinsOf a) (changed T b) = spinsOf (straighten b a) :=
  spins_eq (fun x ↦ (ha x).zero_or_one) (fun x ↦ (isColumn_straighten b ha x).zero_or_one)
    (mem_changed_iff P hb h)

/-- If `a` comes from `a'` by adding the walls of `b` at the height `T`, then `straighten b a` is
`a'`, shifted in each column by the height of `b`. -/
theorem straighten_eq_shift (P : Facts k) (hb : IsConfig 0 b) {a' : Cell k → Col}
    (h : ∀ x ∈ near (bad b), a x = shift T (b x))
    (h₁ : ∀ x, Regular (b x) → a x = shift (height (b x)) (a' x))
    (h₂ : ∀ x, ¬ Regular (b x) → a' x = flat T) :
    straighten b a = fun x ↦ shift (height (b x)) (a' x) := by
  funext x
  by_cases hr : Regular (b x)
  · rw [straighten_of_regular hr]
    exact h₁ x hr
  · rw [straighten_of_irregular hr, h x (P.near_cell (w := bad b) (x := x) hr),
      height_shift (hb.column x), h₂ x hr, P.shift_flat, add_comm]

end Straighten

/-! ## 6. The number of plaquettes -/

section Cost

variable {T : ℤ} {a b : Cell k → Col} {η : Site (k + 1) → ZMod 2} {Λ W : Finset (Site (k + 1))}

/-- Over a finite set `Q` of pieces that contains everything under the plaquettes that touch `Λ`,
the plaquettes of a configuration are those that touch `Λ` and the others. -/
theorem cost_add (ha : ∀ x, IsColumn (a x)) (hW : spins η W = spinsOf a) {Q : Finset (Piece k)}
    (hQ : ∀ β ∈ touching Λ, (plaq β).under ∈ Q) :
    cost η Λ W + {q ∈ surface a | q.under ∈ Q ∧ bond q ∉ touching Λ}.ncard =
      ∑ p ∈ Q, platesOver a p := by
  have h01 : ∀ x z, a x z = 0 ∨ a x z = 1 := fun x ↦ (ha x).zero_or_one
  have h₁ : {q ∈ surface a | q.under ∈ Q} =
      plaq '' (↑((touching Λ).filter fun β ↦ bd (spins η W) β ≠ 0) : Set (Bond (k + 1))) ∪
        {q ∈ surface a | q.under ∈ Q ∧ bond q ∉ touching Λ} := by
    ext q
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h₃ : bond q ∈ touching Λ
      · refine Or.inl ⟨bond q, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h₃, ?_⟩), plaq_bond q⟩
        rw [hW]
        refine (mem_surface_iff h01 (bond q)).1 ?_
        rw [plaq_bond]
        exact h₁
      · exact Or.inr ⟨h₁, h₂, h₃⟩
    · rintro (⟨β, hβ, rfl⟩ | ⟨h₁, h₂, -⟩)
      · have h₁ := Finset.mem_filter.1 (Finset.mem_coe.1 hβ)
        have h₂ : bd (spins η W) β ≠ 0 := h₁.2
        rw [hW] at h₂
        exact ⟨(mem_surface_iff h01 β).2 h₂, hQ β h₁.1⟩
      · exact ⟨h₁, h₂⟩
  have h₂ : Disjoint
      (plaq '' (↑((touching Λ).filter fun β ↦ bd (spins η W) β ≠ 0) : Set (Bond (k + 1))))
      {q ∈ surface a | q.under ∈ Q ∧ bond q ∉ touching Λ} := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨β, hβ, rfl⟩ ⟨-, -, h⟩
    rw [bond_plaq] at h
    exact h (Finset.mem_filter.1 (Finset.mem_coe.1 hβ)).1
  have h₃ : {q ∈ surface a | q.under ∈ Q ∧ bond q ∉ touching Λ}.Finite :=
    (finite_over ha Q).subset fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  rw [← ncard_eq_sum_over ha Q, h₁, Set.ncard_union_eq h₂ ((Finset.finite_toSet _).image _) h₃,
    Set.ncard_image_of_injective _ plaq_injective, Set.ncard_coe_finset]
  rfl

/-- **The number of plaquettes does not grow** if the columns over the irregular cells of `b` are
made regular. -/
theorem cost_changed_le (P : Facts k) (hb : IsConfig 0 b) (ha : ∀ x, IsColumn (a x))
    (h : ∀ x ∈ near (bad b), a x = shift T (b x)) (hW : spins η W = spinsOf a)
    (hV : changed T b ⊆ Λ) : cost η Λ (symmDiff W (changed T b)) ≤ cost η Λ W := by
  have hc := isColumn_straighten b ha
  have hW' : spins η (symmDiff W (changed T b)) = spinsOf (straighten b a) := by
    rw [← Contours.spins_spins, hW, spins_changed P hb ha h]
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Piece k), ∀ β ∈ touching Λ, (plaq β).under ∈ Q := by
    classical
    exact ⟨(touching Λ).image fun β ↦ (plaq β).under, fun β hβ ↦
      Finset.mem_image_of_mem (fun β ↦ (plaq β).under) hβ⟩
  have h₁ := cost_add ha hW hQ
  have h₂ := cost_add hc hW' hQ
  have h₃ : ∑ p ∈ Q, platesOver (straighten b a) p ≤ ∑ p ∈ Q, platesOver a p :=
    Finset.sum_le_sum fun p _ ↦ over_straighten_le P ha h p
  have h₄ : {q ∈ surface (straighten b a) | q.under ∈ Q ∧ bond q ∉ touching Λ} =
      {q ∈ surface a | q.under ∈ Q ∧ bond q ∉ touching Λ} := by
    ext q
    have h₅ : bond q ∉ touching Λ → (q ∈ surface a ↔ q ∈ surface (straighten b a)) := by
      intro h₆
      by_contra h₇
      have h₈ : bond q ∈ bdry (changed T b) := by
        refine (mem_bdry_iff (fun x ↦ (ha x).zero_or_one) (fun x ↦ (hc x).zero_or_one)
          (mem_changed_iff P hb h) (bond q)).2 ?_
        rw [plaq_bond]
        exact h₇
      exact h₆ (Contours.mem_touching.2
        ((Contours.mem_or_mem h₈).imp (fun h₉ ↦ hV h₉) fun h₉ ↦ hV h₉))
    exact ⟨fun h₆ ↦ ⟨(h₅ h₆.2.2).2 h₆.1, h₆.2⟩, fun h₆ ↦ ⟨(h₅ h₆.2.2).1 h₆.1, h₆.2⟩⟩
  rw [h₄] at h₂
  omega

end Cost

/-! ## 7. One site after the other -/

section Order

variable {d : ℕ}

/-- The sites of `V` in an order in which each beginning has a small boundary. -/
noncomputable def order (V : Finset (Site d)) : ℕ → Site d :=
  (Bubbles.exists_peeling V.card V rfl).choose

/-- The first `s` sites of `V`. -/
noncomputable def beginning (V : Finset (Site d)) (s : ℕ) : Finset (Site d) :=
  (Finset.range s).image (order V)

theorem beginning_zero (V : Finset (Site d)) : beginning V 0 = ∅ := by
  unfold beginning
  rw [Finset.range_zero, Finset.image_empty]

theorem beginning_card (V : Finset (Site d)) : beginning V V.card = V :=
  (Bubbles.exists_peeling V.card V rfl).choose_spec.1

theorem beginning_succ (V : Finset (Site d)) (s : ℕ) :
    beginning V (s + 1) = insert (order V s) (beginning V s) := by
  unfold beginning
  rw [Finset.range_add_one, Finset.image_insert]

/-- The next site was not there before. -/
theorem order_notMem {V : Finset (Site d)} {s : ℕ} (hs : s < V.card) :
    order V s ∉ beginning V s := by
  intro h
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
  have hj' : j < s := Finset.mem_range.1 hj
  have h₁ : j = s := (Bubbles.exists_peeling V.card V rfl).choose_spec.2.1
    (Finset.mem_coe.2 (Finset.mem_range.2 (hj'.trans hs)))
    (Finset.mem_coe.2 (Finset.mem_range.2 hs)) e
  omega

theorem beginning_subset {V : Finset (Site d)} {s : ℕ} (hs : s ≤ V.card) : beginning V s ⊆ V :=
  ((Bubbles.exists_peeling V.card V rfl).choose_spec.2.2 s hs).1

/-- The boundary of each beginning is at most twice as large as the boundary of `V`. -/
theorem card_bdry_beginning_le {V : Finset (Site d)} {s : ℕ} (hs : s ≤ V.card) :
    (bdry (beginning V s)).card ≤ 2 * (bdry V).card :=
  Bubbles.card_bdry_le ((Bubbles.exists_peeling V.card V rfl).choose_spec.2.2 s hs)

/-- In dimension at least two, a finite set has at most as many sites as there are pairs of
plaquettes in its boundary: leave it from each site in two directions. -/
theorem card_le_sq {i j : Fin d} (hij : i ≠ j) (V : Finset (Site d)) :
    V.card ≤ (bdry V).card ^ 2 := by
  have h : ∀ i : Fin d, ∃ f : Site d → ℕ, ∀ u ∈ V,
      (u + (Pi.single i (f u : ℤ) : Site d), i) ∈ bdry V := by
    intro i
    have h' : ∀ u : Site d, ∃ n : ℕ, u ∈ V →
        (u + (Pi.single i (n : ℤ) : Site d), i) ∈ bdry V := by
      intro u
      by_cases hu : u ∈ V
      · obtain ⟨n, hn⟩ := Bubbles.exists_exit hu i
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ absurd h hu⟩
    choose f hf using h'
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := h i
  obtain ⟨g, hg⟩ := h j
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun u ↦ ((u + (Pi.single i (f u : ℤ) : Site d), i),
    (u + (Pi.single j (g u : ℤ) : Site d), j))) (fun u hu ↦ ?_) fun u _ u' _ e ↦ ?_
  · exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨hf u (Finset.mem_coe.1 hu), hg u (Finset.mem_coe.1 hu)⟩)
  · have e₁ : u + (Pi.single i (f u : ℤ) : Site d) = u' + (Pi.single i (f u' : ℤ) : Site d) :=
      congrArg (fun q : Bond d × Bond d ↦ q.1.1) e
    have e₂ : u + (Pi.single j (g u : ℤ) : Site d) = u' + (Pi.single j (g u' : ℤ) : Site d) :=
      congrArg (fun q : Bond d × Bond d ↦ q.2.1) e
    funext l
    by_cases hl : l = i
    · have hlj : l ≠ j := by
        rw [hl]
        exact hij
      have h₁ := congrFun e₂ l
      rwa [Contours.add_single_ne _ hlj, Contours.add_single_ne _ hlj] at h₁
    · have h₁ := congrFun e₁ l
      rwa [Contours.add_single_ne _ hl, Contours.add_single_ne _ hl] at h₁

end Order

section Steps

variable {T : ℤ} {b : Cell k → Col}

/-- **On the way there are at most `4 * size b` additional plaquettes.** -/
theorem cost_beginning_le (P : Facts k) (hb : IsConfig 0 b) (η : Site (k + 1) → ZMod 2)
    (Λ W : Finset (Site (k + 1))) {s : ℕ} (hs : s ≤ (changed T b).card) :
    cost η Λ (symmDiff W (beginning (changed T b) s)) ≤ cost η Λ W + 4 * size b := by
  have h₁ := Bubbles.cost_symmDiff_le (η := η) (Λ := Λ) W (beginning (changed T b) s)
  have h₂ := card_bdry_beginning_le hs
  have h₃ := card_bdry_changed_le P hb T
  omega

/-- The number of the steps. -/
theorem card_changed_le (P : Facts k) (hk : 0 < k) (hb : IsConfig 0 b) (T : ℤ) :
    (changed T b).card ≤ (2 * size b) ^ 2 :=
  (card_le_sq (Fin.succ_ne_zero (⟨0, hk⟩ : Fin k)) (changed T b)).trans
    (Nat.pow_le_pow_left (card_bdry_changed_le P hb T) 2)

end Steps

end ColdIsing.Rearrange
