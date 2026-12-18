/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Maps
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Ring

/-!
# The simplex as a complex

R. Steiner, *Omega-categories and chain complexes*, arXiv:math/0403237, Example 3.8: the chain
complex of a simplex has a unital and strongly loop-free basis, and its category is Street's
oriented simplex. The basis elements are the non-empty sets of vertices. Leaving out a vertex with
an even number of vertices below it belongs to the target half of the boundary, with an odd number
to the source half.

The atom of a simplex `c` is given by one rule (`af`): a face `a` of `c` lies in the target half if
each vertex of `c` that is missing in `a` has an even number of vertices of `a` below it, and in
the source half if each has an odd number. The boundary formula for it is one alternating sum
(`alt_sum`), and `∂∂ = 0` follows from it.

* `DirCx.simplexOn`, `DirCx.simplex`: the complex.
* `DirCx.simplexOn_good`, `DirCx.simplex_good`: it is good.
* `DirCx.simplexIncl`: an order embedding of the vertices gives an inclusion of complexes.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace Simplex

open Finset

variable {V : Type} [LinearOrder V]

/-! ## An alternating sum -/

/-- The sign that belongs to a parity. -/
def sgn (b : Bool) : ℤ := cond b 1 (-1)

/-- Each `u` counts with its sign if all `w` below it have the parity `e` and all `w` above it the
other one. What is left is "all are even" minus "all are odd". -/
theorem alt_sum {ι : Type} [LinearOrder ι] (p : ι → Bool) (e : Bool) (U : Finset ι) :
    ∑ u ∈ U, (if ∀ w ∈ U, w ≠ u → (p w ^^ decide (u < w)) = e then (1 : ℤ) else 0) * sgn (p u) =
      (if ∀ w ∈ U, p w = true then 1 else 0) - (if ∀ w ∈ U, p w = false then 1 else 0) := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
    have h₁ : (∀ w ∈ insert a s, w ≠ a → (p w ^^ decide (a < w)) = e) ↔ ∀ w ∈ s, p w = e := by
      constructor
      · intro h w hw
        have h' := h w (mem_insert_of_mem hw) (hs w hw).ne
        rwa [decide_eq_false (lt_asymm (hs w hw)), Bool.xor_false] at h'
      · intro h w hw hwa
        have hw' := mem_of_mem_insert_of_ne hw hwa
        rw [decide_eq_false (lt_asymm (hs w hw')), Bool.xor_false]
        exact h w hw'
    have h₂ (u : ι) (hu : u ∈ s) : (∀ w ∈ insert a s, w ≠ u → (p w ^^ decide (u < w)) = e) ↔
        (p a ^^ true) = e ∧ ∀ w ∈ s, w ≠ u → (p w ^^ decide (u < w)) = e := by
      constructor
      · intro h
        refine ⟨?_, fun w hw => h w (mem_insert_of_mem hw)⟩
        have h' := h a (mem_insert_self a s) (hs u hu).ne'
        rwa [decide_eq_true (hs u hu)] at h'
      · rintro ⟨h, h'⟩ w hw hwu
        rcases mem_insert.1 hw with hwa | hw
        · rw [hwa, decide_eq_true (hs u hu)]
          exact h
        · exact h' w hw hwu
    have h₃ : ∑ u ∈ s, (if ∀ w ∈ insert a s, w ≠ u → (p w ^^ decide (u < w)) = e then (1 : ℤ)
        else 0) * sgn (p u) = if (p a ^^ true) = e then
          (if ∀ w ∈ s, p w = true then 1 else 0) - (if ∀ w ∈ s, p w = false then 1 else 0)
        else 0 := by
      by_cases hpa : (p a ^^ true) = e
      · rw [ite_eq_left hpa, ← ih]
        refine sum_congr rfl fun u hu => ?_
        rw [if_congr ((h₂ u hu).trans (and_iff_right hpa)) rfl rfl]
      · rw [ite_eq_right hpa]
        refine sum_eq_zero fun u hu => ?_
        rw [ite_eq_right fun h => hpa ((h₂ u hu).1 h).1, zero_mul]
    have h₄ (b : Bool) : (∀ w ∈ insert a s, p w = b) ↔ p a = b ∧ ∀ w ∈ s, p w = b :=
      forall_mem_insert a s _
    have key (x y : ℤ) (b : Bool) : cond e x y * sgn b + (if (b ^^ true) = e then x - y else 0) =
        (if b = true then x else 0) - (if b = false then y else 0) := by
      cases b <;> cases e <;> simp [sgn]
      ring
    rw [sum_insert ha, if_congr h₁ rfl rfl, h₃, if_congr (h₄ true) rfl rfl,
      if_congr (h₄ false) rfl rfl, ite_and, ite_and, ← key]
    cases e <;> rfl

/-! ## Vertices below a vertex -/

/-- How many elements of `a` lie below `u`. -/
def below (a : Finset V) (u : V) : ℕ := (a.filter (· < u)).card

/-- Whether that number is even. -/
def par (a : Finset V) (u : V) : Bool := decide (Even (below a u))

theorem par_eq_iff {a : Finset V} {u : V} {e : Bool} :
    par a u = e ↔ (Even (below a u) ↔ e = true) := by
  unfold par
  by_cases h : Even (below a u) <;> cases e <;> simp [h]

theorem below_insert {a : Finset V} {u : V} (hu : u ∉ a) (w : V) :
    below (insert u a) w = below a w + if u < w then 1 else 0 := by
  unfold below
  rw [filter_insert]
  by_cases h : u < w
  · rw [ite_eq_left h, ite_eq_left h, card_insert_of_notMem fun h' => hu (mem_filter.1 h').1]
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

theorem below_insert_self {a : Finset V} {u : V} (hu : u ∉ a) :
    below (insert u a) u = below a u := by
  rw [below_insert hu, ite_eq_right (lt_irrefl u), add_zero]

theorem par_insert {a : Finset V} {u : V} (hu : u ∉ a) (w : V) :
    par (insert u a) w = (par a w ^^ decide (u < w)) := by
  unfold par
  rw [below_insert hu]
  by_cases h : u < w
  · rw [ite_eq_left h, decide_eq_true h, Bool.xor_true, ← decide_not]
    exact decide_eq_decide.2 Nat.even_add_one
  · rw [ite_eq_right h, decide_eq_false h, Bool.xor_false, add_zero]

/-! ## The two halves of the boundary -/

/-- `a` is `s` without one vertex, and the parity of that vertex in `s` is `e`. -/
def fbd (e : Bool) (s a : Finset V) : ℕ :=
  if ∃ v ∈ s, a = s.erase v ∧ (Even (s.filter (· < v)).card ↔ e = true) then 1 else 0

theorem exists_of_fbd {e : Bool} {s a : Finset V} (h : fbd e s a ≠ 0) :
    ∃ v ∈ s, a = s.erase v ∧ (Even (below s v) ↔ e = true) :=
  Classical.byContradiction fun h' => h (ite_eq_right h')

theorem fbd_insert {a : Finset V} {u : V} (hu : u ∉ a) (e : Bool) :
    fbd e (insert u a) a = if par a u = e then 1 else 0 := by
  have hb := below_insert_self hu
  unfold fbd
  refine if_congr ⟨?_, fun h => ⟨u, mem_insert_self u a, (erase_insert hu).symm, ?_⟩⟩ rfl rfl
  · rintro ⟨v, hv, hav, hp⟩
    have hvu : v = u := by
      rcases mem_insert.1 hv with h | h
      · exact h
      · rw [hav] at h
        exact absurd h (notMem_erase v _)
    rw [hvu] at hp
    rw [par_eq_iff, ← hb]
    exact hp
  · rw [par_eq_iff, ← hb] at h
    exact h

theorem fbd_eq_zero {s a : Finset V} (h : ¬ ∃ u ∉ a, insert u a = s) (e : Bool) :
    fbd e s a = 0 := by
  refine ite_eq_right ?_
  rintro ⟨v, hv, ha, _⟩
  refine h ⟨v, ?_, ?_⟩
  · rw [ha]
    exact notMem_erase v s
  · rw [ha]
    exact insert_erase hv

theorem fbd_card {e : Bool} {s a : Finset V} (h : fbd e s a ≠ 0) : a.card + 1 = s.card := by
  obtain ⟨v, hv, rfl, _⟩ := exists_of_fbd h
  exact card_erase_add_one hv

theorem fbd_disj (s a : Finset V) : fbd false s a = 0 ∨ fbd true s a = 0 := by
  by_cases h : ∃ u ∉ a, insert u a = s
  · obtain ⟨u, hu, rfl⟩ := h
    rw [fbd_insert hu, fbd_insert hu]
    cases par a u
    · exact Or.inr (ite_eq_right Bool.false_ne_true)
    · exact Or.inl (ite_eq_right Bool.false_ne_true.symm)
  · exact Or.inl (fbd_eq_zero h false)

/-- The boundary of `s` at `a`, with sign. -/
def sd (s a : Finset V) : ℤ := (fbd true s a : ℤ) - fbd false s a

theorem sd_insert {a : Finset V} {u : V} (hu : u ∉ a) : sd (insert u a) a = sgn (par a u) := by
  rw [sd, fbd_insert hu, fbd_insert hu]
  cases par a u <;> simp [sgn]

theorem sd_eq_zero {s a : Finset V} (h : ¬ ∃ u ∉ a, insert u a = s) : sd s a = 0 := by
  rw [sd, fbd_eq_zero h, fbd_eq_zero h, sub_self]

theorem sd_card {s a : Finset V} (h : a.card + 1 ≠ s.card) : sd s a = 0 := by
  refine sd_eq_zero ?_
  rintro ⟨u, hu, rfl⟩
  exact h (card_insert_of_notMem hu).symm

/-- A sum over all simplices with `a` in the boundary is a sum over the vertices outside `a`. -/
theorem sum_sd [Fintype V] (g : Finset V → ℕ) (a : Finset V) :
    ∑ s : {s : Finset V // s.Nonempty}, (g s.1 : ℤ) * sd s.1 a =
      ∑ u ∈ aᶜ, (g (insert u a) : ℤ) * sgn (par a u) := by
  have h (s : Finset V) : sd s a = ∑ u ∈ aᶜ, if s = insert u a then sgn (par a u) else 0 := by
    by_cases hs : ∃ u ∉ a, insert u a = s
    · obtain ⟨u, hu, rfl⟩ := hs
      refine (sd_insert hu).trans (Eq.symm ?_)
      refine (sum_eq_single_of_mem u (mem_compl.2 hu) fun w _ hwu => ?_).trans (ite_eq_left rfl)
      exact ite_eq_right fun h' => hwu ((insert_inj hu).1 h').symm
    · refine (sd_eq_zero hs).trans (Eq.symm ?_)
      exact sum_eq_zero fun u hu => ite_eq_right fun h' => hs ⟨u, mem_compl.1 hu, h'.symm⟩
  simp only [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hu : (insert u a).Nonempty := insert_nonempty u a
  refine (sum_eq_single_of_mem (⟨insert u a, hu⟩ : {s : Finset V // s.Nonempty}) (mem_univ _)
    fun s _ hs => ?_).trans ?_
  · rw [ite_eq_right (show ¬ s.1 = insert u a from fun h' => hs (Subtype.ext h')), mul_zero]
  · exact congrArg (fun z : ℤ => (g (insert u a) : ℤ) * z) (ite_eq_left rfl)

/-! ## The atom of a simplex -/

/-- `a` is a face of `c`, and each vertex of `c` outside `a` has parity `e` in `a`. -/
def af (e : Bool) (c a : Finset V) : ℕ := if a ⊆ c ∧ ∀ w ∈ c \ a, par a w = e then 1 else 0

theorem af_zero {e : Bool} {c a : Finset V} (h : ¬ a ⊆ c) : af e c a = 0 :=
  ite_eq_right fun h' => h h'.1

theorem af_of_subset {e : Bool} {c a : Finset V} (h : a ⊆ c) :
    af e c a = if ∀ w ∈ c \ a, par a w = e then 1 else 0 :=
  if_congr (and_iff_right h) rfl rfl

theorem af_insert {e : Bool} {c a : Finset V} (ha : a ⊆ c) {u : V} (hu : u ∈ c \ a) :
    af e c (insert u a) =
      if ∀ w ∈ c \ a, w ≠ u → (par a w ^^ decide (u < w)) = e then 1 else 0 := by
  obtain ⟨huc, hua⟩ := mem_sdiff.1 hu
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨_, h⟩ w hw hwu
    obtain ⟨hwc, hwa⟩ := mem_sdiff.1 hw
    rw [← par_insert hua]
    refine h w (mem_sdiff.2 ⟨hwc, fun h' => ?_⟩)
    rcases mem_insert.1 h' with h' | h'
    · exact hwu h'
    · exact hwa h'
  · intro h
    refine ⟨insert_subset huc ha, fun w hw => ?_⟩
    obtain ⟨hwc, hw'⟩ := mem_sdiff.1 hw
    rw [par_insert hua]
    exact h w (mem_sdiff.2 ⟨hwc, fun h' => hw' (mem_insert_of_mem h')⟩)
      fun h' => hw' (mem_insert.2 (Or.inl h'))

/-- The boundary of each half is the target half minus the source half. -/
theorem af_bdry [Fintype V] (e : Bool) (c a : Finset V) :
    ∑ s : {s : Finset V // s.Nonempty}, (af e c s.1 : ℤ) * sd s.1 a =
      (af true c a : ℤ) - af false c a := by
  rw [sum_sd (af e c) a]
  by_cases ha : a ⊆ c
  · have h₁ : ∑ u ∈ c \ a, (af e c (insert u a) : ℤ) * sgn (par a u) =
        ∑ u ∈ aᶜ, (af e c (insert u a) : ℤ) * sgn (par a u) := by
      refine sum_subset (fun u hu => mem_compl.2 (mem_sdiff.1 hu).2) fun u hu hu' => ?_
      have h : ¬ insert u a ⊆ c := fun h =>
        hu' (mem_sdiff.2 ⟨h (mem_insert_self u a), mem_compl.1 hu⟩)
      rw [af_zero h, Nat.cast_zero, zero_mul]
    rw [← h₁, af_of_subset ha, af_of_subset ha]
    refine (sum_congr rfl fun u hu => ?_).trans ((alt_sum (par a) e (c \ a)).trans ?_)
    · rw [af_insert ha hu, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    · simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have same (P : Prop) (i j : Decidable P) : @ite ℤ P i 1 0 = @ite ℤ P j 1 0 := by
        rw [Subsingleton.elim i j]
      exact congrArg₂ (· - ·) (same _ _ _) (same _ _ _)
  · rw [af_zero ha, af_zero ha, sub_self]
    refine sum_eq_zero fun u _ => ?_
    have h : ¬ insert u a ⊆ c := fun h => ha ((subset_insert u a).trans h)
    rw [af_zero h, Nat.cast_zero, zero_mul]

theorem fbd_eq_af {e : Bool} {s a : Finset V} (h : a.card + 1 = s.card) :
    fbd e s a = af e s a := by
  by_cases h' : ∃ u ∉ a, insert u a = s
  · obtain ⟨u, hu, rfl⟩ := h'
    rw [fbd_insert hu, af_of_subset (subset_insert u a)]
    refine if_congr ⟨fun hp w hw => ?_, fun hp => ?_⟩ rfl rfl
    · obtain ⟨hw₁, hw₂⟩ := mem_sdiff.1 hw
      rcases mem_insert.1 hw₁ with hwu | hwa
      · rw [hwu]
        exact hp
      · exact absurd hwa hw₂
    · exact hp u (mem_sdiff.2 ⟨mem_insert_self u a, hu⟩)
  · rw [fbd_eq_zero h', af_zero fun hs => h' (exists_eq_insert_iff.2 ⟨hs, h⟩)]

/-- `∂∂ = 0`. -/
theorem sd_sd [Fintype V] (c a : Finset V) :
    ∑ s : {s : Finset V // s.Nonempty}, sd c s.1 * sd s.1 a = 0 := by
  by_cases h : a.card + 2 = c.card
  · have h' (s : {s : Finset V // s.Nonempty}) : sd c s.1 * sd s.1 a =
        (af true c s.1 : ℤ) * sd s.1 a - (af false c s.1 : ℤ) * sd s.1 a := by
      by_cases hs : a.card + 1 = s.1.card
      · have hc : sd c s.1 = (af true c s.1 : ℤ) - af false c s.1 := by
          rw [sd, fbd_eq_af (by omega), fbd_eq_af (by omega)]
        rw [hc, sub_mul]
      · rw [sd_card hs]
        simp only [mul_zero, sub_self]
    refine (sum_congr rfl fun s _ => h' s).trans ?_
    rw [sum_sub_distrib, af_bdry, af_bdry, sub_self]
  · refine sum_eq_zero fun s _ => ?_
    by_cases hs : a.card + 1 = s.1.card
    · rw [sd_card (show s.1.card + 1 ≠ c.card by omega), zero_mul]
    · rw [sd_card hs, mul_zero]

/-! ## The two lowest vertices -/

theorem two_lowest {s : Finset V} (h : 2 ≤ s.card) : ∃ m ∈ s, ∃ v ∈ s, m < v ∧
    par s m = true ∧ par s v = false := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image s id (card_pos.1 (by omega))
  have hs : (s.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hm]; omega)
  obtain ⟨v, hv, hvmin⟩ := exists_min_image (s.erase m) id hs
  obtain ⟨hvm, hvs⟩ := mem_erase.1 hv
  have hmv : m < v := lt_of_le_of_ne (hmin v hvs) (Ne.symm hvm)
  refine ⟨m, hm, v, hvs, hmv, ?_, ?_⟩
  · have h₀ : s.filter (· < m) = ∅ := filter_eq_empty_iff.2 fun w hw => not_lt.2 (hmin w hw)
    rw [par, below, h₀]
    rfl
  · have h₁ : s.filter (· < v) = {m} := by
      ext w
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hw, hwv⟩
        by_contra hwm
        exact absurd hwv (not_lt.2 (hvmin w (mem_erase.2 ⟨hwm, hw⟩)))
      · rintro rfl
        exact ⟨hm, hmv⟩
    rw [par, below, h₁]
    rfl

theorem sum_fbd_eq_one [Fintype V] {e : Bool} {s : Finset V} {v : V} (hv : v ∈ s)
    (h₀ : (s.erase v).Nonempty) (hp : par s v = e) (hu : ∀ w ∈ s, par s w = e → w = v) :
    ∑ a : {s : Finset V // s.Nonempty}, fbd e s a.1 = 1 := by
  refine (sum_eq_single_of_mem (⟨s.erase v, h₀⟩ : {s : Finset V // s.Nonempty}) (mem_univ _)
    fun a _ ha => ?_).trans ?_
  · refine ite_eq_right ?_
    rintro ⟨w, hw, haw, hpw⟩
    refine ha (Subtype.ext ?_)
    rw [haw, hu w hw (par_eq_iff.2 hpw)]
  · exact ite_eq_left ⟨v, hv, rfl, par_eq_iff.1 hp⟩

/-- An edge has one start and one end. -/
theorem sum_fbd_edge [Fintype V] {s : Finset V} (h : s.card = 2) :
    ∑ a : {s : Finset V // s.Nonempty}, fbd true s a.1 =
      ∑ a : {s : Finset V // s.Nonempty}, fbd false s a.1 := by
  obtain ⟨m, hm, v, hv, hmv, hpm, hpv⟩ := two_lowest h.ge
  have hs : ({m, v} : Finset V) = s := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases mem_insert.1 hw with hw | hw
      · rwa [hw]
      · rwa [mem_singleton.1 hw]
    · rw [h, card_pair hmv.ne]
  have two (w : V) (hw : w ∈ s) : w = m ∨ w = v := by
    rw [← hs] at hw
    rcases mem_insert.1 hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (mem_singleton.1 hw)
  rw [sum_fbd_eq_one (e := true) hm ⟨v, mem_erase.2 ⟨hmv.ne', hv⟩⟩ hpm fun w hw hp => ?_,
    sum_fbd_eq_one (e := false) hv ⟨m, mem_erase.2 ⟨hmv.ne, hm⟩⟩ hpv fun w hw hp => ?_]
  · rcases two w hw with h' | h'
    · rw [h', hpm] at hp
      exact absurd hp.symm Bool.false_ne_true
    · exact h'
  · rcases two w hw with h' | h'
    · exact h'
    · rw [h', hpv] at hp
      exact absurd hp Bool.false_ne_true

/-! ## The total order -/

/-- How many vertices lie above `t`. -/
def ht [Fintype V] (t : V) : ℕ := (univ.filter (t < ·)).card

theorem ht_lt [Fintype V] {t t' : V} (h : t < t') : ht t' < ht t := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun w hw => ?_, fun h' => ?_⟩)
  · exact mem_filter.2 ⟨mem_univ w, h.trans (mem_filter.1 hw).2⟩
  · have h₁ : t' ∈ univ.filter (t < ·) := mem_filter.2 ⟨mem_univ t', h⟩
    rw [← h'] at h₁
    exact lt_irrefl t' (mem_filter.1 h₁).2

/-- Comparison of binary numbers: the first difference decides. -/
theorem lex_lt [Fintype V] {S T : Finset V} {v : V} (hT : v ∈ T) (hS : v ∉ S)
    (h : ∀ t ∈ S, t < v → t ∈ T) : ∑ t ∈ S, 2 ^ ht t < ∑ t ∈ T, 2 ^ ht t := by
  have e₁ : ∑ t ∈ S with t < v, 2 ^ ht t + ∑ t ∈ S with ¬ t < v, 2 ^ ht t = ∑ t ∈ S, 2 ^ ht t :=
    sum_filter_add_sum_filter_not S (· < v) _
  have e₂ : ∑ t ∈ T with t < v, 2 ^ ht t + ∑ t ∈ T with ¬ t < v, 2 ^ ht t = ∑ t ∈ T, 2 ^ ht t :=
    sum_filter_add_sum_filter_not T (· < v) _
  have h₁ : ∑ t ∈ S with ¬ t < v, 2 ^ ht t < 2 ^ ht v := by
    have inj : Set.InjOn ht (S.filter fun t => ¬ t < v : Set V) := by
      intro a _ b _ hab
      rcases lt_trichotomy a b with h' | h' | h'
      · exact absurd hab (ht_lt h').ne'
      · exact h'
      · exact absurd hab (ht_lt h').ne
    rw [← sum_image (f := fun k => 2 ^ k) inj]
    refine Nat.geomSum_lt le_rfl fun k hk => ?_
    obtain ⟨t, ht', rfl⟩ := mem_image.1 hk
    obtain ⟨htS, htv⟩ := mem_filter.1 ht'
    refine ht_lt (lt_of_le_of_ne (not_lt.1 htv) fun h' => hS ?_)
    rwa [h']
  have h₂ : ∑ t ∈ S with t < v, 2 ^ ht t ≤ ∑ t ∈ T with t < v, 2 ^ ht t := by
    refine sum_le_sum_of_subset fun t ht' => ?_
    obtain ⟨htS, htv⟩ := mem_filter.1 ht'
    exact mem_filter.2 ⟨h t htS htv, htv⟩
  have h₃ : 2 ^ ht v ≤ ∑ t ∈ T with ¬ t < v, 2 ^ ht t :=
    single_le_sum (f := fun t => 2 ^ ht t) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨hT, lt_irrefl v⟩)
  rw [← e₁, ← e₂]
  exact Nat.add_lt_add_of_le_of_lt h₂ (h₁.trans_le h₃)

/-- How many elements of `s` are at most `t`. -/
def upto (s : Finset V) (t : V) : ℕ := (s.filter (· ≤ t)).card

theorem upto_erase_lt {s : Finset V} {v t : V} (h : t < v) : upto (s.erase v) t = upto s t := by
  refine congrArg card (Finset.ext fun w => ?_)
  rw [mem_filter, mem_filter, mem_erase]
  exact ⟨fun h' => ⟨h'.1.2, h'.2⟩, fun h' => ⟨⟨(h'.2.trans_lt h).ne, h'.1⟩, h'.2⟩⟩

theorem upto_erase_self {s : Finset V} {v : V} : upto (s.erase v) v = below s v := by
  refine congrArg card (Finset.ext fun w => ?_)
  rw [mem_filter, mem_filter, mem_erase]
  exact ⟨fun h' => ⟨h'.1.2, lt_of_le_of_ne h'.2 h'.1.1⟩, fun h' => ⟨⟨h'.2.ne, h'.1⟩, h'.2.le⟩⟩

theorem upto_self {s : Finset V} {v : V} (hv : v ∈ s) : upto s v = below s v + 1 := by
  have h : s.filter (· ≤ v) = insert v (s.filter (· < v)) := by
    ext w
    rw [mem_insert, mem_filter, mem_filter]
    constructor
    · rintro ⟨hw, hwv⟩
      rcases hwv.eq_or_lt with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨hw, h'⟩
    · rintro (h' | ⟨hw, h'⟩)
      · rw [h']
        exact ⟨hv, le_rfl⟩
      · exact ⟨hw, h'.le⟩
  have hv' : v ∉ s.filter (· < v) := fun h' => lt_irrefl v (mem_filter.1 h').2
  rw [upto, h]
  exact card_insert_of_notMem hv'

/-- The places of Steiner's total order (his Example 3.8), as binary numbers: the digit at the
vertex `t` is 1 if an even number of elements of `s` is at most `t`. -/
def rk [Fintype V] (s : Finset V) : ℕ := ∑ t with Even (upto s t), 2 ^ ht t

theorem rk_lt_of_source [Fintype V] {s a : Finset V} (h : fbd false s a ≠ 0) : rk a < rk s := by
  obtain ⟨v, hv, rfl, hp⟩ := exists_of_fbd h
  have odd : ¬ Even (below s v) := fun h' => Bool.false_ne_true (hp.1 h')
  refine lex_lt (v := v) (mem_filter.2 ⟨mem_univ v, ?_⟩) (fun h' => ?_) fun t ht' htv => ?_
  · rw [upto_self hv]
    exact Nat.even_add_one.2 odd
  · have h₁ := (mem_filter.1 h').2
    rw [upto_erase_self] at h₁
    exact odd h₁
  · have h₁ := (mem_filter.1 ht').2
    rw [upto_erase_lt htv] at h₁
    exact mem_filter.2 ⟨mem_univ t, h₁⟩

theorem rk_lt_of_target [Fintype V] {s a : Finset V} (h : fbd true s a ≠ 0) : rk s < rk a := by
  obtain ⟨v, hv, rfl, hp⟩ := exists_of_fbd h
  have even : Even (below s v) := hp.2 rfl
  refine lex_lt (v := v) (mem_filter.2 ⟨mem_univ v, ?_⟩) (fun h' => ?_) fun t ht' htv => ?_
  · rw [upto_erase_self]
    exact even
  · have h₁ := (mem_filter.1 h').2
    rw [upto_self hv] at h₁
    exact Nat.even_add_one.1 h₁ even
  · have h₁ := (mem_filter.1 ht').2
    rw [← upto_erase_lt htv] at h₁
    exact mem_filter.2 ⟨mem_univ t, h₁⟩

/-! ## The ends of a simplex -/

/-- The last vertex (`e = true`) and the first (`e = false`). -/
theorem exists_end (e : Bool) {c : Finset V} (hc : c.Nonempty) :
    ∃ v ∈ c, ∀ w ∈ c, w ≠ v → decide (v < w) = !e := by
  cases e
  · obtain ⟨v, hv, h⟩ := exists_min_image c id hc
    exact ⟨v, hv, fun w hw hwv => decide_eq_true (lt_of_le_of_ne (h w hw) (Ne.symm hwv))⟩
  · obtain ⟨v, hv, h⟩ := exists_max_image c id hc
    exact ⟨v, hv, fun w hw _ => decide_eq_false (not_lt.2 (h w hw))⟩

theorem par_singleton (v w : V) : par {v} w = !decide (v < w) := by
  have h := par_insert (notMem_empty v) w
  rw [insert_empty_eq] at h
  have h₀ : par (∅ : Finset V) w = true := by
    rw [par, below, filter_empty]
    rfl
  rw [h, h₀, Bool.true_xor]

/-- In dimension 0 each half of the atom is one vertex. -/
theorem af_vertex [Fintype V] (e : Bool) {c : Finset V} (hc : c.Nonempty) :
    ∑ a : {s : Finset V // s.Nonempty} with a.1.card - 1 = 0, af e c a.1 = 1 := by
  obtain ⟨v, hv, h⟩ := exists_end e hc
  have h₀ : ({v} : Finset V).card - 1 = 0 := by rw [card_singleton]
  refine (sum_eq_single_of_mem (⟨{v}, singleton_nonempty v⟩ : {s : Finset V // s.Nonempty})
    (mem_filter.2 ⟨mem_univ _, h₀⟩) fun a ha hav => ?_).trans ?_
  · have h₁ : a.1.card - 1 = 0 := (mem_filter.1 ha).2
    have h₂ := card_pos.2 a.2
    obtain ⟨x, hx⟩ := card_eq_one.1 (show a.1.card = 1 by omega)
    refine ite_eq_right ?_
    rintro ⟨hac, hp⟩
    rw [hx] at hac hp
    have hxc : x ∈ c := hac (mem_singleton_self x)
    refine hav (Subtype.ext (hx.trans ?_))
    by_contra hne
    have hxv : x ≠ v := fun h' => hne (by rw [h'])
    have p₁ := h x hxc hxv
    have p₂ := hp v (mem_sdiff.2 ⟨hv, fun h' => hxv (mem_singleton.1 h').symm⟩)
    rw [par_singleton] at p₂
    rcases lt_or_gt_of_ne hxv with h' | h'
    · rw [decide_eq_false (lt_asymm h')] at p₁
      rw [decide_eq_true h'] at p₂
      cases e <;> simp at p₁ p₂
    · rw [decide_eq_true h'] at p₁
      rw [decide_eq_false (lt_asymm h')] at p₂
      cases e <;> simp at p₁ p₂
  · refine ite_eq_left ⟨singleton_subset_iff.2 hv, fun w hw => ?_⟩
    obtain ⟨hw, hwv⟩ := mem_sdiff.1 hw
    rw [par_singleton, h w hw fun h' => hwv (mem_singleton.2 h'), Bool.not_not]

/-! ## Maps of the vertices -/

variable {W : Type} [LinearOrder W]

theorem below_map (f : V ↪o W) (s : Finset V) (v : V) :
    below (s.map f.toEmbedding) (f v) = below s v := by
  rw [below, filter_map, card_map]
  refine congrArg card (filter_congr fun w _ => ?_)
  exact f.lt_iff_lt

theorem erase_map (f : V ↪o W) (s : Finset V) (v : V) :
    (s.map f.toEmbedding).erase (f v) = (s.erase v).map f.toEmbedding :=
  (map_erase f.toEmbedding s v).symm

theorem fbd_map (f : V ↪o W) (e : Bool) (s a : Finset V) :
    fbd e (s.map f.toEmbedding) (a.map f.toEmbedding) = fbd e s a := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨w, hw, ha, hp⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    refine ⟨v, hv, map_injective f.toEmbedding (ha.trans (erase_map f s v)), ?_⟩
    have h := below_map f s v
    unfold below at h
    rw [← h]
    exact hp
  · rintro ⟨v, hv, ha, hp⟩
    refine ⟨f v, mem_map_of_mem f.toEmbedding hv, ?_, ?_⟩
    · rw [erase_map, ha]
    · have h := below_map f s v
      unfold below at h
      rw [h]
      exact hp

end Simplex

namespace DirCx

open Simplex

/-- The simplex with the vertices `V`. -/
def simplexOn (V : Type) [Fintype V] [LinearOrder V] : DirCx where
  B := {s : Finset V // s.Nonempty}
  dim s := s.1.card - 1
  bd e s a := fbd e s.1 a.1
  bd_dim e s a h := by
    have h₁ := fbd_card h
    have h₂ := Finset.card_pos.2 a.2
    change a.1.card - 1 + 1 = s.1.card - 1
    omega
  bd_disj s a := fbd_disj s.1 a.1
  bd_bd c a := sd_sd c.1 a.1
  aug s h := by
    have h₁ : s.1.card - 1 = 1 := h
    exact sum_fbd_edge (by omega)

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The atom of a simplex, given by its two halves. -/
def simplexAtom (c : (simplexOn V).B) : (simplexOn V).Cell where
  x e a := af e c.1 a.1
  aug e := af_vertex e c.2
  bdry e a := af_bdry e c.1 a.1

theorem simplexAtom_isAtom (c : (simplexOn V).B) : IsAtom (simplexAtom c) c where
  above e a h := by
    have h' : c.1.card - 1 < a.1.card - 1 := h
    refine af_zero fun hs => ?_
    have := Finset.card_le_card hs
    omega
  top e a h := by
    have h' : a.1.card - 1 = c.1.card - 1 := h
    have h₁ := Finset.card_pos.2 a.2
    have h₂ := Finset.card_pos.2 c.2
    by_cases hac : a = c
    · rw [ite_eq_left hac, hac]
      refine ite_eq_left ⟨Finset.Subset.refl _, fun w hw => ?_⟩
      rw [Finset.sdiff_self] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [ite_eq_right hac]
      refine af_zero fun hs => hac (Subtype.ext ?_)
      exact Finset.eq_of_subset_of_card_le hs (by omega)
  disj a h := by
    have h' : a.1.card - 1 < c.1.card - 1 := h
    by_cases hs : a.1 ⊆ c.1
    · have hne : (c.1 \ a.1).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro h₀
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h₀)
        omega
      obtain ⟨w, hw⟩ := hne
      rcases Bool.eq_false_or_eq_true (par a.1 w) with hp | hp
      · refine Or.inl (ite_eq_right fun h₁ => ?_)
        rw [h₁.2 w hw] at hp
        exact Bool.false_ne_true hp
      · refine Or.inr (ite_eq_right fun h₁ => ?_)
        rw [h₁.2 w hw] at hp
        exact Bool.false_ne_true hp.symm
    · exact Or.inl (af_zero hs)

/-- The complex of a simplex is good: unital and strongly loop-free. -/
theorem simplexOn_good (V : Type) [Fintype V] [LinearOrder V] : (simplexOn V).Good where
  pos e s h := by
    have h' : 0 < s.1.card - 1 := h
    obtain ⟨m, hm, v, hv, hmv, hpm, hpv⟩ := two_lowest (s := s.1) (by omega)
    cases e
    · refine ⟨⟨s.1.erase v, m, Finset.mem_erase.2 ⟨hmv.ne, hm⟩⟩, ?_⟩
      refine ne_of_eq_of_ne (b := 1) (ite_eq_left ⟨v, hv, rfl, par_eq_iff.1 hpv⟩) one_ne_zero
    · refine ⟨⟨s.1.erase m, v, Finset.mem_erase.2 ⟨hmv.ne', hv⟩⟩, ?_⟩
      refine ne_of_eq_of_ne (b := 1) (ite_eq_left ⟨m, hm, rfl, par_eq_iff.1 hpm⟩) one_ne_zero
  order := ⟨fun s => rk s.1, fun _ _ => ⟨rk_lt_of_source, rk_lt_of_target⟩⟩
  unital e c := (simplexAtom_isAtom c).unital e

theorem atom_simplexOn (h : (simplexOn V).Good) (c : (simplexOn V).B) :
    atom h c = simplexAtom c :=
  ((simplexAtom_isAtom c).eq_atom h).symm

/-- The standard simplex with the vertices `0, ..., n`. -/
abbrev simplex (n : ℕ) : DirCx := simplexOn (Fin (n + 1))

theorem simplex_good (n : ℕ) : (simplex n).Good := simplexOn_good _

/-! ## Inclusions of simplices -/

variable {W : Type} [Fintype W] [LinearOrder W]

/-- An order embedding of the vertices gives an inclusion of the simplices. -/
def simplexIncl (f : V ↪o W) : Incl (simplexOn V) (simplexOn W) where
  toFun s := ⟨s.1.map f.toEmbedding, s.2.map⟩
  inj s t h := Subtype.ext (Finset.map_injective f.toEmbedding (congrArg Subtype.val h))
  dim_eq s := congrArg (· - 1) (Finset.card_map f.toEmbedding)
  bd_eq e s a := fbd_map f e s.1 a.1
  closed e s b h := by
    obtain ⟨w, hw, hb, _⟩ := exists_of_fbd h
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hw
    have hb' : b.1 = (s.1.erase v).map f.toEmbedding := hb.trans (erase_map f s.1 v)
    have hne : (s.1.erase v).Nonempty := by
      have := b.2
      rwa [hb', Finset.map_nonempty] at this
    exact ⟨⟨s.1.erase v, hne⟩, Subtype.ext hb'.symm⟩

theorem simplexIncl_refl :
    simplexIncl (RelEmbedding.refl (· ≤ ·) : V ↪o V) = Incl.refl (simplexOn V) :=
  Incl.ext' fun _ => Subtype.ext Finset.map_refl

theorem simplexIncl_trans {X : Type} [Fintype X] [LinearOrder X] (f : V ↪o W) (g : W ↪o X) :
    simplexIncl (f.trans g) = (simplexIncl f).trans (simplexIncl g) :=
  Incl.ext' fun s => Subtype.ext (Finset.map_map f.toEmbedding g.toEmbedding s.1).symm

end DirCx

end HenryConjecture641.Lib
