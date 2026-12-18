/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Orientals
public import HenryConjecture641.Defs

/-!
# The arrows of an oriental as tables

`Defs.lean` describes the arrows of the `n`-th oriental by tables of numbers, one for each
half and each set of vertices. The proofs use the complex of the simplex, whose basis consists of
the non-empty sets of vertices. Here it is proved that both are the same (R. Steiner,
arXiv:math/0403237, Definitions 2.6, 2.8 and 3.2, and Example 3.8):

* `table`: the table of an arrow; it is 0 at the empty set.
* `isCell_iff_table`: the tables that satisfy `IsCell` are those of the arrows.
* `table_cut`, `table_comp`: source, target and composite.
* `table_simplexAtom`: the atoms.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641

open HenryConjecture641.Lib Lib.Simplex

variable {n : ℕ}

/-! ## The table of an arrow -/

/-- The two halves of an arrow, and 0 at the empty set. -/
def table (x : (DirCx.simplex n).Cell) : Table n := fun e s =>
  if h : s.Nonempty then x.x e ⟨s, h⟩ else 0

theorem table_of_nonempty (x : (DirCx.simplex n).Cell) (e : Bool) {s : Finset (Fin (n + 1))}
    (h : s.Nonempty) : table x e s = x.x e ⟨s, h⟩ := dite_eq_left h

theorem table_empty (x : (DirCx.simplex n).Cell) (e : Bool) : table x e ∅ = 0 :=
  dite_eq_right Finset.not_nonempty_empty

theorem table_injective : Function.Injective (table (n := n)) := fun x y h =>
  DirCx.cell_eq fun e b => by
    have h' : table x e b.1 = table y e b.1 := congrFun (congrFun h e) b.1
    rw [table_of_nonempty x e b.2, table_of_nonempty y e b.2] at h'
    exact h'

/-! ## The boundary -/

theorem card_filter_lt (s : Finset (Fin (n + 1))) (v : Fin (n + 1)) :
    (s.filter (· < v)).card = below s v := rfl

theorem neg_one_pow_eq_sgn (k : ℕ) : (-1 : ℤ) ^ k = sgn (decide (Even k)) := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, decide_eq_true h]
    rfl
  · rw [h.neg_one_pow, decide_eq_false (Nat.not_even_iff_odd.2 h)]
    rfl

/-- The two formulas for the coefficients of the boundary agree. -/
theorem incidence_eq_sd (s a : Finset (Fin (n + 1))) : incidence s a = sd s a := by
  by_cases h : ∃ u ∉ a, insert u a = s
  · obtain ⟨u, hu, rfl⟩ := h
    have hm : u ∈ (insert u a).filter fun v => (insert u a).erase v = a :=
      Finset.mem_filter.2 ⟨Finset.mem_insert_self u a, Finset.erase_insert hu⟩
    have h₁ : ((insert u a).filter (· < u)).card = below a u :=
      (card_filter_lt (insert u a) u).trans (below_insert_self hu)
    have h₂ : (-1 : ℤ) ^ ((insert u a).filter (· < u)).card = sgn (par a u) := by
      rw [h₁]
      exact neg_one_pow_eq_sgn (below a u)
    refine Eq.trans ?_ (h₂.trans (sd_insert hu).symm)
    unfold incidence
    refine Finset.sum_eq_single_of_mem u hm fun v hv hvu => ?_
    obtain ⟨hv, hva⟩ := Finset.mem_filter.1 hv
    have h₃ : v ∈ a := (Finset.mem_insert.1 hv).resolve_left hvu
    exact absurd ((Finset.ext_iff.1 hva v).2 h₃) (Finset.notMem_erase v _)
  · refine Eq.trans ?_ (sd_eq_zero h).symm
    unfold incidence
    refine Finset.sum_eq_zero fun v hv => absurd ?_ h
    obtain ⟨hv, hva⟩ := Finset.mem_filter.1 hv
    refine ⟨v, fun h' => Finset.notMem_erase v s ((Finset.ext_iff.1 hva v).2 h'), ?_⟩
    rw [← hva]
    exact Finset.insert_erase hv

/-! ## Two sums -/

/-- The empty set doesn't count. -/
theorem sum_nonempty (t : Finset (Fin (n + 1)) → ℤ) (h : t ∅ = 0) :
    ∑ s, t s = ∑ b : {s : Finset (Fin (n + 1)) // s.Nonempty}, t b.1 := by
  have h₁ : ∑ s : Finset (Fin (n + 1)) with s.Nonempty, t s = ∑ s, t s :=
    Finset.sum_filter_of_ne fun _ _ hs => Finset.ne_empty_iff_nonempty.1 fun h₀ =>
      hs ((congrArg t h₀).trans h)
  refine h₁.symm.trans ?_
  exact Finset.sum_subtype _ (fun s => by simp) t

/-- The faces of dimension 0 are the vertices. -/
theorem sum_vertices (t : Finset (Fin (n + 1)) → ℕ) :
    ∑ b : {s : Finset (Fin (n + 1)) // s.Nonempty} with b.1.card - 1 = 0, t b.1 = ∑ v, t {v} := by
  refine Eq.symm (Finset.sum_nbij
    (fun v => (⟨{v}, Finset.singleton_nonempty v⟩ : {s : Finset (Fin (n + 1)) // s.Nonempty}))
    (fun v _ => ?_) (fun v _ w _ h => ?_) (fun b hb => ?_) fun _ _ => rfl)
  · have h₀ : ({v} : Finset (Fin (n + 1))).card - 1 = 0 := by rw [Finset.card_singleton]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩
  · have h' : ({v} : Finset (Fin (n + 1))) = {w} := congrArg Subtype.val h
    exact Finset.singleton_injective h'
  · have h₁ : b.1.card - 1 = 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    have h₂ := Finset.card_pos.2 b.2
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show b.1.card = 1 by omega)
    exact ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), Subtype.ext hv.symm⟩

/-! ## Which tables are arrows -/

theorem isCell_table (x : (DirCx.simplex n).Cell) : IsCell (table x) where
  empty := table_empty x
  aug e := by
    refine (sum_vertices (table x e)).symm.trans (Eq.trans ?_ (x.aug e))
    exact Finset.sum_congr rfl fun b _ => table_of_nonempty x e b.2
  boundary e a ha := by
    have h₀ : (table x e ∅ : ℤ) * incidence ∅ a = 0 := by
      rw [table_empty, Nat.cast_zero, zero_mul]
    have h₁ : ∑ b : {s : Finset (Fin (n + 1)) // s.Nonempty}, (x.x e b : ℤ) * sd b.1 a =
        (x.x true ⟨a, ha⟩ : ℤ) - x.x false ⟨a, ha⟩ := x.bdry e ⟨a, ha⟩
    have h₂ (b : {s : Finset (Fin (n + 1)) // s.Nonempty}) :
        (table x e b.1 : ℤ) * incidence b.1 a = (x.x e b : ℤ) * sd b.1 a := by
      rw [incidence_eq_sd, table_of_nonempty x e b.2]
    rw [table_of_nonempty x true ha, table_of_nonempty x false ha]
    refine (sum_nonempty (fun s => (table x e s : ℤ) * incidence s a) h₀).trans (Eq.trans ?_ h₁)
    exact Finset.sum_congr rfl fun b _ => h₂ b

/-- The arrow with a given table. -/
def cellOf (t : Table n) (ht : IsCell t) : (DirCx.simplex n).Cell where
  x e b := t e b.1
  aug e := (sum_vertices (t e)).trans (ht.aug e)
  bdry e a := by
    have h₀ : (t e ∅ : ℤ) * incidence ∅ a.1 = 0 := by
      rw [ht.empty, Nat.cast_zero, zero_mul]
    have h₁ : ∑ b : {s : Finset (Fin (n + 1)) // s.Nonempty}, (t e b.1 : ℤ) * incidence b.1 a.1 =
        (t true a.1 : ℤ) - t false a.1 :=
      (sum_nonempty (fun s => (t e s : ℤ) * incidence s a.1) h₀).symm.trans
        (ht.boundary e a.1 a.2)
    refine Eq.trans ?_ h₁
    exact Finset.sum_congr rfl fun b _ =>
      congrArg (fun z : ℤ => (t e b.1 : ℤ) * z) (incidence_eq_sd b.1 a.1).symm

theorem table_cellOf (t : Table n) (ht : IsCell t) : table (cellOf t ht) = t := by
  funext e s
  rcases s.eq_empty_or_nonempty with rfl | h
  · rw [table_empty, ht.empty]
  · exact table_of_nonempty (cellOf t ht) e h

/-- **The tables that satisfy `IsCell` are those of the arrows.** -/
theorem isCell_iff_table (t : Table n) : IsCell t ↔ ∃ x, table x = t := by
  refine ⟨fun h => ⟨cellOf t h, table_cellOf t h⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact isCell_table x

/-! ## Source, target and composite -/

theorem cut_low (e : Bool) {k : ℕ} (t : Table n) (e' : Bool) {s : Finset (Fin (n + 1))}
    (h : s.card ≤ k) : cut e k t e' s = t e' s := ite_eq_left h

theorem cut_mid (e : Bool) {k : ℕ} (t : Table n) (e' : Bool) {s : Finset (Fin (n + 1))}
    (h : s.card = k + 1) : cut e k t e' s = t e s :=
  (ite_eq_right (show ¬ s.card ≤ k by omega)).trans (ite_eq_left h)

theorem cut_high (e : Bool) {k : ℕ} (t : Table n) (e' : Bool) {s : Finset (Fin (n + 1))}
    (h : k + 1 < s.card) : cut e k t e' s = 0 :=
  (ite_eq_right (show ¬ s.card ≤ k by omega)).trans (ite_eq_right (show ¬ s.card = k + 1 by omega))

theorem cut_empty (e : Bool) (k : ℕ) (t : Table n) (e' : Bool) : cut e k t e' ∅ = t e' ∅ :=
  cut_low e t e' (by rw [Finset.card_empty]; exact Nat.zero_le k)

theorem dim_eq (s : Finset (Fin (n + 1))) (h : s.Nonempty) :
    (DirCx.simplex n).dim ⟨s, h⟩ = s.card - 1 := rfl

theorem table_cut (e : Bool) (k : ℕ) (x : (DirCx.simplex n).Cell) :
    table (x.cut e k) = cut e k (table x) := by
  funext e' s
  rcases s.eq_empty_or_nonempty with rfl | h
  · rw [cut_empty, table_empty (x.cut e k), table_empty x]
  · have hd := dim_eq s h
    have hs := Finset.card_pos.2 h
    rw [table_of_nonempty (x.cut e k) e' h]
    rcases Nat.lt_trichotomy s.card (k + 1) with hk | hk | hk
    · rw [cut_low e (table x) e' (by omega), table_of_nonempty x e' h]
      exact DirCx.Cell.cut_lt x e' (by omega)
    · rw [cut_mid e (table x) e' hk, table_of_nonempty x e h]
      exact DirCx.Cell.cut_eq x e' (by omega)
    · rw [cut_high e (table x) e' hk]
      exact DirCx.Cell.cut_gt x e' (by omega)

/-- `x #_k y = x + y - (target of x in dimension k)`. -/
theorem table_comp (k : ℕ) (x y : (DirCx.simplex n).Cell) (h : x.cut true k = y.cut false k)
    (e : Bool) (s : Finset (Fin (n + 1))) :
    table (x.comp k y h) e s + cut true k (table x) e s = table x e s + table y e s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [cut_empty, table_empty (x.comp k y h), table_empty x, table_empty y]
  · have hd := dim_eq s hs
    have hc := Finset.card_pos.2 hs
    have g := DirCx.Cell.glue_iff.1 h ⟨s, hs⟩
    rw [table_of_nonempty (x.comp k y h) e hs, DirCx.comp_x k x y h e ⟨s, hs⟩,
      table_of_nonempty x e hs, table_of_nonempty y e hs]
    rcases Nat.lt_trichotomy s.card (k + 1) with hk | hk | hk
    · have hk' : (DirCx.simplex n).dim ⟨s, hs⟩ < k := by omega
      have g' := g.1 hk'
      rw [cut_low true (table x) e (by omega), table_of_nonempty x e hs, ite_eq_left hk']
      cases e
      · rw [g'.2]
      · rw [g'.1]
    · have hk' : (DirCx.simplex n).dim ⟨s, hs⟩ = k := by omega
      have g' := g.2 hk'
      rw [cut_mid true (table x) e hk, table_of_nonempty x true hs, ite_eq_right (by omega),
        ite_eq_left hk']
      cases e
      · rw [Bool.cond_false, g']
      · rw [Bool.cond_true, Nat.add_comm]
    · rw [cut_high true (table x) e hk, ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_zero]

/-! ## The atoms -/

/-- The table of the atom of a face is the formula `atom`. -/
theorem table_simplexAtom (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    table (DirCx.simplexAtom (⟨s, hs⟩ : (DirCx.simplex n).B)) = atom s := by
  funext e a
  rcases a.eq_empty_or_nonempty with rfl | ha
  · rw [table_empty]
    exact (ite_eq_right fun h => Finset.not_nonempty_empty h.1).symm
  · rw [table_of_nonempty _ e ha]
    by_cases h : a ⊆ s ∧ ∀ v ∈ s \ a, par a v = e
    · have h₁ : af e s a = 1 := ite_eq_left h
      have h₂ : atom s e a = 1 := ite_eq_left ⟨ha, h.1, fun v hv => par_eq_iff.1 (h.2 v hv)⟩
      exact h₁.trans h₂.symm
    · have h₁ : af e s a = 0 := ite_eq_right h
      have h₂ : atom s e a = 0 :=
        ite_eq_right fun h' => h ⟨h'.2.1, fun v hv => par_eq_iff.2 (h'.2.2 v hv)⟩
      exact h₁.trans h₂.symm

end HenryConjecture641
