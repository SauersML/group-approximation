/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/RowColumn.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.ExchangeSplit
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Short exchanges along rows and columns give all exchanges

`stepSwitches` is the finite set of exchanges `exch p q a b` with all words of length at most three whose two
rectangles share their row (`q = b`) or their column (`p = a`).

* `exch_mem_of_short`: a subgroup containing `stepSwitches` contains every exchange.

A long row exchange is conjugated by a short one to a shorter row exchange (`row_shorten`), and any exchange is a
product of at most two conjugates of row or column exchanges.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

/-- The short exchanges of two rectangles in one row or in one column. -/
def stepSwitches : Set brinTwoV :=
  {g | ∃ p q a b : List Bool, p.length ≤ 3 ∧ q.length ≤ 3 ∧ a.length ≤ 3 ∧ b.length ≤ 3 ∧
    (q = b ∨ p = a) ∧ g = exch p q a b}

theorem stepSwitches_finite : stepSwitches.Finite := by
  have h : {l : List Bool | l.length ≤ 3}.Finite := List.finite_length_le Bool 3
  refine (((h.prod h).prod (h.prod h)).image fun r : (List Bool × List Bool) × List Bool × List Bool ↦
    exch r.1.1 r.1.2 r.2.1 r.2.2).subset ?_
  rintro g ⟨p, q, a, b, hp, hq, ha, hb, -, rfl⟩
  exact ⟨((p, q), (a, b)), ⟨⟨hp, hq⟩, ⟨ha, hb⟩⟩, rfl⟩

theorem stepSwitches_mul_self {g : brinTwoV} (hg : g ∈ stepSwitches) : g * g = 1 := by
  obtain ⟨p, q, a, b, -, -, -, -, -, rfl⟩ := hg
  exact exch_mul_self p q a b

theorem apart_of_head {x y : Bool} (h : x ≠ y) (p a : List Bool) :
    ¬ (x :: p) <+: (y :: a) ∧ ¬ (y :: a) <+: (x :: p) :=
  ⟨fun hp ↦ h (List.cons_prefix_cons.1 hp).1, fun hp ↦ h (List.cons_prefix_cons.1 hp).1.symm⟩

theorem apart_cons {x : Bool} {p a : List Bool} (h : ¬ p <+: a ∧ ¬ a <+: p) :
    ¬ (x :: p) <+: (x :: a) ∧ ¬ (x :: a) <+: (x :: p) :=
  ⟨fun hp ↦ h.1 (List.cons_prefix_cons.1 hp).2, fun hp ↦ h.2 (List.cons_prefix_cons.1 hp).2⟩

theorem disj_fst {p a : List Bool} (h : ¬ p <+: a ∧ ¬ a <+: p) (q b : List Bool) :
    Disjoint (rect p q) (rect a b) := disjoint_rect_fst q b h.1 h.2

theorem disj_snd {q b : List Bool} (h : ¬ q <+: b ∧ ¬ b <+: q) (p a : List Bool) :
    Disjoint (rect p q) (rect a b) := disjoint_rect_snd p a h.1 h.2

theorem ne_not (x : Bool) : x ≠ !x := by cases x <;> decide

variable {K : Subgroup brinTwoV}

theorem short_row (hK : stepSwitches ⊆ K) {p a q : List Bool} (hp : p.length ≤ 3)
    (ha : a.length ≤ 3) (hq : q.length ≤ 3) : exch p q a q ∈ K :=
  hK ⟨p, q, a, q, hp, hq, ha, hq, Or.inl rfl, rfl⟩

theorem short_column (hK : stepSwitches ⊆ K) {p q b : List Bool} (hp : p.length ≤ 3)
    (hq : q.length ≤ 3) (hb : b.length ≤ 3) : exch p q p b ∈ K :=
  hK ⟨p, q, p, b, hp, hq, hp, hb, Or.inr rfl, rfl⟩

/-- A word of length at least three on tape one is shortened, in all rows at once, by a short exchange
which does not lengthen a given incomparable word. -/
theorem row_shorten (hK : stepSwitches ⊆ K) {p a : List Bool} (h : ¬ p <+: a ∧ ¬ a <+: p)
    (hp : 3 ≤ p.length) : ∃ g ∈ K, ∃ p' a' : List Bool, p'.length + a'.length < p.length + a.length ∧
      ∀ q, ReplacesPrefixes g.1 p q p' q ∧ ReplacesPrefixes g.1 a q a' q := by
  match p, a, h, hp with
  | x :: y :: z :: p, [], h, _ => exact (h.2 List.nil_prefix).elim
  | x :: y :: z :: p, x' :: a, h, _ =>
    by_cases hx : x = x'
    · subst hx
      match a, h with
      | [], h => exact (h.2 (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)).elim
      | y' :: a, h =>
        by_cases hy : y = y'
        · subst hy
          have hd := disj_fst (apart_of_head (ne_not x) [y] []) [] []
          exact ⟨exch [x, y] [] [!x] [], short_row hK (by simp) (by simp) (by simp),
            (!x) :: z :: p, (!x) :: a, by simp only [List.length_cons]; omega,
            fun q ↦ ⟨(exch_left hd).append (z :: p) q, (exch_left hd).append a q⟩⟩
        · have hd := disj_fst (apart_of_head (ne_not x) [y, z] []) [] []
          refine ⟨exch [x, y, z] [] [!x] [], short_row hK (by simp) (by simp) (by simp),
            (!x) :: p, x :: y' :: a, by simp only [List.length_cons]; omega,
            fun q ↦ ⟨(exch_left hd).append p q, mapsRect_exch_of_disjoint ?_ ?_⟩⟩
          · exact disj_fst (apart_cons (apart_of_head (Ne.symm hy) a [z])) _ _
          · exact disj_fst (apart_of_head (ne_not x) _ _) _ _
    · have hd := disj_fst (apart_cons (x := x) (apart_of_head (ne_not y) [z] [])) [] []
      refine ⟨exch [x, y, z] [] [x, !y] [], short_row hK (by simp) (by simp) (by simp),
        x :: (!y) :: p, x' :: a, by simp only [List.length_cons]; omega,
        fun q ↦ ⟨(exch_left hd).append p q, mapsRect_exch_of_disjoint ?_ ?_⟩⟩
      · exact disj_fst (apart_of_head (Ne.symm hx) _ _) _ _
      · exact disj_fst (apart_of_head (Ne.symm hx) _ _) _ _

/-- The same on tape two. -/
theorem column_shorten (hK : stepSwitches ⊆ K) {q b : List Bool} (h : ¬ q <+: b ∧ ¬ b <+: q)
    (hq : 3 ≤ q.length) : ∃ g ∈ K, ∃ q' b' : List Bool, q'.length + b'.length < q.length + b.length ∧
      ∀ p, ReplacesPrefixes g.1 p q p q' ∧ ReplacesPrefixes g.1 p b p b' := by
  match q, b, h, hq with
  | x :: y :: z :: q, [], h, _ => exact (h.2 List.nil_prefix).elim
  | x :: y :: z :: q, x' :: b, h, _ =>
    by_cases hx : x = x'
    · subst hx
      match b, h with
      | [], h => exact (h.2 (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)).elim
      | y' :: b, h =>
        by_cases hy : y = y'
        · subst hy
          have hd := disj_snd (apart_of_head (ne_not x) [y] []) [] []
          exact ⟨exch [] [x, y] [] [!x], short_column hK (by simp) (by simp) (by simp),
            (!x) :: z :: q, (!x) :: b, by simp only [List.length_cons]; omega,
            fun p ↦ ⟨(exch_left hd).append p (z :: q), (exch_left hd).append p b⟩⟩
        · have hd := disj_snd (apart_of_head (ne_not x) [y, z] []) [] []
          refine ⟨exch [] [x, y, z] [] [!x], short_column hK (by simp) (by simp) (by simp),
            (!x) :: q, x :: y' :: b, by simp only [List.length_cons]; omega,
            fun p ↦ ⟨(exch_left hd).append p q, mapsRect_exch_of_disjoint ?_ ?_⟩⟩
          · exact disj_snd (apart_cons (apart_of_head (Ne.symm hy) b [z])) _ _
          · exact disj_snd (apart_of_head (ne_not x) _ _) _ _
    · have hd := disj_snd (apart_cons (x := x) (apart_of_head (ne_not y) [z] [])) [] []
      refine ⟨exch [] [x, y, z] [] [x, !y], short_column hK (by simp) (by simp) (by simp),
        x :: (!y) :: q, x' :: b, by simp only [List.length_cons]; omega,
        fun p ↦ ⟨(exch_left hd).append p q, mapsRect_exch_of_disjoint ?_ ?_⟩⟩
      · exact disj_snd (apart_of_head (Ne.symm hx) _ _) _ _
      · exact disj_snd (apart_of_head (Ne.symm hx) _ _) _ _

theorem mem_of_comparable {p q a b : List Bool} (h : ¬ Disjoint (rect p q) (rect a b)) :
    exch p q a b ∈ K := by
  rw [exch_of_not_disjoint h]
  exact K.one_mem

/-- All exchanges along rows. -/
theorem row_mem (hK : stepSwitches ⊆ K) (n : ℕ) : ∀ p a q : List Bool,
    p.length + a.length + q.length ≤ n → exch p q a q ∈ K := by
  induction n with
  | zero => exact fun p a q h ↦ short_row hK (by omega) (by omega) (by omega)
  | succ n ih =>
    intro p a q h
    by_cases hd : Disjoint (rect p q) (rect a q)
    · have hpa : ¬ p <+: a ∧ ¬ a <+: p :=
        (disjoint_rect_iff.1 hd).elim id fun h' ↦ (h'.1 (List.prefix_refl q)).elim
      match q, h, hd with
      | y :: z :: q, h, _ =>
        have hd' := disj_snd (apart_of_head (ne_not y) [z] []) [] []
        exact mem_of_conj (short_column hK (p := []) (q := [y, z]) (b := [!y]) (by simp) (by simp)
          (by simp)) ((exch_left hd').append p q) ((exch_left hd').append a q)
          (ih p a ((!y) :: q) (by simp only [List.length_cons] at h ⊢; omega))
      | [], h, _ =>
        by_cases hp : 3 ≤ p.length
        · obtain ⟨g, hg, p', a', hlt, hm⟩ := row_shorten hK hpa hp
          exact mem_of_conj hg (hm _).1 (hm _).2 (ih p' a' _ (by simp only [List.length_nil] at h ⊢; omega))
        · by_cases ha : 3 ≤ a.length
          · obtain ⟨g, hg, a', p', hlt, hm⟩ := row_shorten hK hpa.symm ha
            exact mem_of_conj hg (hm _).2 (hm _).1
              (ih p' a' _ (by simp only [List.length_nil] at h ⊢; omega))
          · exact short_row hK (by omega) (by omega) (by simp)
      | [y], h, _ =>
        by_cases hp : 3 ≤ p.length
        · obtain ⟨g, hg, p', a', hlt, hm⟩ := row_shorten hK hpa hp
          exact mem_of_conj hg (hm _).1 (hm _).2
            (ih p' a' _ (by simp only [List.length_cons, List.length_nil] at h ⊢; omega))
        · by_cases ha : 3 ≤ a.length
          · obtain ⟨g, hg, a', p', hlt, hm⟩ := row_shorten hK hpa.symm ha
            exact mem_of_conj hg (hm _).2 (hm _).1
              (ih p' a' _ (by simp only [List.length_cons, List.length_nil] at h ⊢; omega))
          · exact short_row hK (by omega) (by omega) (by simp)
    · exact mem_of_comparable hd

/-- All exchanges along columns. -/
theorem column_mem (hK : stepSwitches ⊆ K) (n : ℕ) : ∀ p q b : List Bool,
    p.length + q.length + b.length ≤ n → exch p q p b ∈ K := by
  induction n with
  | zero => exact fun p q b h ↦ short_column hK (by omega) (by omega) (by omega)
  | succ n ih =>
    intro p q b h
    by_cases hd : Disjoint (rect p q) (rect p b)
    · have hqb : ¬ q <+: b ∧ ¬ b <+: q :=
        (disjoint_rect_iff.1 hd).elim (fun h' ↦ (h'.1 (List.prefix_refl p)).elim) id
      by_cases hp2 : 2 ≤ p.length
      · match p, h, hp2 with
        | y :: z :: p, h, _ =>
          have hd' := disj_fst (apart_of_head (ne_not y) [z] []) [] []
          exact mem_of_conj (short_row hK (p := [y, z]) (a := [!y]) (q := []) (by simp) (by simp)
            (by simp)) ((exch_left hd').append p q) ((exch_left hd').append p b)
            (ih ((!y) :: p) q b (by simp only [List.length_cons] at h ⊢; omega))
      · by_cases hq : 3 ≤ q.length
        · obtain ⟨g, hg, q', b', hlt, hm⟩ := column_shorten hK hqb hq
          exact mem_of_conj hg (hm _).1 (hm _).2 (ih p q' b' (by omega))
        · by_cases hb : 3 ≤ b.length
          · obtain ⟨g, hg, b', q', hlt, hm⟩ := column_shorten hK hqb.symm hb
            exact mem_of_conj hg (hm _).2 (hm _).1 (ih p q' b' (by omega))
          · exact short_column hK (by omega) (by omega) (by omega)
    · exact mem_of_comparable hd

/-- Exchanges with incomparable words on tape one and nonempty words on tape two. -/
theorem diagonal_mem_fst (hK : stepSwitches ⊆ K) {p a : List Bool} (h : ¬ p <+: a ∧ ¬ a <+: p)
    (x y : Bool) (q b : List Bool) : exch p (x :: q) a (y :: b) ∈ K := by
  have main : ∀ (x y : Bool) (q b : List Bool), x ≠ y → exch p (x :: q) a (y :: b) ∈ K := by
    intro x y q b hxy
    have hd := disj_snd (apart_of_head hxy q b) a a
    exact mem_of_conj (column_mem hK _ a (x :: q) (y :: b) le_rfl)
      (mapsRect_exch_of_disjoint (disj_fst h _ _) (disj_fst h _ _)) (exch_right hd)
      (row_mem hK _ p a (x :: q) le_rfl)
  by_cases hxy : x = y
  · subst hxy
    have hd := disj_snd (apart_of_head (ne_not x) b []) a a
    exact mem_of_conj (column_mem hK _ a (x :: b) [!x] le_rfl)
      (mapsRect_exch_of_disjoint (disj_fst h _ _) (disj_fst h _ _)) (exch_left hd)
      (main x (!x) q [] (ne_not x))
  · exact main x y q b hxy

/-- Exchanges with incomparable words on tape two and nonempty words on tape one. -/
theorem diagonal_mem_snd (hK : stepSwitches ⊆ K) {q b : List Bool} (h : ¬ q <+: b ∧ ¬ b <+: q)
    (x y : Bool) (p a : List Bool) : exch (x :: p) q (y :: a) b ∈ K := by
  have main : ∀ (x y : Bool) (p a : List Bool), x ≠ y → exch (x :: p) q (y :: a) b ∈ K := by
    intro x y p a hxy
    have hd := disj_fst (apart_of_head hxy p a) b b
    exact mem_of_conj (row_mem hK _ (x :: p) (y :: a) b le_rfl)
      (mapsRect_exch_of_disjoint (disj_snd h _ _) (disj_snd h _ _)) (exch_right hd)
      (column_mem hK _ (x :: p) q b le_rfl)
  by_cases hxy : x = y
  · subst hxy
    have hd := disj_fst (apart_of_head (ne_not x) a []) b b
    exact mem_of_conj (row_mem hK _ (x :: a) [!x] b le_rfl)
      (mapsRect_exch_of_disjoint (disj_snd h _ _) (disj_snd h _ _)) (exch_left hd)
      (main x (!x) p [] (ne_not x))
  · exact main x y p a hxy

/-- **A subgroup which contains the short exchanges along rows and columns contains all exchanges.** -/
theorem exch_mem_of_short (hK : stepSwitches ⊆ K) (p q a b : List Bool) : exch p q a b ∈ K := by
  by_cases hd : Disjoint (rect p q) (rect a b)
  · rcases disjoint_rect_iff.1 hd with h | h
    · rw [exch_split_snd hd]
      refine K.mul_mem ?_ ?_
      · obtain ⟨x, q', hq⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil q
          (List.cons_ne_nil false []))
        obtain ⟨y, b', hb⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil b
          (List.cons_ne_nil false []))
        rw [hq, hb]
        exact diagonal_mem_fst hK h x y q' b'
      · obtain ⟨x, q', hq⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil q
          (List.cons_ne_nil true []))
        obtain ⟨y, b', hb⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil b
          (List.cons_ne_nil true []))
        rw [hq, hb]
        exact diagonal_mem_fst hK h x y q' b'
    · rw [exch_split_fst hd]
      refine K.mul_mem ?_ ?_
      · obtain ⟨x, p', hp⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil p
          (List.cons_ne_nil false []))
        obtain ⟨y, a', ha⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil a
          (List.cons_ne_nil false []))
        rw [hp, ha]
        exact diagonal_mem_snd hK h x y p' a'
      · obtain ⟨x, p', hp⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil p
          (List.cons_ne_nil true []))
        obtain ⟨y, a', ha⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil a
          (List.cons_ne_nil true []))
        rw [hp, ha]
        exact diagonal_mem_snd hK h x y p' a'
  · exact mem_of_comparable hd

end Brin2vKazhdan
