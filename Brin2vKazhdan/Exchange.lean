/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Exchange.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Rect

/-!
# Exchanges of two disjoint rectangles

`exch p q a b : brinTwoV` exchanges `rect p q` with `rect a b` by prefix replacement and fixes every other
point.  When the two rectangles are not disjoint it is defined to be `1`, so that it can be written without
a proof argument.  In particular `exch p q p q = 1`, and `exch p q a b` is always an involution.

* `exch_left`, `exch_right`, `exch_of_not`: its action;
* `exch_mul_self`, `exch_comm`, `exch_ne_one`;
* `mapsRect_exch_of_disjoint`: it fixes every rectangle disjoint from both;
* `eq_exch`: it is determined by its action;
* `exch_conj`: conjugation by an element acting on both rectangles by prefix replacement.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

noncomputable section

open Classical in
/-- The map exchanging two rectangles by prefix replacement and fixing every other point. -/
def exchFun (p q a b : List Bool) (x : Square) : Square :=
  if x ∈ rect p q then (prepend a (dropN p.length x.1), prepend b (dropN q.length x.2))
  else if x ∈ rect a b then (prepend p (dropN a.length x.1), prepend q (dropN b.length x.2))
  else x

theorem exchFun_left (p q a b : List Bool) (u v : Tape) :
    exchFun p q a b (prepend p u, prepend q v) = (prepend a u, prepend b v) := by
  rw [exchFun, ite_eq_left (prepend_mem_rect p q u v), dropN_prepend, dropN_prepend]

theorem exchFun_right {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) (u v : Tape) :
    exchFun p q a b (prepend a u, prepend b v) = (prepend p u, prepend q v) := by
  rw [exchFun, ite_eq_right (Set.disjoint_right.1 h (prepend_mem_rect a b u v)),
    ite_eq_left (prepend_mem_rect a b u v), dropN_prepend, dropN_prepend]

theorem exchFun_of_not {p q a b : List Bool} {x : Square} (h1 : x ∉ rect p q)
    (h2 : x ∉ rect a b) : exchFun p q a b x = x := by
  rw [exchFun, ite_eq_right h1, ite_eq_right h2]

theorem exchFun_involutive {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b))
    (x : Square) : exchFun p q a b (exchFun p q a b x) = x := by
  by_cases h1 : x ∈ rect p q
  · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 h1
    rw [exchFun_left, exchFun_right h]
  · by_cases h2 : x ∈ rect a b
    · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 h2
      rw [exchFun_right h, exchFun_left]
    · rw [exchFun_of_not h1 h2, exchFun_of_not h1 h2]

/-- The exchange of two disjoint rectangles as a permutation of the square. -/
def exchPerm (p q a b : List Bool) (h : Disjoint (rect p q) (rect a b)) : Equiv.Perm Square where
  toFun := exchFun p q a b
  invFun := exchFun p q a b
  left_inv := exchFun_involutive h
  right_inv := exchFun_involutive h

theorem exchPerm_mem {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    exchPerm p q a b h ∈ brinTwoV := by
  refine mem_brinTwoV_of_local fun x ↦ ?_
  by_cases h1 : x ∈ rect p q
  · exact ⟨p, q, a, b, h1, fun u v ↦ exchFun_left p q a b u v⟩
  · by_cases h2 : x ∈ rect a b
    · exact ⟨a, b, p, q, h2, fun u v ↦ exchFun_right h u v⟩
    · obtain ⟨c, d, u, v, hc, hd, rfl⟩ := exists_split (p.length + q.length + a.length + b.length)
        (p.length + q.length + a.length + b.length) x
      refine ⟨c, d, c, d, prepend_mem_rect c d u v, fun s t ↦ ?_⟩
      have hu := prepend_mem_rect c d u v
      have hs := prepend_mem_rect c d s t
      exact exchFun_of_not
        (fun h3 ↦ h1 (mem_rect_of_mem hs hu (by omega) (by omega) h3))
        (fun h3 ↦ h2 (mem_rect_of_mem hs hu (by omega) (by omega) h3))

open Classical in
/-- **The exchange** of `rect p q` with `rect a b`, an element of `2V`; it is `1` when the two rectangles
are not disjoint. -/
def exch (p q a b : List Bool) : brinTwoV :=
  if h : Disjoint (rect p q) (rect a b) then ⟨exchPerm p q a b h, exchPerm_mem h⟩ else 1

theorem exch_apply {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) (x : Square) :
    (exch p q a b).1 x = exchFun p q a b x := by
  rw [exch, dite_eq_left h]
  rfl

theorem exch_of_not_disjoint {p q a b : List Bool} (h : ¬ Disjoint (rect p q) (rect a b)) :
    exch p q a b = 1 := by
  rw [exch, dite_eq_right h]

theorem exch_left {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    ReplacesPrefixes (exch p q a b).1 p q a b :=
  fun u v ↦ (exch_apply h _).trans (exchFun_left p q a b u v)

theorem exch_right {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    ReplacesPrefixes (exch p q a b).1 a b p q :=
  fun u v ↦ (exch_apply h _).trans (exchFun_right h u v)

theorem exch_of_not {p q a b : List Bool} {x : Square} (h1 : x ∉ rect p q) (h2 : x ∉ rect a b) :
    (exch p q a b).1 x = x := by
  by_cases h : Disjoint (rect p q) (rect a b)
  · rw [exch_apply h, exchFun_of_not h1 h2]
  · rw [exch_of_not_disjoint h]
    rfl

theorem supportedIn_exch (p q a b : List Bool) :
    SupportedIn (exch p q a b).1 (rect p q ∪ rect a b) :=
  fun _ hx ↦ exch_of_not (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h))

theorem mapsRect_exch_of_disjoint {p q a b c d : List Bool} (h1 : Disjoint (rect c d) (rect p q))
    (h2 : Disjoint (rect c d) (rect a b)) : ReplacesPrefixes (exch p q a b).1 c d c d :=
  fun u v ↦ exch_of_not (Set.disjoint_left.1 h1 (prepend_mem_rect c d u v))
    (Set.disjoint_left.1 h2 (prepend_mem_rect c d u v))

/-- An exchange is an involution. -/
theorem exch_mul_self (p q a b : List Bool) : exch p q a b * exch p q a b = 1 := by
  by_cases h : Disjoint (rect p q) (rect a b)
  · refine twoV_ext fun u v ↦ ?_
    show (exch p q a b).1 ((exch p q a b).1 (u, v)) = (u, v)
    rw [exch_apply h, exch_apply h, exchFun_involutive h]
  · rw [exch_of_not_disjoint h, mul_one]

theorem exch_inv (p q a b : List Bool) : (exch p q a b)⁻¹ = exch p q a b :=
  inv_eq_of_mul_eq_one_left (exch_mul_self p q a b)

/-- An exchange is determined by its action on and off its two rectangles. -/
theorem eq_exch {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) {g : brinTwoV}
    (h1 : ReplacesPrefixes g.1 p q a b) (h2 : ReplacesPrefixes g.1 a b p q)
    (h3 : ∀ x, x ∉ rect p q → x ∉ rect a b → g.1 x = x) : g = exch p q a b := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hx1 : x ∈ rect p q
  · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hx1
    rw [h1 u v, exch_left h u v]
  · by_cases hx2 : x ∈ rect a b
    · obtain ⟨u, v, rfl⟩ := mem_rect_iff.1 hx2
      rw [h2 u v, exch_right h u v]
    · rw [h3 x hx1 hx2, exch_of_not hx1 hx2]

theorem exch_comm (p q a b : List Bool) : exch p q a b = exch a b p q := by
  by_cases h : Disjoint (rect p q) (rect a b)
  · exact eq_exch h.symm (exch_right h) (exch_left h) fun x h1 h2 ↦ exch_of_not h2 h1
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h h'.symm]

theorem exch_ne_one {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    exch p q a b ≠ 1 := by
  intro h1
  have h2 : ReplacesPrefixes (exch p q a b).1 p q p q := by
    rw [h1]
    exact mapsRect_one p q
  obtain ⟨h3, h4⟩ := (exch_left h).unique h2
  rw [h3, h4] at h
  exact Set.disjoint_left.1 h (prepend_mem_rect p q (fun _ ↦ false) fun _ ↦ false)
    (prepend_mem_rect p q (fun _ ↦ false) fun _ ↦ false)

/-- Conjugating an exchange by an element which acts on both rectangles by prefix replacement. -/
theorem exch_conj {g : brinTwoV} {p q a b p' q' a' b' : List Bool}
    (h1 : ReplacesPrefixes g.1 p q p' q') (h2 : ReplacesPrefixes g.1 a b a' b') :
    g * exch p q a b * g⁻¹ = exch p' q' a' b' := by
  have hiff : Disjoint (rect p' q') (rect a' b') ↔ Disjoint (rect p q) (rect a b) := by
    rw [← h1.image_rect, ← h2.image_rect]
    exact Set.disjoint_image_iff g.1.injective
  by_cases h : Disjoint (rect p q) (rect a b)
  · refine eq_exch (hiff.2 h) ((h1.inv.comp (exch_left h)).comp h2)
      ((h2.inv.comp (exch_right h)).comp h1) fun x hx1 hx2 ↦ ?_
    have h3 : g.1 (g.1⁻¹ x) = x := g.1.apply_symm_apply x
    have h4 : g.1⁻¹ x ∉ rect p q := fun h5 ↦ hx1 (h3 ▸ h1.apply_mem h5)
    have h5 : g.1⁻¹ x ∉ rect a b := fun h5 ↦ hx2 (h3 ▸ h2.apply_mem h5)
    show g.1 ((exch p q a b).1 (g.1⁻¹ x)) = x
    rw [exch_of_not h4 h5, h3]
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h (hiff.1 h'), mul_one, mul_inv_cancel]

end

end Brin2vKazhdan
