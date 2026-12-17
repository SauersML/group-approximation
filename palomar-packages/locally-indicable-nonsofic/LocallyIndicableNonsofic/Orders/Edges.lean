/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Orders.Cone

/-!
# The edges at a vertex of an HNN extension, in order

Let `HNNExtension G A B φ` be the HNN extension of `G` with one letter `t` and `t a t⁻¹ = φ a` for `a` in `A`.  The edges at the base
vertex are the pairs `(u, g)` with a sign `u` and `g` in `G`: they begin the words `g * t ^ u * …`.  Two pairs are the same edge if `u`
is the same and `g` is in the same coset of `B` or `A`.  If `A` and `B` are relatively convex in `G`, with the cones `P u`, then the
edges have an order that `G` preserves, and `turn P e e'` is the sign of the comparison of `e` and `e'`.

`turn_zero`: the sign is `0` for equal edges only.  `turn_antisymm`, `turn_congr`: it changes with the order of the two edges, and it
depends only on the edges.  `tripod`: three edges are not in a cyclic order.
-/

@[expose] public section


namespace LocallyIndicableNonsofic.Orders

open HNNExtension

noncomputable section

variable {G : Type*} [Group G] {A B : Subgroup G}

open Classical in
/-- `1` if the edge `e` comes before the edge `e'`, `-1` if it comes after it, and `0` if they are the same edge. -/
def turn (P : ℤˣ → Set G) (e e' : ℤˣ × G) : ℤ :=
  if e.1 = e'.1 then (if e.2⁻¹ * e'.2 ∈ P e.1 then 1 else if e'.2⁻¹ * e.2 ∈ P e.1 then -1 else 0) else (e.1 : ℤ)

/-- The same for edges that may be missing. -/
def turn' (P : ℤˣ → Set G) : Option (ℤˣ × G) → Option (ℤˣ × G) → ℤ
  | some e, some e' => turn P e e'
  | _, _ => 0

section turn

variable {P : ℤˣ → Set G} (hP : ∀ u, IsCone (toSubgroup A B (-u)) (P u))

theorem turn_smul (g : G) (u v : ℤˣ) (h k : G) : turn P (u, g * h) (v, g * k) = turn P (u, h) (v, k) := by
  have e : ∀ a b : G, (g * a)⁻¹ * (g * b) = a⁻¹ * b := fun a b => by group
  simp only [turn]
  rw [e, e]

include hP

theorem turn_zero {e e' : ℤˣ × G} : turn P e e' = 0 ↔ e.1 = e'.1 ∧ e.2⁻¹ * e'.2 ∈ toSubgroup A B (-e.1) := by
  have hu : (e.1 : ℤ) ≠ 0 := Units.ne_zero _
  unfold turn
  split_ifs with h1 h2 h3
  · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h.2 ((hP _).not_mem h2)⟩
  · refine ⟨fun h => absurd h (by decide), fun h => absurd ?_ ((hP _).not_mem h3)⟩
    have h4 := Subgroup.inv_mem _ h.2
    rwa [mul_inv_rev, inv_inv] at h4
  · refine ⟨fun _ => ⟨h1, ?_⟩, fun _ => rfl⟩
    by_contra h4
    rcases (hP e.1).total _ h4 with h5 | h5
    · exact h2 h5
    · rw [mul_inv_rev, inv_inv] at h5
      exact h3 h5
  · exact ⟨fun h => absurd h hu, fun h => absurd h.1 h1⟩

theorem turn_antisymm (e e' : ℤˣ × G) : turn P e e' = -turn P e' e := by
  by_cases h1 : e.1 = e'.1
  · unfold turn
    rw [ite_eq_left h1, ite_eq_left h1.symm, ← h1]
    by_cases h2 : e.2⁻¹ * e'.2 ∈ P e.1
    · have h3 : e'.2⁻¹ * e.2 ∉ P e.1 := by
        have h4 := (hP e.1).inv_not_mem h2
        rwa [mul_inv_rev, inv_inv] at h4
      rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h2, neg_neg]
    · rw [ite_eq_right h2, ite_eq_right h2]
      split_ifs
      · rfl
      · rfl
  · unfold turn
    rw [ite_eq_right h1, ite_eq_right fun h => h1 h.symm, Int.units_ne_iff_eq_neg.1 h1, Units.val_neg]

omit hP in
theorem turn_one {e e' : ℤˣ × G} :
    turn P e e' = 1 ↔ (e.1 = e'.1 ∧ e.2⁻¹ * e'.2 ∈ P e.1) ∨ (e.1 ≠ e'.1 ∧ e.1 = 1) := by
  unfold turn
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl ⟨h1, h2⟩, fun _ => rfl⟩
  · refine ⟨fun h => absurd h (by decide), ?_⟩
    rintro (h | h)
    · exact absurd h.2 h2
    · exact absurd h1 h.1
  · refine ⟨fun h => absurd h (by decide), ?_⟩
    rintro (h | h)
    · exact absurd h.2 h2
    · exact absurd h1 h.1
  · refine ⟨fun h => Or.inr ⟨h1, Units.ext h⟩, ?_⟩
    rintro (h | h)
    · exact absurd h.1 h1
    · rw [h.2]; rfl

omit hP in
theorem turn_range (e e' : ℤˣ × G) : turn P e e' = 1 ∨ turn P e e' = 0 ∨ turn P e e' = -1 := by
  unfold turn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · rcases Int.units_eq_one_or e.1 with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inr rfl)

theorem turn_trans {a b c : ℤˣ × G} (h1 : turn P a b = 1) (h2 : turn P b c = 1) : turn P a c = 1 := by
  rw [turn_one] at h1 h2 ⊢
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · left
    refine ⟨h1.trans h2, ?_⟩
    rw [← h1] at h2'
    have h3 := (hP a.1).mul h1' h2'
    rwa [mul_assoc, mul_inv_cancel_left] at h3
  · exact Or.inr ⟨fun h => h2 (h1.symm.trans h), h1.trans h2'⟩
  · exact Or.inr ⟨fun h => h1 (h.trans h2.symm), h1'⟩
  · exact absurd (h1'.trans h2'.symm) h1

/-- The comparison depends only on the edge. -/
theorem turn_congr {b c : ℤˣ × G} (h : turn P b c = 0) (a : ℤˣ × G) : turn P a b = turn P a c := by
  have right : ∀ {b c : ℤˣ × G}, turn P b c = 0 → turn P a b = 1 → turn P a c = 1 := by
    intro b c h h1
    rw [turn_zero hP] at h
    rw [turn_one] at h1 ⊢
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · left
      refine ⟨h1.trans h.1, ?_⟩
      have h2 := h.2
      rw [← h1] at h2
      have h3 := (hP a.1).right h1' h2
      rwa [mul_assoc, mul_inv_cancel_left] at h3
    · exact Or.inr ⟨fun e => h1 (e.trans h.1.symm), h1'⟩
  have left : ∀ {b c : ℤˣ × G}, turn P b c = 0 → turn P b a = 1 → turn P c a = 1 := by
    intro b c h h1
    have h0 : turn P c b = 0 := by rw [turn_antisymm hP, h, neg_zero]
    rw [turn_zero hP] at h0
    rw [turn_one] at h1 ⊢
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · left
      refine ⟨h0.1.trans h1, ?_⟩
      rw [← h0.1] at h1'
      have h3 := (hP c.1).left h0.2 h1'
      rwa [mul_assoc, mul_inv_cancel_left] at h3
    · exact Or.inr ⟨fun e => h1 (h0.1.symm.trans e), h0.1.trans h1'⟩
  have h0 : turn P c b = 0 := by rw [turn_antisymm hP, h, neg_zero]
  have r1 := @right b c h
  have r2 := @right c b h0
  have l1 := @left b c h
  have l2 := @left c b h0
  have a1 := turn_antisymm hP a b
  have a2 := turn_antisymm hP a c
  have b1 := turn_range (P := P) a b
  have b2 := turn_range (P := P) a c
  omega

/-- Three edges have no cyclic order. -/
theorem tripod (a b c : ℤˣ × G) : |turn P a b - turn P c b + turn P c a| ≤ 1 := by
  have t1 := @turn_trans _ _ _ _ _ hP a b c
  have t2 := @turn_trans _ _ _ _ _ hP c b a
  have t3 := @turn_trans _ _ _ _ _ hP b c a
  have t4 := @turn_trans _ _ _ _ _ hP b a c
  have t5 := @turn_trans _ _ _ _ _ hP c a b
  have t6 := @turn_trans _ _ _ _ _ hP a c b
  have a1 := turn_antisymm hP a b
  have a2 := turn_antisymm hP b c
  have a3 := turn_antisymm hP a c
  have c1 : turn P a b = 0 → turn P c a = turn P c b := fun h => turn_congr hP h c
  have c2 : turn P b c = 0 → turn P a b = turn P a c := fun h => turn_congr hP h a
  have c3 : turn P c a = 0 → turn P b c = turn P b a := fun h => turn_congr hP h b
  have b1 := turn_range (P := P) a b
  have b2 := turn_range (P := P) b c
  have b3 := turn_range (P := P) a c
  rw [abs_le]
  omega

theorem turn'_antisymm (e e' : Option (ℤˣ × G)) : turn' P e e' = -turn' P e' e := by
  cases e <;> cases e'
  · rfl
  · rfl
  · rfl
  · exact turn_antisymm hP _ _

omit hP in
theorem abs_turn' (e e' : Option (ℤˣ × G)) : |turn' P e e'| ≤ 1 := by
  cases e with
  | none => simp [turn']
  | some e => cases e' with
    | none => simp [turn']
    | some e' =>
      show |turn P e e'| ≤ 1
      rw [abs_le]
      have := turn_range (P := P) e e'
      omega

theorem tripod' (a b : Option (ℤˣ × G)) (c : ℤˣ × G) :
    |turn' P a b - turn' P (some c) b + turn' P (some c) a| ≤ 1 := by
  cases a with
  | none =>
    have h := abs_turn' (P := P) (some c) b
    have e1 : turn' P none b = 0 := by cases b <;> rfl
    have e2 : turn' P (some c) none = 0 := rfl
    rw [e1, e2, zero_sub, add_zero, abs_neg]
    exact h
  | some a => cases b with
    | none =>
      have h := abs_turn' (P := P) (some c) (some a)
      have e1 : turn' P (some a) none = 0 := rfl
      have e2 : turn' P (some c) none = 0 := rfl
      rw [e1, e2, sub_zero, zero_add]
      exact h
    | some b => exact tripod hP a b c

end turn

end

end LocallyIndicableNonsofic.Orders
