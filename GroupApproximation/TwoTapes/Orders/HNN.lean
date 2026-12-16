import GroupApproximation.TwoTapes.Orders.Cone
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HNN extensions over relatively convex subgroups

Let `HNNExtension G A B φ` be the HNN extension of `G` with one letter `t` and `t a t⁻¹ = φ a` for `a` in `A`.

**Theorem** (`relConvex_range_of`).  If `A` and `B` are relatively convex in `G`, then `G` is relatively convex in the HNN extension.
So the HNN extension is left-orderable, if `G` is (`leftOrderable_hnn`).

This is due to Antolín, Dicks and Šunić, for groups acting on trees.  The proof here is theirs, on words and without a tree.
The edges at the base vertex are the pairs `(u, g)`: they begin the words `g * t ^ u * …`.  Two pairs are the same edge if `u` is the
same and `g` is in the same coset.  The orders on the cosets of `A` and `B` give an order on the edges, with the sign `turn`.
A reduced word gets a number: each letter `t ^ u` counts `u`, and at each vertex in between the edge by which the word arrives is
compared with the edge by which it leaves.  `Way x e z` says that `x` has a reduced word with the first edge `e` and the number `z`.
The numbers of `x`, `y` and `x⁻¹ * y` fit up to an error of `1` (`Way.near`), and they are odd outside `G`.  So the elements with a
positive number are a cone.
-/

namespace GroupApproximation.TwoTapes.Orders

open HNNExtension

noncomputable section

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-! ### The order on the edges -/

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
    rw [if_pos h1, if_pos h1.symm, ← h1]
    by_cases h2 : e.2⁻¹ * e'.2 ∈ P e.1
    · have h3 : e'.2⁻¹ * e.2 ∉ P e.1 := by
        have h4 := (hP e.1).inv_not_mem h2
        rwa [mul_inv_rev, inv_inv] at h4
      rw [if_pos h2, if_neg h3, if_pos h2, neg_neg]
    · rw [if_neg h2, if_neg h2]
      split_ifs
      · rfl
      · rfl
  · unfold turn
    rw [if_neg h1, if_neg fun h => h1 h.symm, Int.units_ne_iff_eq_neg.1 h1, Units.val_neg]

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

/-! ### Words -/

/-- An element of `G` acts on the edges. -/
def move (g : G) (e : Option (ℤˣ × G)) : Option (ℤˣ × G) := e.map fun p => (p.1, g * p.2)

variable (φ) in
/-- `x` has a reduced word with the first edge `e` and the number `z`. -/
inductive Way (P : ℤˣ → Set G) : HNNExtension G A B φ → Option (ℤˣ × G) → ℤ → Prop
  | base (g : G) : Way P (of g) none 0
  | step (g : G) (u : ℤˣ) {x : HNNExtension G A B φ} {e : Option (ℤˣ × G)} {z : ℤ} (hx : Way P x e z)
      (h : ∀ p, e = some p → turn P (-u, 1) p ≠ 0) :
      Way P (of g * (t ^ (u : ℤ) * x)) (some (u, g)) (u + turn' P (some (-u, 1)) e + z)

/-- The letter `t ^ u` carries one edge group to the other. -/
theorem exists_carry (u : ℤˣ) {k : G} (hk : k ∈ toSubgroup A B u) : ∃ k' ∈ toSubgroup A B (-u),
    (t ^ (u : ℤ) * of k : HNNExtension G A B φ) = of k' * t ^ (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨φ ⟨k, hk⟩, (φ ⟨k, hk⟩).2, ?_⟩
    rw [Units.val_one, zpow_one]
    exact t_mul_of ⟨k, hk⟩
  · have e : toSubgroup A B (-(-1 : ℤˣ)) = A := by rw [neg_neg]; rfl
    refine ⟨φ.symm ⟨k, hk⟩, by rw [e]; exact (φ.symm ⟨k, hk⟩).2, ?_⟩
    rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    exact inv_t_mul_of ⟨k, hk⟩

namespace Way

variable {P : ℤˣ → Set G} {x y : HNNExtension G A B φ} {e e' : Option (ℤˣ × G)} {z z' : ℤ}

/-- The two kinds of words. -/
theorem split (h : Way φ P x e z) : (e = none ∧ z = 0 ∧ ∃ g, x = of g) ∨
    ∃ (g : G) (u : ℤˣ) (y : HNNExtension G A B φ) (e₁ : Option (ℤˣ × G)) (z₁ : ℤ), Way φ P y e₁ z₁ ∧
      (∀ p, e₁ = some p → turn P (-u, 1) p ≠ 0) ∧ x = of g * (t ^ (u : ℤ) * y) ∧ e = some (u, g) ∧
      z = u + turn' P (some (-u, 1)) e₁ + z₁ := by
  cases h with
  | base g => exact Or.inl ⟨rfl, rfl, g, rfl⟩
  | step g u hx h => exact Or.inr ⟨g, u, _, _, _, hx, h, rfl, rfl, rfl⟩

theorem smul (h : Way φ P x e z) (g : G) : Way φ P (of g * x) (move g e) z := by
  cases h with
  | base g' => rw [← map_mul]; exact .base _
  | step g' u hx h => rw [← mul_assoc, ← map_mul]; exact .step (g * g') u hx h

theorem mul_of (h : Way φ P x e z) (g : G) : Way φ P (x * of g) e z := by
  induction h with
  | base g' => rw [← map_mul]; exact .base _
  | step g' u _ h ih => rw [mul_assoc, mul_assoc]; exact .step g' u ih h

section cone

variable (hP : ∀ u, IsCone (toSubgroup A B (-u)) (P u))

include hP

/-- Multiplying by a letter gives a word again: the letter is added, or it cancels. -/
theorem exists_letter (h : Way φ P x e z) (u : ℤˣ) : ∃ e' z', Way φ P (t ^ (u : ℤ) * x) e' z' := by
  by_cases hc : ∀ p, e = some p → turn P (-u, 1) p ≠ 0
  · have h1 := Way.step 1 u h hc
    rw [map_one, one_mul] at h1
    exact ⟨_, _, h1⟩
  · push Not at hc
    obtain ⟨p, hp, h0⟩ := hc
    rcases h.split with ⟨h1, _⟩ | ⟨g, v, y, e₁, z₁, hy, _, rfl, he, _⟩
    · rw [h1] at hp; cases hp
    · rw [hp] at he
      cases he
      rw [turn_zero hP] at h0
      obtain ⟨h1, h2⟩ := h0
      have h3 : -u = v := h1
      have h4 : g ∈ toSubgroup A B u := by
        have h5 : (1 : G)⁻¹ * g ∈ toSubgroup A B (-(-u)) := h2
        rwa [neg_neg, inv_one, one_mul] at h5
      obtain ⟨k, _, hk⟩ := exists_carry (φ := φ) u h4
      have h5 : (t ^ (u : ℤ) * (of g * (t ^ (v : ℤ) * y)) : HNNExtension G A B φ) = of k * y := by
        rw [← mul_assoc, hk, ← h3, Units.val_neg, zpow_neg, mul_assoc, mul_inv_cancel_left]
      rw [h5]
      exact ⟨_, _, hy.smul k⟩

theorem exists_way (x : HNNExtension G A B φ) : ∃ e z, Way φ P x e z := by
  have key : ∀ x y : HNNExtension G A B φ, (∃ e z, Way φ P y e z) ↔ ∃ e z, Way φ P (x * y) e z := by
    intro x
    induction x using HNNExtension.induction_on with
    | of g =>
      intro y
      constructor
      · rintro ⟨e, z, h⟩
        exact ⟨_, _, h.smul g⟩
      · rintro ⟨e, z, h⟩
        have h1 := h.smul g⁻¹
        rw [map_inv, inv_mul_cancel_left] at h1
        exact ⟨_, _, h1⟩
    | t =>
      intro y
      constructor
      · rintro ⟨e, z, h⟩
        have h1 := h.exists_letter hP 1
        rwa [Units.val_one, zpow_one] at h1
      · rintro ⟨e, z, h⟩
        have h1 := h.exists_letter hP (-1)
        rwa [Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_mul_cancel_left] at h1
    | mul a b ha hb =>
      intro y
      rw [mul_assoc]
      exact (hb y).trans (ha (b * y))
    | inv a ha =>
      intro y
      have h1 := ha (a⁻¹ * y)
      rw [mul_inv_cancel_left] at h1
      exact h1.symm
  have h1 := (key x 1).1 ⟨none, 0, by rw [← map_one (of (φ := φ))]; exact .base 1⟩
  rwa [mul_one] at h1

/-- The word as a reduced word in the sense of Mathlib. -/
theorem exists_reduced (h : Way φ P x e z) : ∃ w : NormalWord.ReducedWord G A B, w.prod φ = x ∧
    (e = none → w.toList = []) ∧ ∀ p, e = some p → w.head = p.2 ∧ ∃ g l, w.toList = (p.1, g) :: l := by
  induction h with
  | base g =>
    refine ⟨⟨g, [], List.isChain_nil⟩, ?_, fun _ => rfl, fun p hp => by cases hp⟩
    simp [NormalWord.ReducedWord.prod]
  | @step g u x e z _ h ih =>
    obtain ⟨w, rfl, hnone, hsome⟩ := ih
    refine ⟨⟨g, (u, w.head) :: w.toList, List.isChain_cons.2 ⟨?_, w.chain⟩⟩, ?_, (fun h => by cases h), ?_⟩
    · rintro ⟨v, g'⟩ hv hmem
      cases e with
      | none => rw [hnone rfl] at hv; simp at hv
      | some p =>
        obtain ⟨h1, g'', l, h2⟩ := hsome p rfl
        rw [h2] at hv
        have h3 : p.1 = v := by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hv
          exact hv.1
        by_contra h4
        refine h p rfl ((turn_zero hP).2 ⟨?_, ?_⟩)
        · have h5 : u ≠ p.1 := fun e => h4 (e.trans h3)
          show -u = p.1
          rw [Int.units_ne_iff_eq_neg.1 h5, neg_neg]
        · show (1 : G)⁻¹ * p.2 ∈ toSubgroup A B (-(-u))
          rw [neg_neg, inv_one, one_mul, ← h1]
          exact hmem
    · simp [NormalWord.ReducedWord.prod, mul_assoc]
    · intro p hp
      cases hp
      exact ⟨rfl, _, _, rfl⟩

/-- Britton's lemma: a word with letters does not lie in `G`. -/
theorem not_of (h : Way φ P x e z) (hx : x ∈ (of : G →* HNNExtension G A B φ).range) : e = none := by
  obtain ⟨w, hw, _, h2⟩ := h.exists_reduced hP
  have h3 := ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rw [hw]; exact hx)
  cases e with
  | none => rfl
  | some p =>
    obtain ⟨_, g, l, h4⟩ := h2 p rfl
    rw [h3] at h4
    cases h4

omit hP in
/-- The number of a word with letters is odd. -/
theorem odd (h : Way φ P x e z) : (e = none → z = 0) ∧ (e ≠ none → z % 2 = 1) := by
  induction h with
  | base g => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | @step g u x e z _ h ih =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hu : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
      rcases Int.units_eq_one_or u with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    cases e with
    | none =>
      have h1 := ih.1 rfl
      have h2 : turn' P (some (-u, 1)) none = 0 := rfl
      omega
    | some p =>
      have h1 := ih.2 (by simp)
      have h2 : turn' P (some (-u, 1)) (some p) = turn P (-u, 1) p := rfl
      have h3 := h p rfl
      have h4 := turn_range (P := P) (-u, 1) p
      omega

omit hP in
theorem turn'_move (g : G) (p : ℤˣ × G) (e : Option (ℤˣ × G)) :
    turn' P (some (p.1, g * p.2)) (move g e) = turn' P (some p) e := by
  cases e with
  | none => rfl
  | some q => exact turn_smul g p.1 q.1 p.2 q.2

/-- **Two words with different first edges**: the number of `x⁻¹ * y`. -/
theorem far (h : Way φ P x e z) : ∀ {y : HNNExtension G A B φ} {e' : Option (ℤˣ × G)} {z' : ℤ}, Way φ P y e' z' →
    (∀ p q, e = some p → e' = some q → turn P p q ≠ 0) → ∃ e'', Way φ P (x⁻¹ * y) e'' (z' - z + turn' P e e') := by
  induction h with
  | base g =>
    intro y e' z' hy _
    have h1 := hy.smul g⁻¹
    have h2 : turn' P none e' = 0 := by cases e' <;> rfl
    rw [map_inv] at h1
    rw [h2, sub_zero, add_zero]
    exact ⟨_, h1⟩
  | @step g u x e z _ h ih =>
    intro y e' z' hy hne
    have h1 := hy.smul g⁻¹
    have e0 : turn' P (some (-(-u), 1)) (move g⁻¹ e') = turn' P (some (u, g)) e' := by
      have h2 := turn'_move (P := P) g⁻¹ (u, g) e'
      rw [← h2, neg_neg]
      show turn' P (some (u, 1)) _ = turn' P (some (u, g⁻¹ * g)) _
      rw [inv_mul_cancel]
    have h2 : ∀ p, move g⁻¹ e' = some p → turn P (-(-u), 1) p ≠ 0 := by
      intro p hp
      cases e' with
      | none => cases hp
      | some q =>
        have h3 := hne (u, g) q rfl rfl
        rw [hp] at e0
        intro h4
        exact h3 (e0.symm.trans h4)
    obtain ⟨e'', h3⟩ := ih (Way.step 1 (-u) h1 h2) (by
      intro p q hp hq
      cases hq
      have h4 := h p hp
      intro h5
      exact h4 (by rw [turn_antisymm hP, h5, neg_zero]))
    refine ⟨e'', ?_⟩
    have e1 : ((of g * (t ^ (u : ℤ) * x))⁻¹ * y : HNNExtension G A B φ)
        = x⁻¹ * (of 1 * (t ^ ((-u : ℤˣ) : ℤ) * (of g⁻¹ * y))) := by
      rw [map_one, one_mul, Units.val_neg, zpow_neg, map_inv, mul_inv_rev, mul_inv_rev]
      simp only [mul_assoc]
    have e2 : z' - (u + turn' P (some (-u, 1)) e + z) + turn' P (some (u, g)) e'
        = ((-u : ℤˣ) : ℤ) + turn' P (some (-(-u), 1)) (move g⁻¹ e') + z' - z + turn' P e (some (-u, 1)) := by
      rw [e0, turn'_antisymm hP e, Units.val_neg]
      ring
    rw [e1, e2]
    exact h3

/-- **Any two words**: the number of `x⁻¹ * y` is the difference, up to an error of `1`. -/
theorem near (h : Way φ P x e z) : ∀ {y : HNNExtension G A B φ} {e' : Option (ℤˣ × G)} {z' : ℤ}, Way φ P y e' z' →
    ∃ e'' z'', Way φ P (x⁻¹ * y) e'' z'' ∧ |z'' - (z' - z)| ≤ 1 := by
  have easy : ∀ {x y : HNNExtension G A B φ} {e e' : Option (ℤˣ × G)} {z z' : ℤ}, Way φ P x e z → Way φ P y e' z' →
      (∀ p q, e = some p → e' = some q → turn P p q ≠ 0) → ∃ e'' z'', Way φ P (x⁻¹ * y) e'' z'' ∧
        |z'' - (z' - z)| ≤ 1 := by
    intro x y e e' z z' hx hy hne
    obtain ⟨e'', h1⟩ := hx.far hP hy hne
    refine ⟨e'', _, h1, ?_⟩
    rw [add_sub_cancel_left]
    exact abs_turn' e e'
  induction h with
  | base g => exact fun hy => easy (.base g) hy fun p q hp => by cases hp
  | @step g u x e z hx h ih =>
    intro y e' z' hy
    by_cases hs : ∀ p q, some (u, g) = some p → e' = some q → turn P p q ≠ 0
    · exact easy (.step g u hx h) hy hs
    · push Not at hs
      obtain ⟨p, q, hp, hq, h0⟩ := hs
      cases hp
      rcases hy.split with ⟨h1, _⟩ | ⟨g', v, y₁, e₂, z₂, hy₁, h₂, rfl, he, rfl⟩
      · rw [h1] at hq; cases hq
      · rw [hq] at he
        cases he
        rw [turn_zero hP] at h0
        obtain ⟨h1, h2⟩ := h0
        have h3 : u = v := h1
        subst h3
        obtain ⟨k, hk, hk'⟩ := exists_carry (φ := φ) (-u) (show g⁻¹ * g' ∈ toSubgroup A B (-u) from h2)
        have e1 : ((of g * (t ^ (u : ℤ) * x))⁻¹ * (of g' * (t ^ (u : ℤ) * y₁)) : HNNExtension G A B φ)
            = x⁻¹ * (of k * y₁) := by
          have e2 : ((of g')⁻¹ * of g * t ^ (u : ℤ) : HNNExtension G A B φ) = t ^ (u : ℤ) * (of k)⁻¹ := by
            have h3 := congrArg (fun a : HNNExtension G A B φ => a⁻¹) hk'
            simp only [mul_inv_rev, map_mul, map_inv, inv_inv, Units.val_neg, zpow_neg] at h3
            exact h3
          have e3 : (of g : HNNExtension G A B φ)⁻¹ * of g' = t ^ (u : ℤ) * of k * (t ^ (u : ℤ))⁻¹ := by
            have h3 := congrArg (fun a : HNNExtension G A B φ => a⁻¹) e2
            simp only [mul_inv_rev, inv_inv] at h3
            rw [mul_assoc, ← h3, mul_inv_cancel_left]
          rw [mul_inv_rev, mul_inv_rev]
          calc x⁻¹ * (t ^ (u : ℤ))⁻¹ * (of g)⁻¹ * (of g' * (t ^ (u : ℤ) * y₁))
              = x⁻¹ * (t ^ (u : ℤ))⁻¹ * ((of g)⁻¹ * of g') * (t ^ (u : ℤ) * y₁) := by simp only [mul_assoc]
            _ = x⁻¹ * (of k * y₁) := by
              rw [e3]
              simp only [mul_assoc, inv_mul_cancel_left]
        have hy₂ := hy₁.smul k
        have e4 : turn' P (some (-u, 1)) (move k e₂) = turn' P (some (-u, 1)) e₂ := by
          have h3 := turn'_move (P := P) k (-u, 1) e₂
          rw [← h3]
          cases e₂ with
          | none => rfl
          | some q =>
            show turn P (-u, 1) (q.1, k * q.2) = turn P (-u, k * 1) (q.1, k * q.2)
            have h4 : turn P (-u, 1) (-u, k * 1) = 0 := (turn_zero hP).2 ⟨rfl, by
              show (1 : G)⁻¹ * (k * 1) ∈ toSubgroup A B (-(-u))
              rw [inv_one, one_mul, mul_one]; exact hk⟩
            rw [turn_antisymm hP, turn_antisymm hP (-u, k * 1), turn_congr hP h4]
        rw [e1]
        by_cases hs : ∀ p q, e = some p → move k e₂ = some q → turn P p q ≠ 0
        · obtain ⟨e'', h5⟩ := hx.far hP hy₂ hs
          refine ⟨e'', _, h5, ?_⟩
          have h6 := tripod' hP e (move k e₂) (-u, 1)
          rw [e4] at h6
          have e5 : z₂ - z + turn' P e (move k e₂) - (u + turn' P (some (-u, 1)) e₂ + z₂
              - (u + turn' P (some (-u, 1)) e + z)) = turn' P e (move k e₂) - turn' P (some (-u, 1)) e₂
              + turn' P (some (-u, 1)) e := by ring
          rw [e5]
          exact h6
        · push Not at hs
          obtain ⟨p, q, hp, hq, h7⟩ := hs
          obtain ⟨e'', z'', h5, h6⟩ := ih hy₂
          refine ⟨e'', z'', h5, ?_⟩
          have e6 : turn' P (some (-u, 1)) e = turn' P (some (-u, 1)) e₂ := by
            rw [← e4, hp, hq]
            exact turn_congr hP h7 _
          have e5 : z'' - (u + turn' P (some (-u, 1)) e₂ + z₂ - (u + turn' P (some (-u, 1)) e + z))
              = z'' - (z₂ - z) := by rw [e6]; ring
          rw [e5]
          exact h6

end cone

end Way

/-! ### The cone -/

/-- The elements with a positive number are a cone. -/
theorem isCone_way {P : ℤˣ → Set G} (hP : ∀ u, IsCone (toSubgroup A B (-u)) (P u)) :
    IsCone (of : G →* HNNExtension G A B φ).range {x | ∃ e z, Way φ P x e z ∧ 0 < z} := by
  have hone : Way φ P 1 none 0 := by rw [← map_one (of (φ := φ))]; exact .base 1
  have hnot : ∀ {x : HNNExtension G A B φ}, x ∈ {x | ∃ e z, Way φ P x e z ∧ 0 < z} →
      x ∉ (of : G →* HNNExtension G A B φ).range := by
    rintro x ⟨e, z, h, hz⟩ hx
    have h1 := (h.odd).1 (h.not_of hP hx)
    omega
  have hrange : ∀ {x : HNNExtension G A B φ} {e : Option (ℤˣ × G)} {z : ℤ}, Way φ P x e z →
      x ∉ (of : G →* HNNExtension G A B φ).range → e ≠ none := by
    intro x e z h hx he
    rcases h.split with ⟨_, _, g, hg⟩ | ⟨_, _, _, _, _, _, _, _, he', _⟩
    · exact hx ⟨g, hg.symm⟩
    · rw [he] at he'; cases he'
  -- the number of the inverse
  have hinv : ∀ {x : HNNExtension G A B φ} {e : Option (ℤˣ × G)} {z : ℤ}, Way φ P x e z →
      x ∉ (of : G →* HNNExtension G A B φ).range → ∃ e' , Way φ P x⁻¹ e' (-z) := by
    intro x e z h hx
    obtain ⟨e', z', h1, h2⟩ := h.near hP hone
    rw [mul_one] at h1
    have h3 := (h.odd).2 (hrange h hx)
    have h4 := (h1.odd).2 (hrange h1 fun h5 => hx (by
      have h6 := Subgroup.inv_mem _ h5
      rwa [inv_inv] at h6))
    rw [abs_le] at h2
    have h5 : z' = -z := by omega
    rw [← h5]
    exact ⟨e', h1⟩
  refine ⟨?_, ?_, ?_, hnot, ?_⟩
  · intro a b ha hb
    have ha' := hnot ha
    obtain ⟨e, z, h, hz⟩ := ha
    obtain ⟨e', z', h', hz'⟩ := hb
    obtain ⟨e₁, h1⟩ := hinv h ha'
    obtain ⟨e₂, z₂, h2, h3⟩ := h1.near hP h'
    rw [inv_inv] at h2
    rw [abs_le] at h3
    exact ⟨e₂, z₂, h2, by omega⟩
  · rintro _ a ⟨g, rfl⟩ ⟨e, z, h, hz⟩
    exact ⟨_, _, h.smul g, hz⟩
  · rintro a _ ⟨e, z, h, hz⟩ ⟨g, rfl⟩
    exact ⟨_, _, h.mul_of g, hz⟩
  · intro a ha
    obtain ⟨e, z, h⟩ := Way.exists_way hP a
    have h1 := (h.odd).2 (hrange h ha)
    by_cases hz : 0 < z
    · exact Or.inl ⟨e, z, h, hz⟩
    · obtain ⟨e', h2⟩ := hinv h ha
      exact Or.inr ⟨e', -z, h2, by omega⟩

/-- **`G` is relatively convex in the HNN extension**, if both edge groups are relatively convex in `G`. -/
theorem relConvex_range_of (hA : RelConvex A) (hB : RelConvex B) :
    RelConvex (of : G →* HNNExtension G A B φ).range := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  refine ⟨_, isCone_way (P := fun u => if u = 1 then D else C) fun u => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [if_pos rfl]; exact hD
  · have e : toSubgroup A B (-(-1 : ℤˣ)) = A := by rw [neg_neg]; rfl
    rw [if_neg (by decide), e]; exact hC

/-- **HNN extensions over relatively convex subgroups are left-orderable.** -/
theorem leftOrderable_hnn (hG : LeftOrderable G) (hA : RelConvex A) (hB : RelConvex B) :
    LeftOrderable (HNNExtension G A B φ) :=
  hG.of_range (of_injective φ) (relConvex_range_of hA hB)

end

end GroupApproximation.TwoTapes.Orders
