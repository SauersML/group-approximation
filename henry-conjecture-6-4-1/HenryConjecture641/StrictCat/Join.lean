/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Maps
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# The join of two complexes

The join of two finite augmented directed complexes with a basis (R. Steiner, arXiv:math/0403237,
Definitions 2.2 and 3.1). Its basis elements are the pairs `c ⋆ b`, where `c` or `b`, but not both,
may be the empty face `none`, and `∂(c ⋆ b) = ∂c ⋆ b + (-1)^(dim c + 1) c ⋆ ∂b`. If the empty face
is counted as an element of dimension -1 that lies in the target half of every point, then the join
is a tensor product, the rule about augmentations is the boundary formula at the empty face, and
the atom of `c ⋆ b` is the product of the atoms, with the halves of `b` exchanged over the faces of
even dimension of `c` (compare Steiner's Example 3.10 on tensor products).

* `DirCx.join`, `DirCx.join_good`: the join, and that it is good if both parts are.
* `DirCx.joinInl`, `DirCx.joinInr`: the two parts.
* `DirCx.Incl.joinRight`: a subcomplex in the second place.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

/-! ## A complex with its empty face -/

/-- Dimension plus one; `none` stands for the empty face. -/
def odim (K : DirCx) : Option K.B → ℕ
  | none => 0
  | some b => K.dim b + 1

/-- The boundary with the empty face; it lies in the target half of every point. -/
def obd (K : DirCx) (e : Bool) : Option K.B → Option K.B → ℕ
  | some b, some a => K.bd e b a
  | some b, none => if K.dim b = 0 ∧ e = true then 1 else 0
  | none, _ => 0

/-- The boundary with the empty face, with signs. -/
def od (K : DirCx) (p a : Option K.B) : ℤ := (K.obd true p a : ℤ) - K.obd false p a

/-- Whether the number of vertices of `a` is odd (for a simplex `a`). -/
def fl (K : DirCx) (a : Option K.B) : Bool := decide (Odd (K.odim a))

/-- The sign `(-1)^(dim a + 1)`. -/
def sg (K : DirCx) (a : Option K.B) : ℤ := cond (K.fl a) (-1) 1

section Empty

variable {K : DirCx}

theorem obd_none (e : Bool) (a : Option K.B) : K.obd e none a = 0 := by
  cases a <;> rfl

theorem od_none (a : Option K.B) : K.od none a = 0 := by
  rw [od, obd_none, obd_none, sub_self]

theorem od_some_none (b : K.B) : K.od (some b) none = if K.dim b = 0 then 1 else 0 := by
  by_cases h : K.dim b = 0 <;> simp [od, obd, h]

theorem obd_dim {e : Bool} {p a : Option K.B} (h : K.obd e p a ≠ 0) :
    K.odim a + 1 = K.odim p := by
  cases p with
  | none => exact absurd (obd_none e a) h
  | some b =>
    cases a with
    | none =>
      by_cases hb : K.dim b = 0 ∧ e = true
      · change 0 + 1 = K.dim b + 1
        rw [hb.1]
      · exact absurd (ite_eq_right hb) h
    | some a =>
      have h₁ : K.dim a + 1 = K.dim b := K.bd_dim e b a h
      change K.dim a + 1 + 1 = K.dim b + 1
      rw [h₁]

theorem od_eq_zero {p a : Option K.B} (h : K.odim a + 1 ≠ K.odim p) : K.od p a = 0 := by
  have h₁ (e : Bool) : K.obd e p a = 0 := Classical.byContradiction fun h' => h (obd_dim h')
  rw [od, h₁, h₁, sub_self]

theorem od_dim {p a : Option K.B} (h : K.od p a ≠ 0) : K.odim a + 1 = K.odim p :=
  Classical.byContradiction fun h' => h (od_eq_zero h')

theorem obd_disj (p a : Option K.B) : K.obd false p a = 0 ∨ K.obd true p a = 0 := by
  cases p with
  | none => exact Or.inl (obd_none false a)
  | some b =>
    cases a with
    | none => exact Or.inl (ite_eq_right fun h => Bool.false_ne_true h.2)
    | some a => exact K.bd_disj b a

theorem fl_succ {p a : Option K.B} (h : K.odim a + 1 = K.odim p) : K.fl p = !K.fl a := by
  rw [fl, fl, ← h, ← decide_not]
  exact decide_eq_decide.2 Nat.odd_add_one

theorem sg_succ {p a : Option K.B} (h : K.odim a + 1 = K.odim p) : K.sg p = -K.sg a := by
  rw [sg, sg, fl_succ h]
  cases K.fl a <;> simp

/-- `∂∂ = 0`, with the empty face. -/
theorem od_od (c a : Option K.B) : ∑ b, K.od c b * K.od b a = 0 := by
  rw [Fintype.sum_option, od_none, mul_zero, zero_add]
  cases c with
  | none => exact Finset.sum_eq_zero fun b _ => by rw [od_none, zero_mul]
  | some c =>
    cases a with
    | some a => exact K.bd_bd c a
    | none =>
      by_cases h : K.dim c = 1
      · have h₁ (b : K.B) : K.od (some c) (some b) * K.od (some b) none =
            (K.bd true c b : ℤ) - K.bd false c b := by
          change K.d c b * K.od (some b) none = K.d c b
          by_cases hb : K.dim b = 0
          · rw [od_some_none, ite_eq_left hb, mul_one]
          · rw [d_eq_zero (by omega), zero_mul]
        refine (Finset.sum_congr rfl fun b _ => h₁ b).trans ?_
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, K.aug c h, sub_self]
      · refine Finset.sum_eq_zero fun b _ => ?_
        change K.d c b * K.od (some b) none = 0
        by_cases hb : K.dim b = 0
        · rw [d_eq_zero (by omega), zero_mul]
        · rw [od_some_none, ite_eq_right hb, mul_zero]

/-! ### Atoms with the empty face -/

/-- The atom of `p`, with its values at the empty face. -/
structure OAtom (y : Bool → Option K.B → ℕ) (p : Option K.B) : Prop where
  above : ∀ e a, K.odim p < K.odim a → y e a = 0
  top : ∀ e a, K.odim a = K.odim p → y e a = if a = p then 1 else 0
  disj : ∀ a, K.odim a < K.odim p → y false a = 0 ∨ y true a = 0
  bdry : ∀ e a, ∑ b, (y e b : ℤ) * K.od b a = (y true a : ℤ) - y false a
  empty : p ≠ none → ∀ e, y e none = if e = true then 1 else 0

/-- An arrow, with the empty face in its target half. -/
def hat (x : K.Cell) (e : Bool) : Option K.B → ℕ
  | none => if e = true then 1 else 0
  | some b => x.x e b

/-- The rule about augmentations is the boundary formula at the empty face. -/
theorem hat_bdry (x : K.Cell) (e : Bool) (a : Option K.B) :
    ∑ b, (hat x e b : ℤ) * K.od b a = (hat x true a : ℤ) - hat x false a := by
  rw [Fintype.sum_option, od_none, mul_zero, zero_add]
  cases a with
  | some a => exact x.bdry e a
  | none =>
    have h₁ (b : K.B) : (hat x e (some b) : ℤ) * K.od (some b) none =
        ((if K.dim b = 0 then x.x e b else 0 : ℕ) : ℤ) := by
      change (x.x e b : ℤ) * K.od (some b) none = _
      by_cases hb : K.dim b = 0
      · rw [od_some_none, ite_eq_left hb, ite_eq_left hb, mul_one]
      · rw [od_some_none, ite_eq_right hb, ite_eq_right hb, mul_zero, Nat.cast_zero]
    refine (Finset.sum_congr rfl fun b _ => h₁ b).trans ?_
    rw [← Nat.cast_sum, ← Finset.sum_filter, x.aug e]
    rfl

theorem exists_oatom (hK : K.Good) (p : Option K.B) : ∃ y, K.OAtom y p := by
  cases p with
  | none =>
    refine ⟨fun _ a => if a = none then 1 else 0, ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro e a ha
      cases a with
      | none => exact absurd ha (lt_irrefl _)
      | some a => rfl
    · exact fun a ha => absurd ha (Nat.not_lt_zero _)
    · intro e a
      rw [sub_self]
      refine Finset.sum_eq_zero fun b _ => ?_
      cases b with
      | none => rw [od_none, mul_zero]
      | some b =>
        refine (?_ : ((if some b = none then 1 else 0 : ℕ) : ℤ) * K.od (some b) a = 0)
        rw [ite_eq_right (Option.some_ne_none b), Nat.cast_zero, zero_mul]
    · exact fun h => absurd rfl h
  | some b =>
    have hx := isAtom_atom hK b
    refine ⟨hat (atom hK b), ?_, ?_, ?_, hat_bdry _, fun _ _ => rfl⟩
    · intro e a ha
      cases a with
      | none => exact absurd ha (Nat.not_lt_zero _)
      | some a => exact hx.above e a (Nat.lt_of_succ_lt_succ ha)
    · intro e a ha
      cases a with
      | none => exact absurd ha.symm (Nat.succ_ne_zero _)
      | some a =>
        have h₁ := hx.top e a (Nat.succ.inj ha)
        by_cases hab : a = b
        · rw [ite_eq_left (congrArg some hab)]
          exact h₁.trans (ite_eq_left hab)
        · rw [ite_eq_right fun h => hab (Option.some.inj h)]
          exact h₁.trans (ite_eq_right hab)
    · intro a ha
      cases a with
      | none => exact Or.inl rfl
      | some a => exact hx.disj a (Nat.lt_of_succ_lt_succ ha)

/-- The total order, with the empty face at the end. -/
theorem exists_oorder (hK : K.Good) : ∃ r : Option K.B → ℕ, ∀ a p,
    (K.obd false p a ≠ 0 → r a < r p) ∧ (K.obd true p a ≠ 0 → r p < r a) := by
  obtain ⟨r, hr⟩ := hK.order
  refine ⟨fun p => p.elim (Finset.univ.sup r + 1) r, fun a p => ?_⟩
  cases p with
  | none => exact ⟨fun h => absurd (obd_none _ a) h, fun h => absurd (obd_none _ a) h⟩
  | some b =>
    cases a with
    | some a => exact hr a b
    | none =>
      refine ⟨fun h => absurd (ite_eq_right fun h' => Bool.false_ne_true h'.2) h, fun _ => ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ b))

theorem exists_obd (hK : K.Good) (e : Bool) {p : Option K.B} (h : 2 ≤ K.odim p) :
    ∃ a : K.B, K.obd e p (some a) ≠ 0 := by
  cases p with
  | none => exact absurd h (by change ¬ 2 ≤ 0; omega)
  | some b =>
    have h' : 2 ≤ K.dim b + 1 := h
    exact hK.pos e b (by omega)

theorem obd_point {p : Option K.B} (h : K.odim p = 1) : K.obd true p none ≠ 0 := by
  cases p with
  | none => exact absurd h (by change ¬ 0 = 1; omega)
  | some b =>
    have h' : K.dim b + 1 = 1 := h
    have h₁ : K.obd true (some b) none = 1 := ite_eq_left ⟨by omega, rfl⟩
    rw [h₁]
    exact one_ne_zero

end Empty

/-! ## Two summation lemmas -/

section Sums

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem tsum_left {R : Type} [CommRing R] (f : X → R) (g : Y → R) (a : X) (b : Y)
    (F : X × Y → R) :
    ∑ q : X × Y, ((if b = q.2 then f q.1 else 0) + (if a = q.1 then g q.2 else 0)) * F q =
      ∑ x, f x * F (x, b) + ∑ y, g y * F (a, y) := by
  simp only [add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left rfl]
    · exact fun y _ hy => by rw [ite_eq_right fun h => hy h.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · exact fun x _ hx => by rw [ite_eq_right fun h => hx h.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ a) h

theorem tsum_right (f : X → ℤ) (g : Y → ℤ) (a : X) (b : Y) (F : X × Y → ℤ) :
    ∑ q : X × Y, F q * ((if q.2 = b then f q.1 else 0) + (if q.1 = a then g q.2 else 0)) =
      ∑ x, F (x, b) * f x + ∑ y, F (a, y) * g y := by
  have h := tsum_left f g a b F
  simp only [mul_comm (F _)]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h
  rw [if_congr (eq_comm (a := q.2)) rfl rfl, if_congr (eq_comm (a := q.1)) rfl rfl]

theorem cast_ite_sub (c : Prop) [Decidable c] (m n : ℕ) :
    ((if c then m else 0 : ℕ) : ℤ) - ((if c then n else 0 : ℕ) : ℤ) =
      if c then (m : ℤ) - n else 0 := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_self]

end Sums

/-! ## The boundary of the join -/

section Boundary

variable {K L : DirCx}

/-- The two halves of the boundary of a pair. -/
def jbd (K L : DirCx) (e : Bool) (p r : Option K.B × Option L.B) : ℕ :=
  (if p.2 = r.2 then K.obd e p.1 r.1 else 0) +
    (if p.1 = r.1 then L.obd (xor e (decide (Odd (K.odim p.1)))) p.2 r.2 else 0)

/-- The boundary of a pair, with signs. -/
def jd (K L : DirCx) (p r : Option K.B × Option L.B) : ℤ :=
  (K.jbd L true p r : ℤ) - K.jbd L false p r

theorem jbd_cases {e : Bool} {p r : Option K.B × Option L.B} (h : K.jbd L e p r ≠ 0) :
    (p.2 = r.2 ∧ K.obd e p.1 r.1 ≠ 0) ∨ (p.1 = r.1 ∧ L.obd (xor e (K.fl p.1)) p.2 r.2 ≠ 0) := by
  by_cases hb : p.2 = r.2 ∧ K.obd e p.1 r.1 ≠ 0
  · exact Or.inl hb
  · refine Or.inr ?_
    have h₁ : (if p.2 = r.2 then K.obd e p.1 r.1 else 0) = 0 := by
      by_cases h₂ : p.2 = r.2
      · rw [ite_eq_left h₂]
        exact Classical.byContradiction fun h₃ => hb ⟨h₂, h₃⟩
      · exact ite_eq_right h₂
    by_cases ha : p.1 = r.1
    · exact ⟨ha, fun h₃ => h (Nat.add_eq_zero_iff.2 ⟨h₁, (ite_eq_left ha).trans h₃⟩)⟩
    · exact absurd (Nat.add_eq_zero_iff.2 ⟨h₁, ite_eq_right ha⟩) h

theorem jbd_left {e : Bool} {a a' : Option K.B} {b : Option L.B} (h : K.obd e a a' ≠ 0) :
    K.jbd L e (a, b) (a', b) ≠ 0 := by
  intro h'
  have h₁ := (Nat.add_eq_zero_iff.1 h').1
  rw [ite_eq_left rfl] at h₁
  exact h h₁

theorem jbd_right {e : Bool} {a : Option K.B} {b b' : Option L.B}
    (h : L.obd (xor e (K.fl a)) b b' ≠ 0) : K.jbd L e (a, b) (a, b') ≠ 0 := by
  intro h'
  have h₁ := (Nat.add_eq_zero_iff.1 h').2
  rw [ite_eq_left rfl] at h₁
  exact h h₁

theorem jbd_dim {e : Bool} {p r : Option K.B × Option L.B} (h : K.jbd L e p r ≠ 0) :
    K.odim r.1 + L.odim r.2 + 1 = K.odim p.1 + L.odim p.2 := by
  rcases jbd_cases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₃ := obd_dim h₂
    rw [h₁]
    omega
  · have h₃ := obd_dim h₂
    rw [h₁]
    omega

theorem jbd_disj (p r : Option K.B × Option L.B) :
    K.jbd L false p r = 0 ∨ K.jbd L true p r = 0 := by
  by_contra h
  have hf : K.jbd L false p r ≠ 0 := fun h' => h (Or.inl h')
  have ht : K.jbd L true p r ≠ 0 := fun h' => h (Or.inr h')
  rcases jbd_cases hf with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases jbd_cases ht with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rcases obd_disj p.1 r.1 with h₅ | h₅
    · exact h₂ h₅
    · exact h₄ h₅
  · have h₅ := obd_dim h₂
    rw [h₃] at h₅
    omega
  · have h₅ := obd_dim h₄
    rw [h₁] at h₅
    omega
  · cases hs : K.fl p.1
    · rw [hs] at h₂ h₄
      rcases obd_disj p.2 r.2 with h₅ | h₅
      · exact h₂ h₅
      · exact h₄ h₅
    · rw [hs] at h₂ h₄
      rcases obd_disj p.2 r.2 with h₅ | h₅
      · exact h₄ h₅
      · exact h₂ h₅

/-- `∂(c ⋆ b) = ∂c ⋆ b + (-1)^(dim c + 1) c ⋆ ∂b`. -/
theorem jd_eq (p r : Option K.B × Option L.B) : K.jd L p r =
    (if p.2 = r.2 then K.od p.1 r.1 else 0) +
      (if p.1 = r.1 then K.sg p.1 * L.od p.2 r.2 else 0) := by
  have h : (L.obd (xor true (K.fl p.1)) p.2 r.2 : ℤ) - L.obd (xor false (K.fl p.1)) p.2 r.2 =
      K.sg p.1 * L.od p.2 r.2 := by
    rw [sg, od]
    cases K.fl p.1
    · change (L.obd true p.2 r.2 : ℤ) - L.obd false p.2 r.2 = 1 * _
      rw [one_mul]
    · change (L.obd false p.2 r.2 : ℤ) - L.obd true p.2 r.2 = -1 * _
      ring
  rw [← h, jd, jbd, jbd, Nat.cast_add, Nat.cast_add, add_sub_add_comm, cast_ite_sub, cast_ite_sub]
  rfl

/-- The same, with the sign at the other end. -/
theorem jd_eq' (p r : Option K.B × Option L.B) : K.jd L p r =
    (if p.2 = r.2 then K.od p.1 r.1 else 0) +
      (if p.1 = r.1 then K.sg r.1 * L.od p.2 r.2 else 0) := by
  rw [jd_eq]
  refine congrArg _ ?_
  by_cases h : p.1 = r.1
  · rw [ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem jd_empty_left (r : Option K.B × Option L.B) : K.jd L (none, none) r = 0 := by
  rw [jd_eq]
  change (if none = r.2 then K.od none r.1 else 0) +
    (if none = r.1 then K.sg none * L.od none r.2 else 0) = 0
  rw [od_none, od_none, mul_zero, ite_self, ite_self, add_zero]

theorem jd_eq_zero {p r : Option K.B × Option L.B}
    (h : K.odim r.1 + L.odim r.2 + 1 ≠ K.odim p.1 + L.odim p.2) : K.jd L p r = 0 := by
  have h₁ (e : Bool) : K.jbd L e p r = 0 := Classical.byContradiction fun h' => h (jbd_dim h')
  rw [jd, h₁, h₁, sub_self]

/-- The empty face lies once in the target half of every point. -/
theorem jd_empty_right {p : Option K.B × Option L.B} (h : K.odim p.1 + L.odim p.2 = 1) :
    K.jd L p (none, none) = 1 := by
  obtain ⟨a, b⟩ := p
  rw [jd_eq]
  cases a with
  | none =>
    cases b with
    | none => exact absurd h (by change ¬ 0 + 0 = 1; omega)
    | some b =>
      have hb : 0 + (L.dim b + 1) = 1 := h
      change (if some b = none then K.od none none else 0) +
        (if (none : Option K.B) = none then K.sg none * L.od (some b) none else 0) = 1
      have hs : K.sg none = 1 := rfl
      rw [ite_eq_right (Option.some_ne_none b), ite_eq_left rfl, od_some_none,
        ite_eq_left (by omega), hs, mul_one,
        zero_add]
  | some a =>
    cases b with
    | none =>
      have ha : K.dim a + 1 + 0 = 1 := h
      change (if (none : Option L.B) = none then K.od (some a) none else 0) +
        (if some a = none then K.sg (some a) * L.od none none else 0) = 1
      rw [ite_eq_right (Option.some_ne_none a), ite_eq_left rfl, od_some_none,
        ite_eq_left (by omega), add_zero]
    | some b =>
      have hab : K.dim a + 1 + (L.dim b + 1) = 1 := h
      omega

/-- `∂∂ = 0` for the join, with the empty face. -/
theorem jd_jd (p r : Option K.B × Option L.B) : ∑ q, K.jd L p q * K.jd L q r = 0 := by
  have h₁ : ∑ x, K.od p.1 x * K.jd L (x, p.2) r = K.od p.1 r.1 * (K.sg r.1 * L.od p.2 r.2) := by
    have e₁ : ∑ x, K.od p.1 x * (if p.2 = r.2 then K.od x r.1 else 0) = 0 := by
      by_cases h : p.2 = r.2
      · simp only [ite_eq_left h]
        exact od_od p.1 r.1
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
    have e₂ : ∑ x, K.od p.1 x * (if x = r.1 then K.sg r.1 * L.od p.2 r.2 else 0) =
        K.od p.1 r.1 * (K.sg r.1 * L.od p.2 r.2) := by
      rw [Finset.sum_eq_single r.1]
      · rw [ite_eq_left rfl]
      · exact fun x _ hx => by rw [ite_eq_right hx, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [jd_eq', mul_add, Finset.sum_add_distrib]
    rw [e₁, e₂, zero_add]
  have h₂ : ∑ y, K.sg p.1 * L.od p.2 y * K.jd L (p.1, y) r =
      K.sg p.1 * L.od p.2 r.2 * K.od p.1 r.1 := by
    have e₁ : ∑ y, K.sg p.1 * L.od p.2 y * (if y = r.2 then K.od p.1 r.1 else 0) =
        K.sg p.1 * L.od p.2 r.2 * K.od p.1 r.1 := by
      rw [Finset.sum_eq_single r.2]
      · rw [ite_eq_left rfl]
      · exact fun y _ hy => by rw [ite_eq_right hy, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have e₂ : ∑ y, K.sg p.1 * L.od p.2 y * (if p.1 = r.1 then K.sg r.1 * L.od y r.2 else 0) =
        0 := by
      by_cases h : p.1 = r.1
      · simp only [ite_eq_left h]
        have e₃ : ∑ y, K.sg p.1 * L.od p.2 y * (K.sg r.1 * L.od y r.2) =
            K.sg p.1 * K.sg r.1 * ∑ y, L.od p.2 y * L.od y r.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [e₃, od_od, mul_zero]
      · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]
    simp only [jd_eq', mul_add, Finset.sum_add_distrib]
    rw [e₁, e₂, add_zero]
  have h₃ := tsum_left (K.od p.1) (fun y => K.sg p.1 * L.od p.2 y) p.1 p.2 fun q => K.jd L q r
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (h₃.trans ?_)
  · rw [jd_eq p q]
  · rw [h₁, h₂]
    by_cases h : K.od p.1 r.1 = 0
    · rw [h, zero_mul, mul_zero, add_zero]
    · rw [sg_succ (od_dim h)]
      ring

theorem odim_pos {p : Option K.B × Option L.B} (h : p ≠ (none, none)) :
    1 ≤ K.odim p.1 + L.odim p.2 := by
  obtain ⟨a, b⟩ := p
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl h
    | some b =>
      change 1 ≤ 0 + (L.dim b + 1)
      omega
  | some a =>
    change 1 ≤ K.dim a + 1 + L.odim b
    omega

/-- A sum over the pairs that are not empty. -/
theorem sum_ne {R : Type} [AddCommMonoid R] (F : Option K.B × Option L.B → R)
    (h : F (none, none) = 0) :
    ∑ q : {p : Option K.B × Option L.B // p ≠ (none, none)}, F q.1 = ∑ q, F q := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun q hq => ?_)
    fun _ => rfl
  have hq' : q = (none, none) := Classical.byContradiction fun h' => hq ⟨⟨q, h'⟩, rfl⟩
  rw [hq', h]

end Boundary

/-! ## The join -/

/-- The join: `∂(c ⋆ b) = ∂c ⋆ b + (-1)^(dim c + 1) c ⋆ ∂b`. -/
def join (K L : DirCx) : DirCx where
  B := {p : Option K.B × Option L.B // p ≠ (none, none)}
  dim p := K.odim p.1.1 + L.odim p.1.2 - 1
  bd e p r := K.jbd L e p.1 r.1
  bd_dim e p r h := by
    have h₁ := jbd_dim h
    have h₂ := odim_pos r.2
    refine (?_ : K.odim r.1.1 + L.odim r.1.2 - 1 + 1 = K.odim p.1.1 + L.odim p.1.2 - 1)
    omega
  bd_disj p r := jbd_disj p.1 r.1
  bd_bd p r := by
    refine (sum_ne (fun q => K.jd L p.1 q * K.jd L q r.1) ?_).trans (jd_jd p.1 r.1)
    simp only [jd_empty_left, mul_zero]
  aug p h := by
    have h' : K.odim p.1.1 + L.odim p.1.2 - 1 = 1 := h
    have h₁ : ∑ q : {p : Option K.B × Option L.B // p ≠ (none, none)}, K.jd L p.1 q.1 = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
        ((sum_ne (fun q => K.jd L p.1 q * K.jd L q (none, none)) ?_).trans (jd_jd p.1 (none, none)))
      · refine (?_ : K.jd L p.1 q.1 = K.jd L p.1 q.1 * K.jd L q.1 (none, none))
        by_cases hq : K.odim q.1.1 + L.odim q.1.2 = 1
        · rw [jd_empty_right hq, mul_one]
        · rw [jd_eq_zero (p := p.1) (r := q.1) (by omega), zero_mul]
      · simp only [jd_empty_left, mul_zero]
    have h₂ : ((∑ q : {p : Option K.B × Option L.B // p ≠ (none, none)},
        K.jbd L true p.1 q.1 : ℕ) : ℤ) = (∑ q : {p : Option K.B × Option L.B // p ≠ (none, none)},
        K.jbd L false p.1 q.1 : ℕ) := by
      rw [Nat.cast_sum, Nat.cast_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      exact h₁
    exact Nat.cast_injective h₂

/-! ## The atoms of the join -/

section Atoms

variable {K L : DirCx} {y : Bool → Option K.B → ℕ} {z : Bool → Option L.B → ℕ}

/-- The product of two atoms; `z` changes its halves over the faces of even dimension. -/
def tw (y : Bool → Option K.B → ℕ) (z : Bool → Option L.B → ℕ) (e : Bool)
    (q : Option K.B × Option L.B) : ℕ :=
  y e q.1 * z (xor e (K.fl q.1)) q.2

theorem twist (u v : Bool → ℤ) (e o : Bool) :
    (u true - u false) * v (xor e (!o)) + u e * (cond o (-1) 1 * (v true - v false)) =
      u true * v (xor true o) - u false * v (xor false o) := by
  cases e <;> cases o <;>
    simp only [Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.cond_true,
      Bool.cond_false] <;> ring

theorem tw_bdry (hy : ∀ e a, ∑ b, (y e b : ℤ) * K.od b a = (y true a : ℤ) - y false a)
    (hz : ∀ e a, ∑ b, (z e b : ℤ) * L.od b a = (z true a : ℤ) - z false a)
    (e : Bool) (r : Option K.B × Option L.B) :
    ∑ q, (tw y z e q : ℤ) * K.jd L q r = (tw y z true r : ℤ) - tw y z false r := by
  have h₁ : ∑ x, (tw y z e (x, r.2) : ℤ) * K.od x r.1 =
      ((y true r.1 : ℤ) - y false r.1) * z (xor e (!K.fl r.1)) r.2 := by
    rw [← hy e r.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : K.od x r.1 = 0
    · rw [h, mul_zero, mul_zero, zero_mul]
    · rw [tw, fl_succ (od_dim h), Nat.cast_mul]
      ring
  have h₂ : ∑ x, (tw y z e (r.1, x) : ℤ) * (K.sg r.1 * L.od x r.2) =
      y e r.1 * (K.sg r.1 * ((z true r.2 : ℤ) - z false r.2)) := by
    rw [← hz (xor e (K.fl r.1)) r.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tw, Nat.cast_mul]
    ring
  have h₃ := tsum_right (fun x => K.od x r.1) (fun x => K.sg r.1 * L.od x r.2) r.1 r.2
    fun q => (tw y z e q : ℤ)
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (h₃.trans ?_)
  · rw [jd_eq' q r]
  · rw [h₁, h₂, sg]
    refine (twist (fun e => (y e r.1 : ℤ)) (fun e => (z e r.2 : ℤ)) e (K.fl r.1)).trans ?_
    rw [tw, tw, Nat.cast_mul, Nat.cast_mul]

/-- The value at the empty face. -/
theorem tw_empty {p : Option K.B × Option L.B} (hp : p ≠ (none, none)) (hy : K.OAtom y p.1)
    (hz : L.OAtom z p.2) (e : Bool) : tw y z e (none, none) = if e = true then 1 else 0 := by
  have h₀ : tw y z e (none, none) = y e none * z e none := by
    have hf : K.fl none = false := rfl
    change y e none * z (xor e (K.fl none)) none = _
    rw [hf, Bool.xor_false]
  obtain ⟨a, b⟩ := p
  rw [h₀]
  by_cases ha : a = none
  · have hb : b ≠ none := fun hb => hp (by rw [ha, hb])
    have h₁ : y e none = 1 := by
      rw [hy.top e none (by rw [ha]), ite_eq_left ha.symm]
    rw [h₁, one_mul, hz.empty hb e]
  · by_cases hb : b = none
    · have h₁ : z e none = 1 := by
        rw [hz.top e none (by rw [hb]), ite_eq_left hb.symm]
      rw [h₁, mul_one, hy.empty ha e]
    · rw [hy.empty ha e, hz.empty hb e]
      cases e <;> rfl

/-- The product of two atoms, as an arrow of the join. -/
def twCell {p : Option K.B × Option L.B} (hp : p ≠ (none, none)) (hy : K.OAtom y p.1)
    (hz : L.OAtom z p.2) : (K.join L).Cell where
  x e q := tw y z e q.1
  aug e := by
    have h₁ : ∑ q : {p : Option K.B × Option L.B // p ≠ (none, none)},
        ((if K.odim q.1.1 + L.odim q.1.2 - 1 = 0 then tw y z e q.1 else 0 : ℕ) : ℤ) = 1 := by
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
        ((sum_ne (fun q => (tw y z e q : ℤ) * K.jd L q (none, none)) ?_).trans
          ((tw_bdry hy.bdry hz.bdry e (none, none)).trans ?_))
      · refine (?_ : ((if K.odim q.1.1 + L.odim q.1.2 - 1 = 0 then tw y z e q.1 else 0 : ℕ) : ℤ) =
          (tw y z e q.1 : ℤ) * K.jd L q.1 (none, none))
        have hq := odim_pos q.2
        by_cases h : K.odim q.1.1 + L.odim q.1.2 = 1
        · rw [ite_eq_left (by omega), jd_empty_right h, mul_one]
        · have h₀ : K.odim (none : Option K.B) + L.odim (none : Option L.B) + 1 = 1 := rfl
          rw [ite_eq_right (by omega), jd_eq_zero (p := q.1) (r := (none, none))
            (fun h' => h (h'.symm.trans h₀)), mul_zero, Nat.cast_zero]
      · simp only [jd_empty_left, mul_zero]
      · rw [tw_empty hp hy hz, tw_empty hp hy hz]
        rfl
    rw [← Nat.cast_sum] at h₁
    refine (Finset.sum_filter _ _).trans (Nat.cast_injective (R := ℤ) ?_)
    rw [Nat.cast_one]
    exact h₁
  bdry e r := by
    refine (sum_ne (fun q => (tw y z e q : ℤ) * K.jd L q r.1) ?_).trans
      (tw_bdry hy.bdry hz.bdry e r.1)
    simp only [jd_empty_left, mul_zero]

theorem twCell_isAtom (p : (K.join L).B) (hy : K.OAtom y p.1.1) (hz : L.OAtom z p.1.2) :
    IsAtom (twCell p.2 hy hz) p where
  above e q h := by
    have h' : K.odim p.1.1 + L.odim p.1.2 - 1 < K.odim q.1.1 + L.odim q.1.2 - 1 := h
    change y e q.1.1 * z (xor e (K.fl q.1.1)) q.1.2 = 0
    rcases Nat.lt_or_ge (K.odim p.1.1) (K.odim q.1.1) with h₁ | h₁
    · rw [hy.above e _ h₁, zero_mul]
    · rw [hz.above _ _ (show L.odim p.1.2 < L.odim q.1.2 by omega), mul_zero]
  top e q h := by
    have h' : K.odim q.1.1 + L.odim q.1.2 - 1 = K.odim p.1.1 + L.odim p.1.2 - 1 := h
    have hp := odim_pos p.2
    have hq := odim_pos q.2
    change y e q.1.1 * z (xor e (K.fl q.1.1)) q.1.2 = _
    by_cases hqp : q = p
    · rw [ite_eq_left hqp, hqp, hy.top _ _ rfl, hz.top _ _ rfl, ite_eq_left rfl, ite_eq_left rfl,
        mul_one]
    · rw [ite_eq_right hqp]
      rcases Nat.lt_trichotomy (K.odim q.1.1) (K.odim p.1.1) with h₁ | h₁ | h₁
      · rw [hz.above _ _ (show L.odim p.1.2 < L.odim q.1.2 by omega), mul_zero]
      · rw [hy.top _ _ h₁, hz.top _ _ (show L.odim q.1.2 = L.odim p.1.2 by omega)]
        by_cases h₂ : q.1.1 = p.1.1
        · rw [ite_eq_right (show ¬ q.1.2 = p.1.2 from fun h₃ => hqp (Subtype.ext (Prod.ext h₂ h₃))),
            mul_zero]
        · rw [ite_eq_right h₂, zero_mul]
      · rw [hy.above e _ h₁, zero_mul]
  disj q h := by
    have h' : K.odim q.1.1 + L.odim q.1.2 - 1 < K.odim p.1.1 + L.odim p.1.2 - 1 := h
    have hq := odim_pos q.2
    change y false q.1.1 * z (xor false (K.fl q.1.1)) q.1.2 = 0 ∨
      y true q.1.1 * z (xor true (K.fl q.1.1)) q.1.2 = 0
    rcases Nat.lt_trichotomy (K.odim q.1.1) (K.odim p.1.1) with h₁ | h₁ | h₁
    · rcases hy.disj _ h₁ with h₂ | h₂
      · exact Or.inl (by rw [h₂, zero_mul])
      · exact Or.inr (by rw [h₂, zero_mul])
    · have h₂ := hz.disj q.1.2 (show L.odim q.1.2 < L.odim p.1.2 by omega)
      cases K.fl q.1.1
      · rcases h₂ with h₃ | h₃
        · exact Or.inl (mul_eq_zero_of_right _ h₃)
        · exact Or.inr (mul_eq_zero_of_right _ h₃)
      · rcases h₂ with h₃ | h₃
        · exact Or.inr (mul_eq_zero_of_right _ h₃)
        · exact Or.inl (mul_eq_zero_of_right _ h₃)
    · exact Or.inl (by rw [hy.above _ _ h₁, zero_mul])

end Atoms

/-! ## The join of good complexes is good -/

/-- Numbers with two digits: the first digit decides. -/
theorem digits_lt {i j s t m : ℕ} (h : i < j) (hs : s < m) : i * m + s < j * m + t := by
  have h₁ : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega

theorem join_good {K L : DirCx} (hK : K.Good) (hL : L.Good) : (K.join L).Good where
  pos e p h := by
    have h' : 0 < K.odim p.1.1 + L.odim p.1.2 - 1 := h
    obtain ⟨⟨a, b⟩, hp⟩ := p
    change 0 < K.odim a + L.odim b - 1 at h'
    rcases Nat.lt_or_ge (K.odim a) 2 with ha | ha
    · rcases Nat.lt_or_ge (L.odim b) 2 with hb | hb
      · cases e
        · have hf : K.fl a = true := decide_eq_true (Nat.odd_iff.2 (by omega))
          refine ⟨⟨(a, none), fun h₁ => ?_⟩, jbd_right (e := false) (a := a) (b' := none) ?_⟩
          · have h₂ : a = none := congrArg Prod.fst h₁
            have h₃ : K.odim a = 0 := by rw [h₂]; rfl
            omega
          · rw [hf]
            exact obd_point (show L.odim b = 1 by omega)
        · refine ⟨⟨(none, b), fun h₁ => ?_⟩, jbd_left (b := b) (obd_point (by omega))⟩
          have h₂ : b = none := congrArg Prod.snd h₁
          have h₃ : L.odim b = 0 := by rw [h₂]; rfl
          omega
      · obtain ⟨b', hb'⟩ := exists_obd hL (xor e (K.fl a)) hb
        exact ⟨⟨(a, some b'), fun h₁ => Option.some_ne_none b' (congrArg Prod.snd h₁)⟩,
          jbd_right hb'⟩
    · obtain ⟨a', ha'⟩ := exists_obd hK e ha
      exact ⟨⟨(some a', b), fun h₁ => Option.some_ne_none a' (congrArg Prod.fst h₁)⟩,
        jbd_left ha'⟩
  order := by
    obtain ⟨r, hr⟩ := exists_oorder hK
    obtain ⟨t, ht⟩ := exists_oorder hL
    obtain ⟨m, hm⟩ : ∃ m, ∀ b, t b < m :=
      ⟨Finset.univ.sup t + 1, fun b => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))⟩
    have hd (a : Option K.B) (b : Option L.B) : cond (K.fl a) (m - 1 - t b) (t b) < m := by
      have h₁ := hm b
      cases K.fl a
      · exact h₁
      · change m - 1 - t b < m
        omega
    refine ⟨fun p => r p.1.1 * m + cond (K.fl p.1.1) (m - 1 - t p.1.2) (t p.1.2),
      fun q p => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases jbd_cases h with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
      · exact digits_lt ((hr _ _).1 h₂) (hd _ _)
      · have b₁ := hm p.1.2
        have b₂ := hm q.1.2
        refine (?_ : r q.1.1 * m + cond (K.fl q.1.1) (m - 1 - t q.1.2) (t q.1.2) <
          r p.1.1 * m + cond (K.fl p.1.1) (m - 1 - t p.1.2) (t p.1.2))
        rw [← h₁]
        refine Nat.add_lt_add_left ?_ _
        cases hf : K.fl p.1.1
        · rw [hf] at h₂
          exact (ht _ _).1 h₂
        · rw [hf] at h₂
          have h₃ := (ht _ _).2 h₂
          change m - 1 - t q.1.2 < m - 1 - t p.1.2
          omega
    · rcases jbd_cases h with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
      · exact digits_lt ((hr _ _).2 h₂) (hd _ _)
      · have b₁ := hm p.1.2
        have b₂ := hm q.1.2
        refine (?_ : r p.1.1 * m + cond (K.fl p.1.1) (m - 1 - t p.1.2) (t p.1.2) <
          r q.1.1 * m + cond (K.fl q.1.1) (m - 1 - t q.1.2) (t q.1.2))
        rw [← h₁]
        refine Nat.add_lt_add_left ?_ _
        cases hf : K.fl p.1.1
        · rw [hf] at h₂
          exact (ht _ _).2 h₂
        · rw [hf] at h₂
          have h₃ := (ht _ _).1 h₂
          change m - 1 - t p.1.2 < m - 1 - t q.1.2
          omega
  unital e p := by
    obtain ⟨y, hy⟩ := exists_oatom hK p.1.1
    obtain ⟨z, hz⟩ := exists_oatom hL p.1.2
    exact (twCell_isAtom p hy hz).unital e

/-! ## The two parts, and subcomplexes in the second place -/

/-- `c ↦ c ⋆ ∅`. -/
def joinInl (K L : DirCx) : Incl K (K.join L) where
  toFun c := ⟨(some c, none), fun h => Option.some_ne_none c (congrArg Prod.fst h)⟩
  inj c c' h := Option.some.inj (congrArg Prod.fst (congrArg Subtype.val h))
  dim_eq c := by
    change K.dim c + 1 + 0 - 1 = K.dim c
    omega
  bd_eq e c c' := by
    change (if (none : Option L.B) = none then K.bd e c c' else 0) +
      (if some c = some c' then L.obd _ none none else 0) = K.bd e c c'
    rw [ite_eq_left rfl, obd_none, ite_self, add_zero]
  closed e c r h := by
    rcases jbd_cases h with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · obtain ⟨⟨a, b⟩, hr⟩ := r
      have hb : none = b := h₁
      cases a with
      | none => exact absurd (by rw [← hb]) hr
      | some a => exact ⟨a, Subtype.ext (Prod.ext rfl hb)⟩
    · exact absurd (obd_none _ _) h₂

/-- `b ↦ ∅ ⋆ b`. -/
def joinInr (K L : DirCx) : Incl L (K.join L) where
  toFun b := ⟨(none, some b), fun h => Option.some_ne_none b (congrArg Prod.snd h)⟩
  inj b b' h := Option.some.inj (congrArg Prod.snd (congrArg Subtype.val h))
  dim_eq b := by
    change 0 + (L.dim b + 1) - 1 = L.dim b
    omega
  bd_eq e b b' := by
    have hf : xor e (decide (Odd (K.odim none))) = e := by
      have hf' : decide (Odd (K.odim none)) = false := rfl
      rw [hf', Bool.xor_false]
    change (if some b = some b' then K.obd e none none else 0) +
      (if (none : Option K.B) = none then L.obd (xor e (decide (Odd (K.odim none)))) (some b)
        (some b') else 0) = L.bd e b b'
    rw [obd_none, ite_self, zero_add, ite_eq_left rfl, hf]
    rfl
  closed e b r h := by
    rcases jbd_cases h with ⟨_, h₂⟩ | ⟨h₁, _⟩
    · exact absurd (obd_none _ _) h₂
    · obtain ⟨⟨a, b'⟩, hr⟩ := r
      have ha : none = a := h₁
      cases b' with
      | none => exact absurd (by rw [← ha]) hr
      | some b' => exact ⟨b', Subtype.ext (Prod.ext ha rfl)⟩

/-- The element `c ⋆ m`. -/
def joinPair {K L : DirCx} (c : K.B) (m : L.B) : (K.join L).B :=
  ⟨(some c, some m), fun h => Option.some_ne_none c (congrArg Prod.fst h)⟩

namespace Incl

variable {L M : DirCx} (i : Incl L M)

/-- An inclusion, with the empty face. -/
def o : Option L.B → Option M.B := Option.map i.toFun

theorem o_inj : Function.Injective i.o := Option.map_injective i.inj

theorem o_refl (b : Option L.B) : (refl L).o b = b := by
  cases b with
  | none => rfl
  | some _ => rfl

theorem o_odim (b : Option L.B) : M.odim (i.o b) = L.odim b := by
  cases b with
  | none => rfl
  | some b => exact congrArg (· + 1) (i.dim_eq b)

theorem o_obd (e : Bool) (p a : Option L.B) : M.obd e (i.o p) (i.o a) = L.obd e p a := by
  cases p with
  | none => exact (obd_none e _).trans (obd_none e a).symm
  | some b =>
    cases a with
    | none =>
      change (if M.dim (i.toFun b) = 0 ∧ e = true then 1 else 0) =
        if L.dim b = 0 ∧ e = true then 1 else 0
      rw [i.dim_eq]
    | some a => exact i.bd_eq e b a

theorem o_closed (e : Bool) (p : Option L.B) (c : Option M.B) (h : M.obd e (i.o p) c ≠ 0) :
    ∃ a, i.o a = c := by
  cases p with
  | none => exact absurd (obd_none e c) h
  | some b =>
    cases c with
    | none => exact ⟨none, rfl⟩
    | some c =>
      obtain ⟨a, ha⟩ := i.closed e b c h
      exact ⟨some a, congrArg some ha⟩

theorem o_eq_none {b : Option L.B} (h : i.o b = none) : b = none := by
  cases b with
  | none => rfl
  | some b => exact absurd h (Option.some_ne_none _)

/-- A subcomplex in the second place of a join. -/
def joinRight (K : DirCx) {L M : DirCx} (i : Incl L M) : Incl (K.join L) (K.join M) where
  toFun q := ⟨(q.1.1, i.o q.1.2), fun h =>
    q.2 (Prod.ext (Prod.mk.inj h).1 (i.o_eq_none (Prod.mk.inj h).2))⟩
  inj q q' h := by
    have h₁ := congrArg Subtype.val h
    have h₂ : ((q.1.1, i.o q.1.2) : Option K.B × Option M.B) = (q'.1.1, i.o q'.1.2) := h₁
    exact Subtype.ext (Prod.ext (Prod.mk.inj h₂).1 (i.o_inj (Prod.mk.inj h₂).2))
  dim_eq q := by
    change K.odim q.1.1 + M.odim (i.o q.1.2) - 1 = K.odim q.1.1 + L.odim q.1.2 - 1
    rw [i.o_odim]
  bd_eq e q q' := by
    change (if i.o q.1.2 = i.o q'.1.2 then K.obd e q.1.1 q'.1.1 else 0) +
      (if q.1.1 = q'.1.1 then M.obd _ (i.o q.1.2) (i.o q'.1.2) else 0) = K.jbd L e q.1 q'.1
    rw [i.o_obd, if_congr i.o_inj.eq_iff rfl rfl]
    rfl
  closed e q r h := by
    obtain ⟨⟨a, c⟩, hr⟩ := r
    have key (b : Option L.B) (hb : i.o b = c) : (⟨(a, c), hr⟩ : (K.join M).B) ∈ Set.range
        (fun q : (K.join L).B => (⟨(q.1.1, i.o q.1.2), fun h =>
          q.2 (Prod.ext (Prod.mk.inj h).1 (i.o_eq_none (Prod.mk.inj h).2))⟩ :
            (K.join M).B)) := by
      refine ⟨⟨(a, b), fun h' => hr ?_⟩, Subtype.ext (Prod.ext rfl hb)⟩
      have h₁ : a = none := congrArg Prod.fst h'
      have h₂ : b = none := congrArg Prod.snd h'
      rw [← hb, h₁, h₂]
      rfl
    rcases jbd_cases h with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · exact key q.1.2 h₁
    · obtain ⟨b, hb⟩ := i.o_closed _ _ _ h₂
      exact key b hb

end Incl

end DirCx

end HenryConjecture641.Lib
