/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Tower
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Stacks as integers, and letters that act on them

A finite family of stacks with letters from a finite alphabet `A`, together with one integer counter
`m`, is written as a family of integers `pos m L`.  A stack is read as a number in base
`card A + 1` without the digit `0` (`enc`).  To put a letter on a stack is then an affine map of its
number, `u ↦ (card A + 1) u + digit a`, and so is to test that the stack is empty: a multiple of
`card A + 1` is the number of a stack only if the stack is empty (`enc_eq_nil`).

Let `Sem p m L` be a property of a place `p`, a counter and a family of stacks, and `region Sem` the
set of all points `(p, pos m L)` with this property.  This file translates simple equivalences
between values of `Sem` into good letters for `region Sem` (`step_put`, `step_nil`, `step_act`).
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows
namespace StackMachine

open Function

/-! ## Stacks as integers -/

section Lists

variable {A : Type} [Fintype A]

/-- The digit of a letter, a number from `1` to `card A`. -/
noncomputable def digit (a : A) : ℕ := (Fintype.equivFin A a : ℕ) + 1

theorem digit_le (a : A) : digit a ≤ Fintype.card A := (Fintype.equivFin A a).isLt

theorem digit_le_cast (a : A) : (digit a : ℤ) ≤ Fintype.card A := by
  exact_mod_cast digit_le a

theorem one_le_digit (a : A) : (1 : ℤ) ≤ digit a := by
  have h : 1 ≤ digit a := Nat.succ_le_succ (Nat.zero_le _)
  exact_mod_cast h

theorem digit_injective : Function.Injective (digit : A → ℕ) := by
  intro a b h
  have h' : (Fintype.equivFin A a : ℕ) + 1 = (Fintype.equivFin A b : ℕ) + 1 := h
  exact (Fintype.equivFin A).injective (Fin.ext (by omega))

/-- The number of a stack. -/
noncomputable def enc : List A → ℤ
  | [] => 0
  | a :: l => ((Fintype.card A : ℤ) + 1) * enc l + digit a

/-- The affine map `u ↦ (a + 1) u + b` with coefficients `x = (a, b)`. -/
def act (x : ℕ × ℕ) (u : ℤ) : ℤ := ((x.1 : ℤ) + 1) * u + x.2

theorem act_id (u : ℤ) : act (0, 0) u = u := by
  simp [act]

/-- Put a letter on a stack, or nothing. -/
def put : Option A → List A → List A
  | none, l => l
  | some a, l => a :: l

/-- The coefficients of `put`. -/
noncomputable def num : Option A → ℕ × ℕ
  | none => (0, 0)
  | some a => (Fintype.card A, digit a)

theorem enc_put (w : Option A) (l : List A) : enc (put w l) = act (num w) (enc l) := by
  cases w with
  | none => exact (act_id _).symm
  | some a => rfl

/-- A multiple of `c + 1` between `-c` and `c` is zero. -/
theorem eq_zero_of_small {c x d : ℤ} (hc : 0 ≤ c) (h : (c + 1) * x = d) (h1 : -c ≤ d)
    (h2 : d ≤ c) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h3 : 0 ≤ (c + 1) * (-1 - x) := mul_nonneg (by linarith) (by omega)
    have h4 : (c + 1) * (-1 - x) = -(c + 1) - d := by
      rw [← h]
      ring
    linarith
  · exact hx
  · have h3 : 0 ≤ (c + 1) * (x - 1) := mul_nonneg (by linarith) (by omega)
    have h4 : (c + 1) * (x - 1) = d - (c + 1) := by
      rw [← h]
      ring
    linarith

/-- If the number of a stack is a multiple of `card A + 1`, the stack is empty. -/
theorem enc_eq_nil {l : List A} {u : ℤ} (h : enc l = act (Fintype.card A, 0) u) :
    l = [] ∧ u = 0 := by
  have hc : (0 : ℤ) ≤ Fintype.card A := Int.natCast_nonneg _
  cases l with
  | nil =>
    refine ⟨rfl, eq_zero_of_small hc (d := 0) ?_ (by linarith) hc⟩
    have h1 : (0 : ℤ) = ((Fintype.card A : ℤ) + 1) * u + ((0 : ℕ) : ℤ) := h
    rw [Nat.cast_zero, add_zero] at h1
    exact h1.symm
  | cons a l =>
    exfalso
    have h1 : ((Fintype.card A : ℤ) + 1) * enc l + digit a =
        ((Fintype.card A : ℤ) + 1) * u + ((0 : ℕ) : ℤ) := h
    rw [Nat.cast_zero, add_zero] at h1
    have h2 := digit_le_cast a
    have h3 := one_le_digit a
    have h4 : ((Fintype.card A : ℤ) + 1) * (u - enc l) = digit a := by
      rw [mul_sub, ← h1]
      ring
    have h5 := eq_zero_of_small hc h4 (by linarith) h2
    rw [h5, mul_zero] at h4
    linarith

/-- If the number of a stack is `act (num w) u`, then `w` lies on the stack, above a stack with
number `u`. -/
theorem enc_eq_act {w : Option A} {l : List A} {u : ℤ} (h : enc l = act (num w) u) :
    ∃ l₀, l = put w l₀ ∧ enc l₀ = u := by
  have hc : (0 : ℤ) ≤ Fintype.card A := Int.natCast_nonneg _
  cases w with
  | none => exact ⟨l, rfl, h.trans (act_id u)⟩
  | some a =>
    have ha := digit_le_cast a
    have ha' := one_le_digit a
    cases l with
    | nil =>
      exfalso
      have h1 : (0 : ℤ) = ((Fintype.card A : ℤ) + 1) * u + digit a := h
      have h2 := eq_zero_of_small hc (x := -u) (d := digit a) (by linarith) (by linarith) ha
      rw [neg_eq_zero.mp h2, mul_zero] at h1
      linarith
    | cons b l =>
      have h1 : ((Fintype.card A : ℤ) + 1) * enc l + digit b =
          ((Fintype.card A : ℤ) + 1) * u + digit a := h
      have hb := digit_le_cast b
      have hb' := one_le_digit b
      have h2 : ((Fintype.card A : ℤ) + 1) * (enc l - u) = (digit a : ℤ) - digit b := by
        rw [mul_sub]
        linarith
      have h3 := eq_zero_of_small hc h2 (by linarith) (by linarith)
      rw [h3, mul_zero] at h2
      have h4 : digit a = digit b := by
        have h5 : (digit a : ℤ) = digit b := by linarith
        exact_mod_cast h5
      exact ⟨l, congrArg (· :: l) (digit_injective h4.symm), by linarith⟩

theorem enc_injective : Function.Injective (enc : List A → ℤ) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    have h1 : enc l' = act (Fintype.card A, 0) 0 := by
      rw [← h]
      simp [enc, act]
    exact (enc_eq_nil h1).1.symm
  | cons a l ih =>
    intro l' h
    obtain ⟨l₀, h1, h2⟩ := enc_eq_act (w := some a) (l := l') (u := enc l) h.symm
    rw [h1, ih h2.symm]
    rfl

end Lists

/-! ## Families of stacks with a counter -/

section Positions

variable {A K : Type} [Fintype A]

/-- The integers of a family of stacks, together with the counter `m` at the index `none`. -/
noncomputable def pos (m : ℤ) (L : K → List A) : Option K → ℤ
  | none => m
  | some k => enc (L k)

theorem pos_injective {m m' : ℤ} {L L' : K → List A} (h : pos m L = pos m' L') :
    m = m' ∧ L = L' :=
  ⟨congrFun h none, funext fun k ↦ enc_injective (congrFun h (some k))⟩

variable [DecidableEq K]

theorem update_pos_some (m : ℤ) (L : K → List A) (k : K) (l : List A) :
    update (pos m L) (some k) (enc l) = pos m (update L k l) := by
  funext j
  cases j with
  | none =>
    rw [update_of_ne (Option.some_ne_none k).symm]
    rfl
  | some j =>
    by_cases h : j = k
    · rw [h, update_self]
      change enc l = enc (update L k l k)
      rw [update_self]
    · rw [update_of_ne fun h' ↦ h (Option.some_injective _ h')]
      change enc (L j) = enc (update L k l j)
      rw [update_of_ne h]

theorem update_pos_none (m m' : ℤ) (L : K → List A) : update (pos m L) none m' = pos m' L := by
  funext j
  cases j with
  | none =>
    rw [update_self]
    rfl
  | some j =>
    rw [update_of_ne (Option.some_ne_none j)]
    rfl

theorem update_pos_put (m : ℤ) (L : K → List A) (k : K) (w : Option A) :
    update (pos m L) (some k) (act (num w) (pos m L (some k))) =
      pos m (update L k (put w (L k))) := by
  rw [← update_pos_some, enc_put]
  rfl

end Positions

/-! ## Affine letters for families of integers -/

section Moves

variable {Q I : Type} [DecidableEq I]

/-- Multiply the coordinate `i` by `a + 1`. -/
def scale (i : I) (a : ℕ) : (I → ℤ) →+ (I → ℤ) where
  toFun S j := if j = i then ((a : ℤ) + 1) * S j else S j
  map_zero' := by
    funext j
    simp
  map_add' S S' := by
    funext j
    by_cases h : j = i
    · simp [h, mul_add]
    · simp [h]

theorem scale_apply (i : I) (a : ℕ) (S : I → ℤ) (j : I) :
    scale i a S j = if j = i then ((a : ℤ) + 1) * S j else S j := rfl

theorem scale_injective (i : I) (a : ℕ) : Function.Injective (scale i a) := by
  intro S S' h
  funext j
  have h1 := congrFun h j
  rw [scale_apply, scale_apply] at h1
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj] at h1
    exact mul_left_cancel₀ (by omega : (a : ℤ) + 1 ≠ 0) h1
  · rwa [ite_eq_right hj, ite_eq_right hj] at h1

theorem toMultiplicative_scale_injective (i : I) (a : ℕ) :
    Function.Injective (AddMonoidHom.toMultiplicative (scale i a)) := by
  intro S S' h
  have h1 : scale i a (Multiplicative.toAdd S) = scale i a (Multiplicative.toAdd S') := h
  exact Multiplicative.toAdd.injective (scale_injective i a h1)

/-- The letter that replaces the coordinate `act x u` with index `i` by `act x' u` and moves from
the place `p` to the place `p'`. -/
def move (p p' : Q) (i : I) (x x' : ℕ × ℕ) : Letter Q (Multiplicative (I → ℤ)) where
  p := p
  s := Multiplicative.ofAdd (Pi.single i (x.2 : ℤ) : I → ℤ)
  e := AddMonoidHom.toMultiplicative (scale i x.1)
  inj := toMultiplicative_scale_injective i x.1
  p' := p'
  s' := Multiplicative.ofAdd (Pi.single i (x'.2 : ℤ) : I → ℤ)
  e' := AddMonoidHom.toMultiplicative (scale i x'.1)
  inj' := toMultiplicative_scale_injective i x'.1

theorem scale_mul_single (i : I) (x : ℕ × ℕ) (S : I → ℤ) :
    AddMonoidHom.toMultiplicative (scale i x.1) (Multiplicative.ofAdd S) *
        Multiplicative.ofAdd (Pi.single i (x.2 : ℤ) : I → ℤ) =
      Multiplicative.ofAdd (update S i (act x (S i))) := by
  refine congrArg Multiplicative.ofAdd
    (a₁ := scale i x.1 S + (Pi.single i (x.2 : ℤ) : I → ℤ)) (funext fun j ↦ ?_)
  rw [Pi.add_apply, scale_apply]
  by_cases h : j = i
  · rw [h, ite_eq_left rfl, Pi.single_eq_same, update_self]
    rfl
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, update_of_ne h, add_zero]

theorem move_good {p p' : Q} {i : I} {x x' : ℕ × ℕ} {T : Set (Q × Multiplicative (I → ℤ))}
    (h : ∀ S : I → ℤ, (p, Multiplicative.ofAdd (update S i (act x (S i)))) ∈ T ↔
      (p', Multiplicative.ofAdd (update S i (act x' (S i)))) ∈ T) :
    (move p p' i x x').Good T := by
  intro u
  have h1 := h (Multiplicative.toAdd u)
  rw [← scale_mul_single, ← scale_mul_single] at h1
  exact h1

theorem move_moves (p p' : Q) (i : I) (x x' : ℕ × ℕ) (S : I → ℤ) :
    (move p p' i x x').Moves (p, Multiplicative.ofAdd (update S i (act x (S i))))
      (p', Multiplicative.ofAdd (update S i (act x' (S i)))) :=
  ⟨Multiplicative.ofAdd S, congrArg (Prod.mk p) (scale_mul_single i x S).symm,
    congrArg (Prod.mk p') (scale_mul_single i x' S).symm⟩

/-- `y` goes to `z` by a good letter with coefficients less than `N`. -/
def Step (T : Set (Q × Multiplicative (I → ℤ))) (N : ℕ) (y z : Q × Multiplicative (I → ℤ)) :
    Prop :=
  ∃ (p p' : Q) (i : I) (x x' : ℕ × ℕ), (x.1 < N ∧ x.2 < N) ∧ (x'.1 < N ∧ x'.2 < N) ∧
    (move p p' i x x').Good T ∧ (move p p' i x x').Moves y z

/-- There are finitely many letters with coefficients less than `N`. -/
theorem exists_letters [Finite Q] [Finite I] (T : Set (Q × Multiplicative (I → ℤ))) (N : ℕ) :
    ∃ l : List (Letter Q (Multiplicative (I → ℤ))), (∀ r ∈ l, r.Good T) ∧
      ∀ y z, Step T N y z → ∃ r ∈ l, r.Moves y z := by
  let f : Q × Q × I × (Fin N × Fin N) × (Fin N × Fin N) → Letter Q (Multiplicative (I → ℤ)) :=
    fun c ↦ move c.1 c.2.1 c.2.2.1 (c.2.2.2.1.1, c.2.2.2.1.2) (c.2.2.2.2.1, c.2.2.2.2.2)
  have hf : {r | r ∈ Set.range f ∧ r.Good T}.Finite := (Set.finite_range f).subset fun _ h ↦ h.1
  refine ⟨hf.toFinset.toList, fun r hr ↦ (hf.mem_toFinset.mp (Finset.mem_toList.mp hr)).2, ?_⟩
  rintro y z ⟨p, p', i, x, x', hx, hx', hg, hm⟩
  refine ⟨move p p' i x x', Finset.mem_toList.mpr (hf.mem_toFinset.mpr ⟨?_, hg⟩), hm⟩
  exact ⟨(p, p', i, (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩), (⟨x'.1, hx'.1⟩, ⟨x'.2, hx'.2⟩)), rfl⟩

end Moves

/-! ## Good letters from equivalences -/

section Region

variable {A K Q : Type} [Fintype A] (Sem : Q → ℤ → (K → List A) → Prop)

/-- The point of a place, a counter and a family of stacks. -/
noncomputable def point (p : Q) (m : ℤ) (L : K → List A) : Q × Multiplicative (Option K → ℤ) :=
  (p, Multiplicative.ofAdd (pos m L))

/-- The points with the property `Sem`. -/
def region : Set (Q × Multiplicative (Option K → ℤ)) :=
  {y | ∃ p m L, y = point p m L ∧ Sem p m L}

variable {Sem}

theorem mem_region {p : Q} {S : Option K → ℤ} :
    (p, Multiplicative.ofAdd S) ∈ region Sem ↔ ∃ m L, S = pos m L ∧ Sem p m L := by
  constructor
  · rintro ⟨p', m, L, h, h'⟩
    have h1 : p = p' := congrArg Prod.fst h
    have h2 : S = pos m L := Multiplicative.ofAdd.injective (congrArg Prod.snd h)
    rw [← h1] at h'
    exact ⟨m, L, h2, h'⟩
  · rintro ⟨m, L, rfl, h⟩
    exact ⟨p, m, L, rfl, h⟩

theorem point_mem_region {p : Q} {m : ℤ} {L : K → List A} :
    point p m L ∈ region Sem ↔ Sem p m L := by
  refine mem_region.trans ⟨?_, fun h ↦ ⟨m, L, rfl, h⟩⟩
  rintro ⟨m', L', h, h'⟩
  obtain ⟨h1, h2⟩ := pos_injective h
  rwa [h1, h2]

variable [DecidableEq K]

theorem mem_region_put {p : Q} {S : Option K → ℤ} {k : K} {w : Option A} :
    (p, Multiplicative.ofAdd (update S (some k) (act (num w) (S (some k))))) ∈ region Sem ↔
      ∃ m L, S = pos m L ∧ Sem p m (update L k (put w (L k))) := by
  rw [mem_region]
  constructor
  · rintro ⟨m, L, h, h'⟩
    have h1 : act (num w) (S (some k)) = enc (L k) := by
      have h2 := congrFun h (some k)
      rw [update_self] at h2
      exact h2
    obtain ⟨l₀, h3, h4⟩ := enc_eq_act h1.symm
    refine ⟨m, update L k l₀, ?_, ?_⟩
    · rw [← update_pos_some, ← h, update_idem, h4, update_eq_self]
    · rw [update_self, update_idem, ← h3, update_eq_self]
      exact h'
  · rintro ⟨m, L, rfl, h⟩
    exact ⟨m, _, update_pos_put m L k w, h⟩

theorem mem_region_nil {p : Q} {S : Option K → ℤ} {k : K} :
    (p, Multiplicative.ofAdd (update S (some k) (act (Fintype.card A, 0) (S (some k))))) ∈
        region Sem ↔ ∃ m L, S = pos m L ∧ L k = [] ∧ Sem p m L := by
  rw [mem_region]
  constructor
  · rintro ⟨m, L, h, h'⟩
    have h1 : act (Fintype.card A, 0) (S (some k)) = enc (L k) := by
      have h2 := congrFun h (some k)
      rw [update_self] at h2
      exact h2
    obtain ⟨h3, h4⟩ := enc_eq_nil h1.symm
    refine ⟨m, L, ?_, h3, h'⟩
    have h5 : act (Fintype.card A, 0) (S (some k)) = S (some k) := by
      rw [h1, h3, h4]
      rfl
    rw [← h, h5, update_eq_self]
  · rintro ⟨m, L, rfl, hk, h⟩
    refine ⟨m, L, ?_, h⟩
    have h4 : pos m L (some k) = 0 := by
      change enc (L k) = 0
      rw [hk]
      rfl
    have h5 : act (Fintype.card A, 0) (pos m L (some k)) = pos m L (some k) := by
      rw [h4]
      simp [act]
    rw [h5, update_eq_self]

theorem mem_region_act {p : Q} {S : Option K → ℤ} {x : ℕ × ℕ} :
    (p, Multiplicative.ofAdd (update S none (act x (S none)))) ∈ region Sem ↔
      ∃ m L, S = pos m L ∧ Sem p (act x m) L := by
  rw [mem_region]
  constructor
  · rintro ⟨m, L, h, h'⟩
    have h1 : act x (S none) = m := by
      have h2 := congrFun h none
      rw [update_self] at h2
      exact h2
    refine ⟨S none, L, ?_, ?_⟩
    · rw [← update_pos_none m, ← h, update_idem, update_eq_self]
    · rwa [h1]
  · rintro ⟨m, L, rfl, h⟩
    exact ⟨act x m, L, update_pos_none m _ L, h⟩

/-- The bound for the coefficients of the letters. -/
def bound (A : Type) [Fintype A] : ℕ := Fintype.card A + 2

theorem num_lt (w : Option A) : (num w).1 < bound A ∧ (num w).2 < bound A := by
  cases w with
  | none => exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩
  | some a =>
    exact ⟨Nat.lt_add_of_pos_right Nat.two_pos,
      lt_of_le_of_lt (digit_le a) (Nat.lt_add_of_pos_right Nat.two_pos)⟩

/-- Replace the letter `w` on the top of the stack `k` by `w'`. -/
theorem step_put {p p' : Q} (k : K) (w w' : Option A)
    (h : ∀ m L, Sem p m (update L k (put w (L k))) ↔ Sem p' m (update L k (put w' (L k))))
    (m : ℤ) {L : K → List A} {l : List A} (hL : L k = put w l) :
    Step (region Sem) (bound A) (point p m L) (point p' m (update L k (put w' l))) := by
  refine ⟨p, p', some k, num w, num w', num_lt w, num_lt w', move_good fun S ↦ ?_, ?_⟩
  · rw [mem_region_put, mem_region_put]
    exact exists_congr fun m ↦ exists_congr fun L ↦ and_congr_right fun _ ↦ h m L
  · have h1 := move_moves p p' (some k) (num w) (num w') (pos m (update L k l))
    rw [update_pos_put, update_pos_put, update_idem, update_idem, update_self, ← hL,
      update_eq_self] at h1
    exact h1

/-- Test that the stack `k` is empty. -/
theorem step_nil {p p' : Q} (k : K) (h : ∀ m L, L k = [] → (Sem p m L ↔ Sem p' m L))
    (m : ℤ) {L : K → List A} (hL : L k = []) :
    Step (region Sem) (bound A) (point p m L) (point p' m L) := by
  have hb : Fintype.card A < bound A ∧ 0 < bound A :=
    ⟨Nat.lt_add_of_pos_right Nat.two_pos, Nat.succ_pos _⟩
  refine ⟨p, p', some k, (Fintype.card A, 0), (Fintype.card A, 0), hb, hb,
    move_good fun S ↦ ?_, ?_⟩
  · rw [mem_region_nil, mem_region_nil]
    exact exists_congr fun m ↦ exists_congr fun L ↦ and_congr_right fun _ ↦
      and_congr_right fun hk ↦ h m L hk
  · have h1 := move_moves p p' (some k) (Fintype.card A, 0) (Fintype.card A, 0) (pos m L)
    have h4 : pos m L (some k) = 0 := by
      change enc (L k) = 0
      rw [hL]
      rfl
    have h5 : act (Fintype.card A, 0) (pos m L (some k)) = pos m L (some k) := by
      rw [h4]
      simp [act]
    rw [h5, update_eq_self] at h1
    exact h1

/-- Change the counter. -/
theorem step_act {p p' : Q} (x x' : ℕ × ℕ) (hx : x.1 < 2 ∧ x.2 < 2) (hx' : x'.1 < 2 ∧ x'.2 < 2)
    (h : ∀ m L, Sem p (act x m) L ↔ Sem p' (act x' m) L) (m : ℤ) (L : K → List A) :
    Step (region Sem) (bound A) (point p (act x m) L) (point p' (act x' m) L) := by
  have hb : 2 ≤ bound A := Nat.le_add_left _ _
  refine ⟨p, p', none, x, x', ⟨hx.1.trans_le hb, hx.2.trans_le hb⟩,
    ⟨hx'.1.trans_le hb, hx'.2.trans_le hb⟩, move_good fun S ↦ ?_, ?_⟩
  · rw [mem_region_act, mem_region_act]
    exact exists_congr fun m ↦ exists_congr fun L ↦ and_congr_right fun _ ↦ h m L
  · have h1 := move_moves p p' none x x' (pos m L)
    rw [update_pos_none, update_pos_none] at h1
    exact h1

/-- Change only the place. -/
theorem step_same {p p' : Q} (h : ∀ m L, Sem p m L ↔ Sem p' m L) (m : ℤ) (L : K → List A) :
    Step (region Sem) (bound A) (point p m L) (point p' m L) := by
  have h1 := step_act (Sem := Sem) (p := p) (p' := p') (0, 0) (0, 0) ⟨Nat.two_pos, Nat.two_pos⟩
    ⟨Nat.two_pos, Nat.two_pos⟩ (fun m L ↦ by rw [act_id]; exact h m L) m L
  rwa [act_id] at h1

end Region

/-! ## The group of families of integers -/

/-- The group of families of integers with a finite index set is finitely presented. -/
theorem isFinitelyPresented_int (I : Type) [Finite I] :
    Group.IsFinitelyPresented (Multiplicative (I → ℤ)) := by
  refine Finite.induction_empty_option
    (P := fun I ↦ Group.IsFinitelyPresented (Multiplicative (I → ℤ))) ?_ ?_ ?_ I
  · intro α β e h
    have : Group.IsFinitelyPresented (Multiplicative (α → ℤ)) := h
    let f : (α → ℤ) ≃+ (β → ℤ) :=
      { Equiv.arrowCongr e (Equiv.refl ℤ) with map_add' := fun _ _ ↦ rfl }
    exact Group.IsFinitelyPresented.equiv (AddEquiv.toMultiplicative f)
  · have : Finite (Multiplicative (PEmpty.{1} → ℤ)) :=
      inferInstanceAs (Finite (PEmpty.{1} → ℤ))
    infer_instance
  · intro α _ h
    have : Group.IsFinitelyPresented (Multiplicative (α → ℤ)) := h
    let f : (Option α → ℤ) ≃+ ℤ × (α → ℤ) :=
      { toFun := fun S ↦ (S none, fun a ↦ S (some a))
        invFun := fun x o ↦ o.elim x.1 x.2
        left_inv := fun S ↦ funext fun o ↦ by cases o <;> rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have : Group.IsFinitelyPresented (Multiplicative ℤ × Multiplicative (α → ℤ)) :=
      ProductFinitePresentation.instProd
    exact Group.IsFinitelyPresented.equiv
      ((AddEquiv.toMultiplicative f).trans (MulEquiv.prodMultiplicative ℤ (α → ℤ))).symm

end StackMachine
end FiniteShadows
end ComputableFiniteQuotients
