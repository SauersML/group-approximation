/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Contracting/Tree.lean` in the repository
SauersML/group-approximation (commit 223242b42).
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Common

/-!
# Contracting self-similar groups: the group and its copies

Let `A` be a finite set with `N` elements. The letters are the pairs `(i, t)` with `i` in `Fin 5` and `t` in `A`. So
there are five letters for every `t`, and they form the block of `t`. Let `Q` be the finite group of all functions from
`A` to the alternating group on five points: an element of `Q` permutes every block by its own even permutation.

* `rt q` changes the first letter of a word by `q`.
* `mark q` is the *marked copy* of `q`. Behind a first letter `(1, t)` it acts like `rt q`, behind a first letter
  `(0, t)` it acts like `mark q` again, and it changes nothing else.
* `copy t g` does the work of `g` behind the letter `(0, t)`, and `every g` does it behind all `N` letters `(0, t)`.

Every element of `Q` is a commutator, because every even permutation of five points is one (`exists_comm`). So
`every g`, for `g = rt q` or `g = mark q`, is a commutator of two elements of the form `mark a`, `mark b`, conjugated by
elements of `Q`: `every_mark` and `every_rt`. With this `copy t g` is a short product as well: `copy_comm`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace MultispinalGroup

/-! ### Commutators -/

section Comm

variable {P R : Type*} [Group P] [Group R]

/-- The commutator. -/
def comm (a b : P) : P := a * b * a⁻¹ * b⁻¹

theorem map_comm (f : P →* R) (a b : P) : f (comm a b) = comm (f a) (f b) := by
  simp only [comm, map_mul, map_inv]

theorem comm_one (a : P) : comm a 1 = 1 := by
  rw [comm, mul_one, mul_inv_cancel, one_mul, inv_one]

theorem one_comm (b : P) : comm 1 b = 1 := by
  rw [comm, one_mul, inv_one, mul_one, mul_inv_cancel]

end Comm

/-! ### Permutations of words -/

section Words

variable {X : Type}

/-- Keep the first letter `x` of a word and do `h x` behind it. -/
def spreadFun (h : X → Perm (List X)) : List X → List X
  | [] => []
  | x :: w => x :: h x w

/-- Keep the first letter `x` of a word and do `h x` behind it. -/
def spread : (X → Perm (List X)) →* Perm (List X) where
  toFun h :=
    { toFun := spreadFun h
      invFun := spreadFun h⁻¹
      left_inv := fun w => by
        cases w with
        | nil => rfl
        | cons x w => exact congrArg (List.cons x) ((h x).symm_apply_apply w)
      right_inv := fun w => by
        cases w with
        | nil => rfl
        | cons x w => exact congrArg (List.cons x) ((h x).apply_symm_apply w) }
  map_one' := Equiv.ext fun w => by cases w <;> rfl
  map_mul' g h := Equiv.ext fun w => by cases w <;> rfl

theorem spread_cons (h : X → Perm (List X)) (x : X) (w : List X) : spread h (x :: w) = x :: h x w := rfl

/-- Change the first letter of a word. -/
def rootFun (q : Perm X) : List X → List X
  | [] => []
  | x :: w => q x :: w

/-- Change the first letter of a word. -/
def root : Perm X →* Perm (List X) where
  toFun q :=
    { toFun := rootFun q
      invFun := rootFun q⁻¹
      left_inv := fun w => by
        cases w with
        | nil => rfl
        | cons x w => exact congrArg (fun y => y :: w) (q.symm_apply_apply x)
      right_inv := fun w => by
        cases w with
        | nil => rfl
        | cons x w => exact congrArg (fun y => y :: w) (q.apply_symm_apply x) }
  map_one' := Equiv.ext fun w => by cases w <;> rfl
  map_mul' q r := Equiv.ext fun w => by cases w <;> rfl

/-- Conjugation with a change of the first letter moves the places. -/
theorem root_conj (q : Perm X) (h : X → Perm (List X)) :
    root q * spread h * (root q)⁻¹ = spread fun x => h (q⁻¹ x) := by
  refine mul_inv_eq_of_eq_mul (Equiv.ext fun w => ?_)
  cases w with
  | nil => rfl
  | cons x w =>
    exact congrArg (fun y => q x :: h y w) (q.symm_apply_apply x).symm

end Words

/-! ### Even permutations of five points -/

/-- The even permutations of five points. -/
abbrev Alt5 : Type := alternatingGroup (Fin 5)

/-- A product of two transpositions. -/
def two (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Perm (Fin 5) := swap p.1 p.2.1 * swap p.2.2.1 p.2.2.2

/-- Six products of two transpositions. -/
def leftList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 4, 1, 3), (0, 1, 3, 4), (0, 1, 1, 3), (1, 2, 1, 4), (0, 3, 0, 4), (0, 3, 1, 4)]

/-- Fourteen products of two transpositions. -/
def rightList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 3, 1, 2), (2, 3, 3, 4), (1, 2, 2, 3), (2, 3, 2, 4), (0, 1, 1, 2), (0, 2, 1, 4), (0, 2, 0, 4), (1, 2, 2, 4),
    (0, 1, 1, 3), (1, 3, 2, 4), (0, 2, 2, 3), (1, 2, 3, 4), (0, 4, 1, 2), (1, 2, 1, 4)]

theorem sign_leftList : ∀ a ∈ leftList, Perm.sign (two a) = 1 := by decide +kernel

theorem sign_rightList : ∀ b ∈ rightList, Perm.sign (two b) = 1 := by decide +kernel

/-- The commutators of the 6 and the 14 permutations are all 60 even permutations. -/
theorem comm_table : ∀ k : Perm (Fin 5), Perm.sign k = 1 →
    ∃ a ∈ leftList, ∃ b ∈ rightList, two a * two b * (two a)⁻¹ * (two b)⁻¹ = k := by decide +kernel

/-- Every even permutation of five points is a commutator of two even permutations. -/
theorem exists_comm_alt5 (k : Alt5) : ∃ a b : Alt5, comm a b = k := by
  obtain ⟨a, ha, b, hb, h⟩ := comm_table k (Perm.mem_alternatingGroup.1 k.2)
  exact ⟨⟨two a, Perm.mem_alternatingGroup.2 (sign_leftList a ha)⟩,
    ⟨two b, Perm.mem_alternatingGroup.2 (sign_rightList b hb)⟩, Subtype.ext h⟩

/-- The 3-cycle `1 → 2 → 3 → 1`. -/
def turn : Alt5 := ⟨two (1, 2, 2, 3), Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

/-- The 3-cycle `0 → 2 → 1 → 0`. -/
def turnTwo : Alt5 := ⟨two (0, 2, 2, 1), Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

/-- The 3-cycle `0 → 3 → 1 → 0`. -/
def turnThree : Alt5 := ⟨two (0, 3, 3, 1), Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

theorem turn_zero : (turn : Perm (Fin 5))⁻¹ 0 = 0 := by decide +kernel

theorem turn_one : (turn : Perm (Fin 5))⁻¹ 1 ≠ 0 ∧ (turn : Perm (Fin 5))⁻¹ 1 ≠ 1 := by decide +kernel

theorem turnTwo_zero : (turnTwo : Perm (Fin 5))⁻¹ 0 = 1 := by decide +kernel

theorem turnThree_zero : (turnThree : Perm (Fin 5))⁻¹ 0 = 1 := by decide +kernel

theorem turn_apart : ∀ i : Fin 5, i ≠ 0 →
    ((turnTwo : Perm (Fin 5))⁻¹ i ≠ 0 ∧ (turnTwo : Perm (Fin 5))⁻¹ i ≠ 1) ∨
      ((turnThree : Perm (Fin 5))⁻¹ i ≠ 0 ∧ (turnThree : Perm (Fin 5))⁻¹ i ≠ 1) := by decide +kernel

/-! ### The marked copies -/

section Marked

variable {A : Type}

/-- The action of the functions from `A` to `Alt5` on the letters: each block is permuted by its own permutation. -/
def act : (A → Alt5) →* Perm (Fin 5 × A) where
  toFun q :=
    { toFun := fun x => ((q x.2 : Perm (Fin 5)) x.1, x.2)
      invFun := fun x => ((q x.2 : Perm (Fin 5))⁻¹ x.1, x.2)
      left_inv := fun x => Prod.ext ((q x.2 : Perm (Fin 5)).symm_apply_apply x.1) rfl
      right_inv := fun x => Prod.ext ((q x.2 : Perm (Fin 5)).apply_symm_apply x.1) rfl }
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Change the first letter by `q`. -/
def rt : (A → Alt5) →* Perm (List (Fin 5 × A)) := root.comp act

/-- The marked copy of `q`, as a function. -/
def markFun (q : A → Alt5) : List (Fin 5 × A) → List (Fin 5 × A)
  | [] => []
  | x :: w => x :: (if x.1 = 0 then markFun q w else if x.1 = 1 then rt q w else w)

theorem markFun_cons (q : A → Alt5) (x : Fin 5 × A) (w : List (Fin 5 × A)) :
    markFun q (x :: w) = x :: (if x.1 = 0 then markFun q w else if x.1 = 1 then rt q w else w) := rfl

theorem markFun_one : ∀ w : List (Fin 5 × A), markFun 1 w = w
  | [] => rfl
  | x :: w => by
    by_cases h0 : x.1 = 0
    · rw [markFun_cons, ite_eq_left h0, markFun_one w]
    · by_cases h1 : x.1 = 1
      · rw [markFun_cons, ite_eq_right h0, ite_eq_left h1, map_one, Perm.one_apply]
      · rw [markFun_cons, ite_eq_right h0, ite_eq_right h1]

theorem markFun_mul (q r : A → Alt5) : ∀ w : List (Fin 5 × A), markFun (q * r) w = markFun q (markFun r w)
  | [] => rfl
  | x :: w => by
    by_cases h0 : x.1 = 0
    · rw [markFun_cons, markFun_cons, markFun_cons, ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, markFun_mul q r w]
    · by_cases h1 : x.1 = 1
      · rw [markFun_cons, markFun_cons, markFun_cons, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0,
          ite_eq_left h1, ite_eq_left h1,
          ite_eq_left h1, map_mul, Perm.mul_apply]
      · rw [markFun_cons, markFun_cons, markFun_cons, ite_eq_right h0, ite_eq_right h0, ite_eq_right h0,
          ite_eq_right h1, ite_eq_right h1,
          ite_eq_right h1]

/-- The marked copy of `q`: behind `(1, t)` it acts like `rt q`, and behind `(0, t)` like itself. -/
def mark : (A → Alt5) →* Perm (List (Fin 5 × A)) where
  toFun q :=
    { toFun := markFun q
      invFun := markFun q⁻¹
      left_inv := fun w => by rw [← markFun_mul, inv_mul_cancel, markFun_one]
      right_inv := fun w => by rw [← markFun_mul, mul_inv_cancel, markFun_one] }
  map_one' := Equiv.ext fun w => markFun_one w
  map_mul' q r := Equiv.ext fun w => markFun_mul q r w

/-- `g` at the letters `(0, t)`, `h` at the letters `(1, t)`, and nothing at the others. -/
def place (g h : Perm (List (Fin 5 × A))) (x : Fin 5 × A) : Perm (List (Fin 5 × A)) :=
  if x.1 = 0 then g else if x.1 = 1 then h else 1

theorem place_zero (g h : Perm (List (Fin 5 × A))) {x : Fin 5 × A} (h0 : x.1 = 0) : place g h x = g := ite_eq_left h0

theorem place_one (g h : Perm (List (Fin 5 × A))) {x : Fin 5 × A} (h1 : x.1 = 1) : place g h x = h := by
  rw [place, ite_eq_right (by rw [h1]; decide), ite_eq_left h1]

theorem place_else (g h : Perm (List (Fin 5 × A))) {x : Fin 5 × A} (h0 : x.1 ≠ 0) (h1 : x.1 ≠ 1) :
    place g h x = 1 := by
  rw [place, ite_eq_right h0, ite_eq_right h1]

theorem mark_eq (q : A → Alt5) : mark q = spread (place (mark q) (rt q)) := Equiv.ext fun w => by
  cases w with
  | nil => rfl
  | cons x w =>
    show x :: (if x.1 = 0 then markFun q w else if x.1 = 1 then rt q w else w) = x :: place (mark q) (rt q) x w
    by_cases h0 : x.1 = 0
    · rw [ite_eq_left h0, place_zero _ _ h0]
      rfl
    · by_cases h1 : x.1 = 1
      · rw [ite_eq_right h0, ite_eq_left h1, place_one _ _ h1]
      · rw [ite_eq_right h0, ite_eq_right h1, place_else _ _ h0 h1, Perm.one_apply]

theorem rt_conj (q : A → Alt5) (h : Fin 5 × A → Perm (List (Fin 5 × A))) :
    rt q * spread h * (rt q)⁻¹ = spread fun x => h ((q x.2 : Perm (Fin 5))⁻¹ x.1, x.2) := root_conj (act q) h

theorem mark_conj (q r : A → Alt5) : rt q * mark r * (rt q)⁻¹ =
    spread fun x => place (mark r) (rt r) ((q x.2 : Perm (Fin 5))⁻¹ x.1, x.2) :=
  (congrArg (fun m => rt q * m * (rt q)⁻¹) (mark_eq r)).trans (rt_conj q _)

/-- Every function from `A` to `Alt5` is a commutator. -/
theorem exists_comm (q : A → Alt5) : ∃ a b : A → Alt5, comm a b = q := by
  choose a b h using fun t => exists_comm_alt5 (q t)
  exact ⟨a, b, funext h⟩

/-! ### Copying -/

/-- The work of `g` behind all letters `(0, t)`. -/
def every (g : Perm (List (Fin 5 × A))) : Perm (List (Fin 5 × A)) := spread fun x => if x.1 = 0 then g else 1

/-- The marked copy of a commutator, behind all letters `(0, t)`, for 8 letters. -/
theorem every_mark (a b : A → Alt5) :
    every (mark (comm a b)) = comm (mark a) (rt (fun _ => turn) * mark b * (rt fun _ => turn)⁻¹) := by
  have h : ∀ x : Fin 5 × A, (if x.1 = 0 then mark (comm a b) else 1) = comm (place (mark a) (rt a) x)
      (place (mark b) (rt b) ((turn : Perm (Fin 5))⁻¹ x.1, x.2)) := by
    intro x
    by_cases h0 : x.1 = 0
    · have h2 : (turn : Perm (Fin 5))⁻¹ x.1 = 0 := by
        rw [h0]
        exact turn_zero
      rw [ite_eq_left h0, place_zero _ _ h0, place_zero _ _ (x := (_, x.2)) h2, map_comm]
    · rw [ite_eq_right h0]
      by_cases h1 : x.1 = 1
      · have h2 : (turn : Perm (Fin 5))⁻¹ x.1 ≠ 0 ∧ (turn : Perm (Fin 5))⁻¹ x.1 ≠ 1 := by
          rw [h1]
          exact turn_one
        rw [place_else _ _ (x := (_, x.2)) h2.1 h2.2, comm_one]
      · rw [place_else (mark a) (rt a) h0 h1, one_comm]
  calc every (mark (comm a b))
      = spread (comm (place (mark a) (rt a))
          fun x => place (mark b) (rt b) ((turn : Perm (Fin 5))⁻¹ x.1, x.2)) := congrArg (⇑spread) (funext h)
    _ = comm (spread (place (mark a) (rt a)))
          (spread fun x => place (mark b) (rt b) ((turn : Perm (Fin 5))⁻¹ x.1, x.2)) := map_comm _ _ _
    _ = _ := congrArg₂ comm (mark_eq a).symm (mark_conj (fun _ => turn) b).symm

/-- A commutator in `Q`, behind all letters `(0, t)`, for 12 letters. -/
theorem every_rt (a b : A → Alt5) : every (rt (comm a b)) =
    comm (rt (fun _ => turnTwo) * mark a * (rt fun _ => turnTwo)⁻¹)
      (rt (fun _ => turnThree) * mark b * (rt fun _ => turnThree)⁻¹) := by
  have h : ∀ x : Fin 5 × A, (if x.1 = 0 then rt (comm a b) else 1) =
      comm (place (mark a) (rt a) ((turnTwo : Perm (Fin 5))⁻¹ x.1, x.2))
        (place (mark b) (rt b) ((turnThree : Perm (Fin 5))⁻¹ x.1, x.2)) := by
    intro x
    by_cases h0 : x.1 = 0
    · have h2 : (turnTwo : Perm (Fin 5))⁻¹ x.1 = 1 := by
        rw [h0]
        exact turnTwo_zero
      have h3 : (turnThree : Perm (Fin 5))⁻¹ x.1 = 1 := by
        rw [h0]
        exact turnThree_zero
      rw [ite_eq_left h0, place_one (mark a) (rt a) (x := (_, x.2)) h2, place_one (mark b) (rt b) (x := (_, x.2)) h3,
        map_comm]
    · rw [ite_eq_right h0]
      rcases turn_apart x.1 h0 with h1 | h1
      · rw [place_else (mark a) (rt a) (x := (_, x.2)) h1.1 h1.2, one_comm]
      · rw [place_else (mark b) (rt b) (x := (_, x.2)) h1.1 h1.2, comm_one]
  calc every (rt (comm a b))
      = spread (comm (fun x => place (mark a) (rt a) ((turnTwo : Perm (Fin 5))⁻¹ x.1, x.2))
          fun x => place (mark b) (rt b) ((turnThree : Perm (Fin 5))⁻¹ x.1, x.2)) := congrArg (⇑spread) (funext h)
    _ = comm (spread fun x => place (mark a) (rt a) ((turnTwo : Perm (Fin 5))⁻¹ x.1, x.2))
          (spread fun x => place (mark b) (rt b) ((turnThree : Perm (Fin 5))⁻¹ x.1, x.2)) := map_comm _ _ _
    _ = _ := congrArg₂ comm (mark_conj (fun _ => turnTwo) a).symm (mark_conj (fun _ => turnThree) b).symm

variable [DecidableEq A]

/-- The work of `g` behind the letter `(0, t)`. -/
def copy (t : A) : Perm (List (Fin 5 × A)) →* Perm (List (Fin 5 × A)) :=
  spread.comp (MonoidHom.mulSingle (fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t))

theorem copy_apply (t : A) (g : Perm (List (Fin 5 × A))) :
    copy t g = spread (Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) g) := rfl

/-- The function that is `1` at `t` and moves the point `0` in all other blocks. -/
def away (t : A) : A → Alt5 := fun s => if s = t then 1 else turnTwo

/-- One copy of a commutator is a commutator of copies at all places. -/
theorem copy_comm (t : A) (g h : Perm (List (Fin 5 × A))) :
    copy t (comm g h) = comm (every g) (rt (away t) * every h * (rt (away t))⁻¹) := by
  have key : ∀ x : Fin 5 × A,
      Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) (comm g h) x =
        comm (if x.1 = 0 then g else 1) (if (away t x.2 : Perm (Fin 5))⁻¹ x.1 = 0 then h else 1) := by
    rintro ⟨i, s⟩
    by_cases hi : i = 0
    · subst hi
      by_cases hs : s = t
      · subst hs
        have h2 : away s s = 1 := ite_eq_left rfl
        have h1 : (away s s : Perm (Fin 5))⁻¹ 0 = 0 := congrArg (fun k : Alt5 => (k : Perm (Fin 5))⁻¹ 0) h2
        rw [Pi.mulSingle_eq_same, ite_eq_left rfl, ite_eq_left h1]
      · have h2 : away t s = turnTwo := ite_eq_right hs
        have h1 : (away t s : Perm (Fin 5))⁻¹ 0 ≠ 0 := by
          rw [h2, turnTwo_zero]
          decide
        rw [Pi.mulSingle_eq_of_ne fun h' => hs (Prod.mk.inj h').2, ite_eq_right h1, comm_one]
    · rw [Pi.mulSingle_eq_of_ne fun h' => hi (Prod.mk.inj h').1, ite_eq_right (show ¬(i, s).1 = 0 from hi), one_comm]
  calc copy t (comm g h)
      = spread (comm (fun x : Fin 5 × A => if x.1 = 0 then g else 1)
          fun x => if (away t x.2 : Perm (Fin 5))⁻¹ x.1 = 0 then h else 1) := congrArg (⇑spread) (funext key)
    _ = comm (spread fun x : Fin 5 × A => if x.1 = 0 then g else 1)
          (spread fun x => if (away t x.2 : Perm (Fin 5))⁻¹ x.1 = 0 then h else 1) := map_comm _ _ _
    _ = _ := congrArg₂ comm rfl (rt_conj (away t) fun x => if x.1 = 0 then h else 1).symm

/-! ### Independent copies at all places -/

omit [DecidableEq A] in
/-- The work of `σ (k t)` behind the letter `(0, t)`, for all `t` at once. -/
def copies (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) : (A → A → Alt5) →* Perm (List (Fin 5 × A)) :=
  spread.comp
    { toFun := fun k x => if x.1 = 0 then σ (k x.2) else 1
      map_one' := funext fun x => by
        show (if x.1 = 0 then σ 1 else 1) = 1
        rw [map_one, ite_self]
      map_mul' := fun k l => funext fun x => by
        show (if x.1 = 0 then σ (k x.2 * l x.2) else 1) =
          (if x.1 = 0 then σ (k x.2) else 1) * (if x.1 = 0 then σ (l x.2) else 1)
        by_cases h : x.1 = 0
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, map_mul]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, mul_one] }

omit [DecidableEq A] in
theorem copies_const (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) (q : A → Alt5) :
    copies σ (fun _ => q) = every (σ q) := rfl

theorem copies_single (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) (t : A) (q : A → Alt5) :
    copies σ (Pi.mulSingle (M := fun _ : A => A → Alt5) t q) = copy t (σ q) := by
  refine congrArg (⇑spread) (funext ?_)
  rintro ⟨i, s⟩
  show (if i = 0 then σ (Pi.mulSingle (M := fun _ : A => A → Alt5) t q s) else 1) =
    Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) (σ q) (i, s)
  by_cases hi : i = 0
  · subst hi
    by_cases hs : s = t
    · subst hs
      rw [ite_eq_left rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [ite_eq_left rfl, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne fun h' => hs (Prod.mk.inj h').2, map_one]
  · rw [ite_eq_right hi, Pi.mulSingle_eq_of_ne fun h' => hi (Prod.mk.inj h').1]

/-- A copy at the place `t` commutes with copies at other places. -/
theorem copy_commute (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) (t : A) (g : Perm (List (Fin 5 × A)))
    (k : A → A → Alt5) (hk : k t = 1) : copy t g * copies σ k = copies σ k * copy t g := by
  have key : ∀ x : Fin 5 × A,
      Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) g x * (if x.1 = 0 then σ (k x.2) else 1) =
        (if x.1 = 0 then σ (k x.2) else 1) *
          Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) g x := by
    intro x
    by_cases hx : x = (0, t)
    · subst hx
      rw [ite_eq_left rfl, hk, map_one, mul_one, one_mul]
    · rw [Pi.mulSingle_eq_of_ne hx, mul_one, one_mul]
  calc copy t g * copies σ k
      = spread (Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) g *
          fun x => if x.1 = 0 then σ (k x.2) else 1) := (map_mul spread _ _).symm
    _ = spread ((fun x => if x.1 = 0 then σ (k x.2) else 1) *
          Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) g) := congrArg (⇑spread) (funext key)
    _ = copies σ k * copy t g := map_mul spread _ _

end Marked

end MultispinalGroup
