/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lamps on a line, and two matrices that play ping-pong

`Lamp P` is the unrestricted wreath product of a group `P` with the integers: an element is a function
`f : ℤ → P` (the state of the lamps) together with an integer `m` (the shift).
-/

@[expose] public section

set_option autoImplicit false


open Filter

namespace RatioLimit

/-- The unrestricted wreath product of `P` with the integers. -/
@[ext] structure Lamp (P : Type*) where
  /-- the state of the lamps -/
  f : ℤ → P
  /-- the shift -/
  m : ℤ

namespace Lamp

variable {P P' : Type*} [Group P] [Group P']

instance : Mul (Lamp P) := ⟨fun x y => ⟨fun j => x.f j * y.f (j - x.m), x.m + y.m⟩⟩

instance : One (Lamp P) := ⟨⟨fun _ => 1, 0⟩⟩

instance : Inv (Lamp P) := ⟨fun x => ⟨fun j => (x.f (j + x.m))⁻¹, -x.m⟩⟩

@[simp] theorem mul_f (x y : Lamp P) (j : ℤ) : (x * y).f j = x.f j * y.f (j - x.m) := rfl

@[simp] theorem mul_m (x y : Lamp P) : (x * y).m = x.m + y.m := rfl

@[simp] theorem one_f (j : ℤ) : (1 : Lamp P).f j = 1 := rfl

@[simp] theorem one_m : (1 : Lamp P).m = 0 := rfl

@[simp] theorem inv_f (x : Lamp P) (j : ℤ) : (x⁻¹).f j = (x.f (j + x.m))⁻¹ := rfl

@[simp] theorem inv_m (x : Lamp P) : (x⁻¹).m = -x.m := rfl

instance : Group (Lamp P) where
  mul_assoc x y z := by
    ext j
    · simp [mul_assoc, sub_sub]
    · simp [add_assoc]
  one_mul x := by
    ext j
    · simp
    · simp
  mul_one x := by
    ext j
    · simp
    · simp
  inv_mul_cancel x := by
    ext j
    · simp
    · simp

/-- The lamp at the place `i` in the state `u`, all others off. -/
def lam (i : ℤ) : P →* Lamp P where
  toFun u := ⟨fun j => if j = i then u else 1, 0⟩
  map_one' := by
    ext j
    · simp
    · simp
  map_mul' u v := by
    ext j
    · by_cases h : j = i <;> simp [h]
    · simp

theorem lam_f (i : ℤ) (u : P) (j : ℤ) : (lam i u).f j = if j = i then u else 1 := rfl

@[simp] theorem lam_m (i : ℤ) (u : P) : (lam i u).m = 0 := rfl

/-- The shift by `i`. -/
def tz (i : ℤ) : Lamp P := ⟨fun _ => 1, i⟩

@[simp] theorem tz_f (i j : ℤ) : (tz i : Lamp P).f j = 1 := rfl

@[simp] theorem tz_m (i : ℤ) : (tz i : Lamp P).m = i := rfl

theorem tz_pow (n : ℕ) : (tz 1 : Lamp P) ^ n = tz n := by
  induction n with
  | zero => rw [pow_zero]; ext j <;> simp
  | succ n ih => rw [pow_succ, ih]; ext j <;> simp

/-- Conjugation by the shift moves a lamp. -/
theorem conj_lam (n : ℕ) (i : ℤ) (u : P) :
    (tz 1 : Lamp P) ^ n * lam i u * ((tz 1 : Lamp P) ^ n)⁻¹ = lam (i + n) u := by
  rw [tz_pow]
  ext j
  · by_cases h : j = i + n
    · simp [lam_f, h]
    · have h2 : ¬ (j - (n : ℤ) = i) := fun h3 => h (by omega)
      simp [lam_f, h, h2]
  · simp

/-- Lamps at different places commute. -/
theorem lam_comm {i j : ℤ} (h : i ≠ j) (u v : P) : lam i u * lam j v = lam j v * lam i u := by
  ext l
  · by_cases h1 : l = i
    · have h2 : ¬ l = j := fun h3 => h (h1 ▸ h3)
      simp [lam_f, h1, h]
    · by_cases h2 : l = j
      · simp [lam_f, h2, Ne.symm h]
      · simp [lam_f, h1, h2]
  · simp

/-- A homomorphism of the lamp groups. -/
def map (φ : P →* P') : Lamp P →* Lamp P' where
  toFun x := ⟨fun j => φ (x.f j), x.m⟩
  map_one' := by ext j <;> simp
  map_mul' x y := by ext j <;> simp

@[simp] theorem map_f (φ : P →* P') (x : Lamp P) (j : ℤ) : (map φ x).f j = φ (x.f j) := rfl

@[simp] theorem map_m (φ : P →* P') (x : Lamp P) : (map φ x).m = x.m := rfl

theorem map_lam (φ : P →* P') (i : ℤ) (u : P) : map φ (lam i u) = lam i (φ u) := by
  ext j
  · by_cases h : j = i <;> simp [lam_f, h]
  · simp

theorem map_tz (φ : P →* P') (i : ℤ) : map φ (tz i) = tz i := by ext j <;> simp

/-- The elements without shift whose lamps are off outside a finite set. -/
def supp (W : Finset ℤ) : Subgroup (Lamp P) where
  carrier := {x | x.m = 0 ∧ ∀ j ∉ W, x.f j = 1}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by simp [h1, h3], fun j hj => ?_⟩
    simp [h1, h2 j hj, h4 j hj]
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    refine ⟨by simp [h1], fun j hj => ?_⟩
    simp [h1, h2 j hj]

theorem lam_mem_supp {W : Finset ℤ} {i : ℤ} (hi : i ∈ W) (u : P) : lam i u ∈ supp W := by
  show (lam i u).m = 0 ∧ ∀ j ∉ W, (lam i u).f j = 1
  refine ⟨rfl, fun j hj => ?_⟩
  have h : ¬ j = i := fun h => hj (h ▸ hi)
  simp [lam_f, h]

theorem finite_supp [Finite P] (W : Finset ℤ) : Finite (supp W : Subgroup (Lamp P)) := by
  refine Finite.of_injective
    (fun (x : (supp W : Subgroup (Lamp P))) (j : W) => (x : Lamp P).f j) fun x y h => ?_
  obtain ⟨x, hx1, hx2⟩ := x
  obtain ⟨y, hy1, hy2⟩ := y
  refine Subtype.ext (Lamp.ext (funext fun j => ?_) (hx1.trans hy1.symm))
  by_cases hj : j ∈ W
  · exact congrFun h ⟨j, hj⟩
  · exact (hx2 j hj).trans (hy2 j hj).symm

end Lamp

/-! ### The matrices -/

/-- Two by two matrices of determinant one. -/
abbrev SL (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

/-- The matrix that turns slopes `s` into `-1/s`. -/
def Sm : SL ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix that turns slopes `s` into `1/(1-s)`. -/
def Vm : SL ℤ := ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩

/-- The inverse of `Vm`. -/
def Vi : SL ℤ := ⟨!![-1, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

theorem Sm_pow : Sm ^ 4 = 1 := by
  apply Subtype.ext
  show (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1
  simp [pow_succ, Matrix.one_fin_two]

theorem Vm_mul_Vi : Vm * Vi = 1 := by
  apply Subtype.ext
  show (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 1; -1, 0] = 1
  simp [Matrix.one_fin_two]

theorem Vm_pow : Vm ^ 3 = 1 := by
  apply Subtype.ext
  show (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = 1
  simp [pow_succ, Matrix.one_fin_two]

theorem Vm_inv : Vm⁻¹ = Vi := inv_eq_of_mul_eq_one_right Vm_mul_Vi

theorem Sm_mul (A : SL ℤ) : (Sm * A).1 0 0 = -A.1 1 0 ∧ (Sm * A).1 1 0 = A.1 0 0 := by
  have h : (Sm * A).1 = !![0, -1; 1, 0] * A.1 := rfl
  rw [h]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem Vm_mul (A : SL ℤ) :
    (Vm * A).1 0 0 = -A.1 1 0 ∧ (Vm * A).1 1 0 = A.1 0 0 - A.1 1 0 := by
  have h : (Vm * A).1 = !![0, -1; 1, -1] * A.1 := rfl
  rw [h]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

theorem Vi_mul (A : SL ℤ) :
    (Vi * A).1 0 0 = -A.1 0 0 + A.1 1 0 ∧ (Vi * A).1 1 0 = -A.1 0 0 := by
  have h : (Vi * A).1 = !![-1, 1; -1, 0] * A.1 := rfl
  rw [h]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column has finite slope at most zero. -/
def Xs : Set (SL ℤ) := {A | A.1 1 0 ≠ 0 ∧ A.1 0 0 * A.1 1 0 ≤ 0}

theorem Sm_mul_mem {A : SL ℤ} (hA : A ∉ Xs) : Sm * A ∈ Xs := by
  obtain ⟨h1, h2⟩ := Sm_mul A
  have hd := A.2
  rw [Matrix.det_fin_two] at hd
  have h3 : ¬ (A.1 1 0 ≠ 0 ∧ A.1 0 0 * A.1 1 0 ≤ 0) := hA
  show (Sm * A).1 1 0 ≠ 0 ∧ (Sm * A).1 0 0 * (Sm * A).1 1 0 ≤ 0
  rw [h1, h2]
  by_cases hy : A.1 1 0 = 0
  · refine ⟨fun hx => ?_, by rw [hy]; simp⟩
    rw [hx, hy] at hd; simp at hd
  · have h4 : 0 < A.1 0 0 * A.1 1 0 := by
      by_contra h5; exact h3 ⟨hy, not_lt.1 h5⟩
    refine ⟨fun hx => ?_, by nlinarith⟩
    rw [hx] at h4; simp at h4

theorem Vm_mul_not_mem {A : SL ℤ} (hA : A ∈ Xs) : Vm * A ∉ Xs := by
  obtain ⟨h1, h2⟩ := Vm_mul A
  obtain ⟨h3, h4⟩ := hA
  rintro ⟨-, h6⟩
  rw [h1, h2] at h6
  have h7 : 0 < A.1 1 0 ^ 2 := by positivity
  nlinarith

theorem Vi_mul_not_mem {A : SL ℤ} (hA : A ∈ Xs) : Vi * A ∉ Xs := by
  obtain ⟨h1, h2⟩ := Vi_mul A
  obtain ⟨h3, h4⟩ := hA
  rintro ⟨h5, h6⟩
  rw [h2] at h5
  rw [h1, h2] at h6
  have h8 : A.1 0 0 ≠ 0 := fun h => h5 (by rw [h, neg_zero])
  have h7 : 0 < A.1 0 0 ^ 2 := by positivity
  nlinarith

theorem Vm_mul_ne {A B : SL ℤ} (hA : A ∈ Xs) (hB : B ∈ Xs) : Vm * A ≠ Vi * B := by
  intro h
  obtain ⟨h1, h2⟩ := Vm_mul A
  obtain ⟨h1', h2'⟩ := Vi_mul B
  obtain ⟨h3, h4⟩ := hA
  obtain ⟨h5, h6⟩ := hB
  rw [h, h1'] at h1
  rw [h, h2'] at h2
  have e1 : B.1 0 0 = A.1 1 0 - A.1 0 0 := by linarith
  have e2 : B.1 1 0 = -A.1 0 0 := by linarith
  rw [e2] at h5
  rw [e1, e2] at h6
  have h8 : A.1 0 0 ≠ 0 := fun h => h5 (by rw [h, neg_zero])
  have h7 : 0 < A.1 0 0 ^ 2 := by positivity
  nlinarith

/-- Reduction modulo `n`. -/
def red (n : ℕ) : SL ℤ →* SL (ZMod n) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n))

theorem red_apply (n : ℕ) (A : SL ℤ) (i j : Fin 2) : (red n A).1 i j = ((A.1 i j : ℤ) : ZMod n) :=
  rfl

/-- A matrix that is not trivial is not trivial modulo all large `n`. -/
theorem eventually_red_ne {A : SL ℤ} (hA : A ≠ 1) : ∀ᶠ n in atTop, red n A ≠ 1 := by
  have h1 : ∃ i j, A.1 i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    by_contra h
    exact hA (Subtype.ext (Matrix.ext fun i j => by_contra fun h2 => h ⟨i, j, h2⟩))
  obtain ⟨i, j, hij⟩ := h1
  filter_upwards [eventually_gt_atTop
    ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j - A.1 i j).natAbs] with n hn h
  have h2 : ((A.1 i j : ℤ) : ZMod n) = (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod n) := by
    rw [← red_apply, h]
    show (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i j = _
    by_cases h3 : i = j
    · subst h3; simp
    · simp [Matrix.one_apply_ne h3]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  have h3 := Int.natAbs_dvd_natAbs.2 h2
  rw [Int.natAbs_natCast] at h3
  have h4 : 0 < ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j - A.1 i j).natAbs :=
    Int.natAbs_pos.2 (sub_ne_zero.2 (Ne.symm hij))
  exact absurd (Nat.le_of_dvd h4 h3) (not_le.2 hn)

theorem finite_SL (n : ℕ) [NeZero n] : Finite (SL (ZMod n)) := by
  have h : Finite (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
    inferInstanceAs (Finite (Fin 2 → Fin 2 → ZMod n))
  exact Finite.of_injective (fun A : SL (ZMod n) => A.1) Subtype.val_injective

end RatioLimit
