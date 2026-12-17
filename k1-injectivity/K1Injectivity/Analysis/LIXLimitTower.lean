/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The algebraic colimit of a tower of C⋆-algebras -/

@[expose] public section

namespace K1Injectivity

namespace LIX

universe u

/-- A tower of unital C⋆-algebras: an algebra at each level and an isometric unital
⋆-homomorphism from each level to the next.  Isometry is the honest hypothesis (it is what the
colimit norm needs); `CStarTower.ofInjective` builds it from injectivity, which for
⋆-homomorphisms of C⋆-algebras is equivalent. -/
structure CStarTower (A : ℕ → Type u) [∀ n, CStarAlgebra (A n)] where
  /-- The connecting ⋆-homomorphism from one level to the next. -/
  succHom : ∀ n : ℕ, A n →⋆ₐ[ℂ] A (n + 1)
  /-- The connecting homomorphisms are isometric. -/
  norm_succHom : ∀ (n : ℕ) (a : A n), ‖succHom n a‖ = ‖a‖

namespace CStarTower

noncomputable section

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]

/-- A tower from injective connecting maps: an injective ⋆-homomorphism of C⋆-algebras is
isometric. -/
def ofInjective (φ : ∀ n : ℕ, A n →⋆ₐ[ℂ] A (n + 1))
    (hφ : ∀ n, Function.Injective (φ n)) : CStarTower A where
  succHom := φ
  norm_succHom n a := NonUnitalStarAlgHom.norm_map (φ n) (hφ n) a

/-! ### Climbing the tower -/

/-- `T.climb i k a` is the image of `a : A k` at level `i`, obtained by applying the connecting
maps `i - k` times; it is `0` when `k > i`.  Recursion is on the target index, so this is a total
function carrying no `k ≤ i` proof. -/
def climb (T : CStarTower A) : (i k : ℕ) → A k → A i
  | 0, k, a => if h : k = 0 then cast (congrArg A h) a else 0
  | i + 1, k, a =>
      if h : k = i + 1 then cast (congrArg A h) a else T.succHom i (climb T i k a)

variable (T : CStarTower A)

@[simp] theorem climb_self (k : ℕ) (a : A k) : T.climb k k a = a := by
  cases k with
  | zero => exact dite_eq_left rfl
  | succ n => exact dite_eq_left rfl

theorem climb_succ {i k : ℕ} (h : k ≤ i) (a : A k) :
    T.climb (i + 1) k a = T.succHom i (T.climb i k a) :=
  dite_eq_right (by omega)

theorem climb_trans {k i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) (a : A k) :
    T.climb j i (T.climb i k a) = T.climb j k a := by
  induction j, hij using Nat.le_induction with
  | base => exact T.climb_self i _
  | succ j hij ih => rw [T.climb_succ hij, ih, T.climb_succ (hki.trans hij)]

theorem climb_one {k i : ℕ} (h : k ≤ i) : T.climb i k (1 : A k) = 1 := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => rw [T.climb_succ h, ih, map_one]

theorem climb_zero {k i : ℕ} (h : k ≤ i) : T.climb i k (0 : A k) = 0 := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => rw [T.climb_succ h, ih, map_zero]

theorem climb_mul {k i : ℕ} (h : k ≤ i) (a b : A k) :
    T.climb i k (a * b) = T.climb i k a * T.climb i k b := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => simp only [T.climb_succ h]; rw [ih, map_mul]

theorem climb_add {k i : ℕ} (h : k ≤ i) (a b : A k) :
    T.climb i k (a + b) = T.climb i k a + T.climb i k b := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => simp only [T.climb_succ h]; rw [ih, map_add]

theorem climb_star {k i : ℕ} (h : k ≤ i) (a : A k) :
    T.climb i k (star a) = star (T.climb i k a) := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => simp only [T.climb_succ h]; rw [ih, map_star]

theorem climb_algebraMap {k i : ℕ} (h : k ≤ i) (r : ℂ) :
    T.climb i k (algebraMap ℂ (A k) r) = algebraMap ℂ (A i) r := by
  induction i, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ i h ih => rw [T.climb_succ h, ih, AlgHomClass.commutes]

/-- The connecting map from level `k` to level `i`, bundled as a unital ⋆-homomorphism. -/
def climbHom {k i : ℕ} (h : k ≤ i) : A k →⋆ₐ[ℂ] A i where
  toFun := T.climb i k
  map_one' := T.climb_one h
  map_mul' := T.climb_mul h
  map_zero' := T.climb_zero h
  map_add' := T.climb_add h
  commutes' := T.climb_algebraMap h
  map_star' := T.climb_star h

/-! ### The colimit as a set -/

/-- Two representatives are related when they agree after climbing to a common level. -/
def Rel (x y : Σ n, A n) : Prop :=
  ∃ k : ℕ, x.1 ≤ k ∧ y.1 ≤ k ∧ T.climb k x.1 x.2 = T.climb k y.1 y.2

variable {T}

/-- Agreement at one level propagates to every later level. -/
theorem climb_eq_mono {x y : Σ n, A n} {k l : ℕ} (hx : x.1 ≤ k) (hy : y.1 ≤ k) (hkl : k ≤ l)
    (h : T.climb k x.1 x.2 = T.climb k y.1 y.2) :
    T.climb l x.1 x.2 = T.climb l y.1 y.2 := by
  rw [← T.climb_trans hx hkl, ← T.climb_trans hy hkl, h]

theorem rel_refl (x : Σ n, A n) : T.Rel x x := ⟨x.1, le_rfl, le_rfl, rfl⟩

theorem rel_symm {x y : Σ n, A n} (h : T.Rel x y) : T.Rel y x := by
  obtain ⟨k, hx, hy, e⟩ := h
  exact ⟨k, hy, hx, e.symm⟩

theorem rel_trans {x y z : Σ n, A n} (h₁ : T.Rel x y) (h₂ : T.Rel y z) : T.Rel x z := by
  obtain ⟨k, hx, hy, e⟩ := h₁
  obtain ⟨l, hy', hz, e'⟩ := h₂
  refine ⟨max k l, hx.trans (le_max_left k l), hz.trans (le_max_right k l), ?_⟩
  exact (climb_eq_mono hx hy (le_max_left k l) e).trans
    (climb_eq_mono hy' hz (le_max_right k l) e')

variable (T)

/-- The eventual-agreement setoid on the disjoint union of the levels. -/
def setoid : Setoid (Σ n, A n) where
  r := T.Rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

/-- The algebraic colimit of a tower of C⋆-algebras. -/
def Colim : Type u := Quotient T.setoid

/-- The class in the colimit of an element of level `i`. -/
def mkAt (i : ℕ) (a : A i) : T.Colim := Quotient.mk T.setoid ⟨i, a⟩

theorem mkAt_eq_mk {i j k : ℕ} {a : A i} {b : A j} (hi : i ≤ k) (hj : j ≤ k)
    (h : T.climb k i a = T.climb k j b) : T.mkAt i a = T.mkAt j b :=
  Quotient.sound ⟨k, hi, hj, h⟩

@[simp] theorem mkAt_climb {k i : ℕ} (h : k ≤ i) (a : A k) : T.mkAt i (T.climb i k a) = T.mkAt k a :=
  T.mkAt_eq_mk le_rfl h (T.climb_self i _)

theorem exists_mkAt (z : T.Colim) : ∃ (i : ℕ) (a : A i), z = T.mkAt i a :=
  Quotient.inductionOn z fun x => ⟨x.1, x.2, rfl⟩

/-! ### Operations on representatives -/

variable {T}

variable (T)

/-! ### The algebraic structure -/

theorem mkAt_mul_mk {i j k : ℕ} (a : A i) (b : A j) (hi : i ≤ k) (hj : j ≤ k) :
    T.mkAt i a * T.mkAt j b = T.mkAt k (T.climb k i a * T.climb k j b) := by
  have hmax : T.mkAt i a * T.mkAt j b
      = T.mkAt (max i j) (T.climb (max i j) i a * T.climb (max i j) j b) := rfl
  rw [hmax]
  refine T.mkAt_eq_mk (max_le hi hj) le_rfl ?_
  rw [T.climb_mul (max_le hi hj), T.climb_trans (le_max_left i j) (max_le hi hj),
    T.climb_trans (le_max_right i j) (max_le hi hj)]
  simp only [T.climb_self]

theorem mkAt_add_mk {i j k : ℕ} (a : A i) (b : A j) (hi : i ≤ k) (hj : j ≤ k) :
    T.mkAt i a + T.mkAt j b = T.mkAt k (T.climb k i a + T.climb k j b) := by
  have hmax : T.mkAt i a + T.mkAt j b
      = T.mkAt (max i j) (T.climb (max i j) i a + T.climb (max i j) j b) := rfl
  rw [hmax]
  refine T.mkAt_eq_mk (max_le hi hj) le_rfl ?_
  rw [T.climb_add (max_le hi hj), T.climb_trans (le_max_left i j) (max_le hi hj),
    T.climb_trans (le_max_right i j) (max_le hi hj)]
  simp only [T.climb_self]

@[simp] theorem mkAt_mul {i : ℕ} (a b : A i) : T.mkAt i a * T.mkAt i b = T.mkAt i (a * b) := by
  rw [T.mkAt_mul_mk a b (le_refl i) (le_refl i)]
  simp only [T.climb_self]

@[simp] theorem mkAt_add {i : ℕ} (a b : A i) : T.mkAt i a + T.mkAt i b = T.mkAt i (a + b) := by
  rw [T.mkAt_add_mk a b (le_refl i) (le_refl i)]
  simp only [T.climb_self]

@[simp] theorem mkAt_star {i : ℕ} (a : A i) : star (T.mkAt i a) = T.mkAt i (star a) := rfl

@[simp] theorem mkAt_zero (i : ℕ) : T.mkAt i (0 : A i) = 0 :=
  T.mkAt_eq_mk (le_refl i) (Nat.zero_le i)
    (by rw [T.climb_zero (Nat.zero_le i)]; simp only [T.climb_self])

@[simp] theorem mkAt_one (i : ℕ) : T.mkAt i (1 : A i) = 1 :=
  T.mkAt_eq_mk (le_refl i) (Nat.zero_le i)
    (by rw [T.climb_one (Nat.zero_le i)]; simp only [T.climb_self])

/-! ### The canonical maps from the levels -/

/-- The canonical unital ⋆-homomorphism from level `i` into the colimit. -/
def iota (i : ℕ) : A i →⋆ₐ[ℂ] T.Colim where
  toFun := T.mkAt i
  map_one' := T.mkAt_one i
  map_mul' a b := (T.mkAt_mul a b).symm
  map_zero' := T.mkAt_zero i
  map_add' a b := (T.mkAt_add a b).symm
  commutes' r :=
    (T.mkAt_eq_mk (Nat.zero_le i) (le_refl i)
      (by rw [T.climb_algebraMap (Nat.zero_le i)]; simp only [T.climb_self])).symm
  map_star' a := (T.mkAt_star a).symm

@[simp] theorem norm_iota (i : ℕ) (a : A i) : ‖T.iota i a‖ = ‖a‖ := rfl

@[simp] theorem iota_climb {k i : ℕ} (h : k ≤ i) (a : A k) :
    T.iota i (T.climb i k a) = T.iota k a :=
  T.mkAt_climb h a

theorem exists_iota (z : T.Colim) : ∃ (i : ℕ) (a : A i), z = T.iota i a := T.exists_mkAt z

end

end CStarTower

end LIX

end K1Injectivity
