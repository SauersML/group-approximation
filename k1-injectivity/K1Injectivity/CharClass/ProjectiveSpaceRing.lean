/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceCohomology

/-! # `H^*(ℂP^n; F₂) = F₂[h]/(h^{n+1})` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory

noncomputable section

/-! ## 1. Lines over `F₂` -/

/-- A one-dimensional `F₂`-vector space has exactly two elements, so any nonzero
element is a basis in the crudest possible sense. -/
theorem eq_zero_or_eq_of_line {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (e : M ≃ₗ[ZMod 2] ZMod 2) {x : M} (hx : x ≠ 0) (a : M) : a = 0 ∨ a = x := by
  have hex : e x = 1 := by
    have : e x ≠ 0 := fun h => hx (by simpa using congrArg e.symm h)
    revert this
    generalize e x = z
    revert z
    decide
  have hcase : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hcase (e a) with h | h
  · left
    simpa using congrArg e.symm h
  · right
    have : e a = e x := by rw [h, hex]
    exact e.injective this

/-- **The generator of a line over `F₂`.**  A one-dimensional `F₂`-vector space
has a *unique* nonzero element, so "the generator" needs no choice beyond
producing one, and `eq_lineGen_of_ne_zero` says any two constructions agree. -/
def lineGen {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (e : M ≃ₗ[ZMod 2] ZMod 2) : M :=
  e.symm 1

theorem lineGen_ne_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (e : M ≃ₗ[ZMod 2] ZMod 2) : lineGen e ≠ 0 := by
  intro h
  have h1 : e (lineGen e) = 0 := by rw [h, map_zero]
  rw [lineGen, LinearEquiv.apply_symm_apply] at h1
  exact one_ne_zero h1

theorem eq_lineGen_of_ne_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (e : M ≃ₗ[ZMod 2] ZMod 2) {x : M} (hx : x ≠ 0) : x = lineGen e :=
  (eq_zero_or_eq_of_line e (lineGen_ne_zero e) x).resolve_left hx

/-! ## 2. Cup powers of a degree-two class -/

/-- The `m`-th cup power of a degree-2 class.  No degree transport appears:
`Nat.mul` recurses on its second argument, so `2 * (m + 1)` reduces to `2 * m + 2`,
and `2 * 0` reduces to `0`. -/
def cupPowE {X : TopCat.{0}} (e : Hmod2 X 2) : (m : ℕ) → Hmod2 X (2 * m)
  | 0 => one X
  | (m + 1) => cup (cupPowE e m) e

@[simp] theorem cupPowE_zero {X : TopCat.{0}} (e : Hmod2 X 2) :
    cupPowE e 0 = one X := rfl

@[simp] theorem cupPowE_succ {X : TopCat.{0}} (e : Hmod2 X 2) (m : ℕ) :
    cupPowE e (m + 1) = cup (cupPowE e m) e := rfl

/-- Cupping on the right with a fixed degree-2 class, as an additive map
`H^n(X) → H^{n+2}(X)`. -/
def cupRightE {X : TopCat.{0}} (e : Hmod2 X 2) (n : ℕ) : Hmod2 X n →+ Hmod2 X (n + 2) where
  toFun y := cup y e
  map_zero' := zero_cup e
  map_add' a b := cup_add_left a b e

@[simp] theorem cupRightE_apply {X : TopCat.{0}} (e : Hmod2 X 2) (n : ℕ) (y : Hmod2 X n) :
    cupRightE e n y = cup y e := rfl

theorem cupRightE_cupPowE {X : TopCat.{0}} (e : Hmod2 X 2) (m : ℕ) :
    cupRightE e (2 * m) (cupPowE e m) = cupPowE e (m + 1) := rfl

/-- **Cup powers commute with pullback.** -/
theorem pull_cupPowE {X Y : TopCat.{0}} (f : X ⟶ Y) (e : Hmod2 Y 2) (m : ℕ) :
    pull f (2 * m) (cupPowE e m) = cupPowE (pull f 2 e) m := by
  induction m with
  | zero => exact pull_one f
  | succ m ih =>
    show pull f (2 * m + 2) (cup (cupPowE e m) e) = cup (cupPowE (pull f 2 e) m) (pull f 2 e)
    rw [pull_cup, ih]

/-! ## 4. The ring of complex projective space -/

/-- **The relation.**  `h^m = 0` as soon as `m > N`, because it lives in a group
that has already vanished. -/
theorem cupPowE_eq_zero_of_gt {X : TopCat.{0}} (e : Hmod2 X 2) (N : ℕ)
    (hX : HasCPCohomology X N) {m : ℕ} (hm : N < m) : cupPowE e m = 0 :=
  hX.2 (2 * m) (fun n hn => by omega) _

end

end CharClass
end K1Injectivity
