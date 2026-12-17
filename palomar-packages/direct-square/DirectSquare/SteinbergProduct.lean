/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.Relations
public import DirectSquare.Steinberg
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# The Steinberg group of a product of two rings

`St_n(S × S')` is isomorphic to `St_n(S) × St_n(S')` for `n ≥ 3`.  In one direction there are the
two projections.  In the other direction, `x i j a` goes to `x i j (a, 0)`, and `x i j b` goes to
`x i j (0, b)`.  The two images commute: this is a relation of the Steinberg group, or follows from
`(a, 0) (0, b) = 0`, except for the entries `(i, j)` and `(j, i)`; there one writes `x j i (0, b)`
as a commutator of `x j q (0, b)` and `x q i (0, 1)` with a third index `q`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

open scoped commutatorElement
open SteinbergGroup (x)

variable {I S S' T : Type*} [Fintype I] [DecidableEq I] [Ring S] [Ring S'] [Ring T]

/-! ## Maps that need not respect the one -/

theorem coeffMap_kills (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * f b) (w : FreeGroup (SteinbergGenerator I S))
    (hw : w ∈ SteinbergGroup.relations (I := I) (R := S)) :
    FreeGroup.lift (fun g : SteinbergGenerator I S ↦
      (x g.row g.column g.row_ne_column (f g.coefficient) : SteinbergGroup I T)) w = 1 := by
  change SteinbergGroup.IsRelation w at hw
  cases hw with
  | add i j hij a b =>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change x i j hij (f a) * x i j hij (f b) * (x i j hij (f (a + b)))⁻¹ = 1
    rw [SteinbergGroup.x_mul, ha, mul_inv_cancel]
  | commute i j k l hij hkl hjk hli a b =>
    simp only [map_commutatorElement, FreeGroup.lift_apply_of]
    change ⁅x i j hij (f a), x k l hkl (f b)⁆ = 1
    exact (SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk hli (f a) (f b)).commutator_eq
  | adjacent i j k hij hjk hik a b =>
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    change ⁅x i j hij (f a), x j k hjk (f b)⁆ * (x i k hik (f (a * b)))⁻¹ = 1
    rw [SteinbergGroup.x_commutator i j k hij hjk hik, hm, mul_inv_cancel]

/-- The homomorphism of Steinberg groups for a map that respects sums and products. -/
def coeffMap (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b) (hm : ∀ a b, f (a * b) = f a * f b) :
    SteinbergGroup I S →* SteinbergGroup I T :=
  PresentedGroup.toGroup (coeffMap_kills f ha hm)

theorem coeffMap_x (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * f b) (i j : I) (hij : i ≠ j) (a : S) :
    coeffMap f ha hm (x i j hij a) = x i j hij (f a) :=
  PresentedGroup.toGroup.of _

/-- The first factor. -/
def inLeft (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I S →* SteinbergGroup I (S × S') :=
  coeffMap (fun a ↦ (a, 0)) (fun _ _ ↦ Prod.ext rfl (add_zero (0 : S')).symm)
    (fun _ _ ↦ Prod.ext rfl (mul_zero (0 : S')).symm)

/-- The second factor. -/
def inRight (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I S' →* SteinbergGroup I (S × S') :=
  coeffMap (fun b ↦ (0, b)) (fun _ _ ↦ Prod.ext (add_zero (0 : S)).symm rfl)
    (fun _ _ ↦ Prod.ext (mul_zero (0 : S)).symm rfl)

theorem inLeft_x (i j : I) (hij : i ≠ j) (a : S) :
    inLeft I S S' (x i j hij a) = x i j hij (a, 0) := coeffMap_x _ _ _ i j hij a

theorem inRight_x (i j : I) (hij : i ≠ j) (b : S') :
    inRight I S S' (x i j hij b) = x i j hij (0, b) := coeffMap_x _ _ _ i j hij b

/-! ## The two factors commute -/

/-- All cases but opposite entries. -/
theorem commute_aux (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) (h : ¬(j = k ∧ l = i)) (a : S)
    (b : S') : Commute (x i j hij (a, (0 : S'))) (x k l hkl ((0 : S), b)) := by
  by_cases hjk : j = k
  · have hli : l ≠ i := fun hli ↦ h ⟨hjk, hli⟩
    subst hjk
    apply commutatorElement_eq_one_iff_commute.mp
    rw [SteinbergGroup.x_commutator _ _ _ hij hkl hli.symm, Prod.mk_mul_mk, mul_zero, zero_mul,
      Prod.mk_zero_zero, SteinbergGroup.x_zero]
  · by_cases hli : l = i
    · subst hli
      apply Commute.symm
      apply commutatorElement_eq_one_iff_commute.mp
      rw [SteinbergGroup.x_commutator _ _ _ hkl hij (Ne.symm hjk), Prod.mk_mul_mk, mul_zero,
        zero_mul, Prod.mk_zero_zero, SteinbergGroup.x_zero]
    · exact SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk hli _ _

theorem commute_opposite (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (i j : I) (hij : i ≠ j)
    (hji : j ≠ i) (a : S) (b : S') :
    Commute (x i j hij (a, (0 : S'))) (x j i hji ((0 : S), b)) := by
  obtain ⟨q, hqi, hqj⟩ := hI i j
  have e : x j i hji ((0 : S), b) =
      ⁅x j q hqj.symm ((0 : S), b), x q i hqi ((0 : S), (1 : S'))⁆ := by
    rw [SteinbergGroup.x_commutator j q i hqj.symm hqi hji, Prod.mk_mul_mk, mul_zero, mul_one]
  rw [e]
  exact comm_right_comm
    (commute_aux i j j q hij hqj.symm (fun hq ↦ hqi hq.2) a b)
    (commute_aux i j q i hij hqi (fun hq ↦ hqj hq.1.symm) a 1)

theorem commute_x (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (a : S) (b : S') : Commute (x i j hij (a, (0 : S'))) (x k l hkl ((0 : S), b)) := by
  by_cases h : j = k ∧ l = i
  · obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact commute_opposite hI _ _ hij hkl a b
  · exact commute_aux i j k l hij hkl h a b

/-- An element that commutes with the images of the generators commutes with the whole image. -/
theorem commute_of_generators {H : Type*} [Group H] (f : SteinbergGroup I S →* H) (s : H)
    (h : ∀ i j hij a, Commute (f (x i j hij a)) s) (m : SteinbergGroup I S) : Commute (f m) s := by
  have k : m ∈ (Subgroup.centralizer {s}).comap f := by
    apply PresentedGroup.generated_by
    rintro ⟨i, j, hij, a⟩
    rw [Subgroup.mem_comap]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h i j hij a)
  exact Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp k)

theorem inLeft_commute_inRight (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (m : SteinbergGroup I S)
    (n : SteinbergGroup I S') : Commute (inLeft I S S' m) (inRight I S S' n) := by
  apply commute_of_generators
  intro i j hij a
  apply Commute.symm
  apply commute_of_generators
  intro k l hkl b
  rw [inLeft_x, inRight_x]
  exact (commute_x hI i j k l hij hkl a b).symm

/-! ## The isomorphism -/

/-- The two projections. -/
def toFactors (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I (S × S') →* SteinbergGroup I S × SteinbergGroup I S' :=
  (SteinbergGroup.ringMap (RingHom.fst S S')).prod (SteinbergGroup.ringMap (RingHom.snd S S'))

theorem toFactors_x (i j : I) (hij : i ≠ j) (p : S × S') :
    toFactors I S S' (x i j hij p) = (x i j hij p.1, x i j hij p.2) :=
  Prod.ext (SteinbergGroup.ringMap_x (RingHom.fst S S') i j hij p)
    (SteinbergGroup.ringMap_x (RingHom.snd S S') i j hij p)

theorem toFactors_inLeft (m : SteinbergGroup I S) :
    toFactors I S S' (inLeft I S S' m) = (m, 1) := by
  have h : (toFactors I S S').comp (inLeft I S S') = MonoidHom.inl _ _ := by
    apply PresentedGroup.ext
    rintro ⟨i, j, hij, a⟩
    change toFactors I S S' (inLeft I S S' (x i j hij a)) = (x i j hij a, 1)
    rw [inLeft_x, toFactors_x]
    exact Prod.ext rfl (SteinbergGroup.x_zero i j hij)
  exact DFunLike.congr_fun h m

theorem toFactors_inRight (n : SteinbergGroup I S') :
    toFactors I S S' (inRight I S S' n) = (1, n) := by
  have h : (toFactors I S S').comp (inRight I S S') = MonoidHom.inr _ _ := by
    apply PresentedGroup.ext
    rintro ⟨i, j, hij, b⟩
    change toFactors I S S' (inRight I S S' (x i j hij b)) = (1, x i j hij b)
    rw [inRight_x, toFactors_x]
    exact Prod.ext (SteinbergGroup.x_zero i j hij) rfl
  exact DFunLike.congr_fun h n

/-- The Steinberg group of a product is the product of the Steinberg groups, if for every two
indices there is a third one. -/
def productEquiv (S S' : Type*) [Ring S] [Ring S'] (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) :
    SteinbergGroup I (S × S') ≃* SteinbergGroup I S × SteinbergGroup I S' :=
  MonoidHom.toMulEquiv (toFactors I S S')
    ((inLeft I S S').noncommCoprod (inRight I S S') (inLeft_commute_inRight hI))
    (by
      apply PresentedGroup.ext
      rintro ⟨i, j, hij, ⟨a, b⟩⟩
      change inLeft I S S' ((toFactors I S S' (x i j hij (a, b))).1) *
        inRight I S S' ((toFactors I S S' (x i j hij (a, b))).2) = x i j hij (a, b)
      rw [toFactors_x]
      change inLeft I S S' (x i j hij a) * inRight I S S' (x i j hij b) = x i j hij (a, b)
      rw [inLeft_x, inRight_x, SteinbergGroup.x_mul, Prod.mk_add_mk, add_zero, zero_add])
    (by
      apply MonoidHom.ext
      rintro ⟨m, n⟩
      change toFactors I S S' (inLeft I S S' m * inRight I S S' n) = (m, n)
      rw [map_mul, toFactors_inLeft, toFactors_inRight, Prod.mk_mul_mk, mul_one, one_mul])

end DirectSquare
