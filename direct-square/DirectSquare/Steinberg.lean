/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.NoncommRing

/-!
# Steinberg groups

For a ring `R` and a finite set `I` of indices, the Steinberg group `St_I(R)` has the generators
`xᵢⱼ(a)` with `i ≠ j` in `I` and `a` in `R`, and the relations which hold for the matrices
`1 + a eᵢⱼ`:

* `xᵢⱼ(a) xᵢⱼ(b) = xᵢⱼ(a + b)`;
* `xᵢⱼ(a)` and `xₖₗ(b)` commute if `j ≠ k` and `l ≠ i`;
* the commutator of `xᵢⱼ(a)` and `xⱼₖ(b)` is `xᵢₖ(a b)` if `i ≠ k`.

The map to the matrices shows that `xᵢⱼ(a)` determines `a`. A ring homomorphism gives a
homomorphism of Steinberg groups.
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace DirectSquare

/-! ### Elementary matrices -/

section Elementary

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

theorem single_mul_self_eq_zero (i j : I) (h : i ≠ j) (a : R) :
    Matrix.single i j a * Matrix.single i j a = 0 :=
  Matrix.single_mul_single_of_ne (c := a) i j i h.symm a

/-- The elementary matrix `x_{ij}(a)`, with its inverse written explicitly. -/
def elementaryUnit (i j : I) (h : i ≠ j) (a : R) : (Matrix I I R)ˣ where
  val := 1 + Matrix.single i j a
  inv := 1 - Matrix.single i j a
  val_inv := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]
  inv_val := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]

theorem elementaryUnit_mul (i j : I) (h : i ≠ j) (a b : R) :
    elementaryUnit i j h a * elementaryUnit i j h b = elementaryUnit i j h (a + b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single i j b) =
    1 + Matrix.single i j (a + b)
  have hab : Matrix.single i j a * Matrix.single i j b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) i j i h.symm b
  rw [Matrix.single_add]
  noncomm_ring [hab]

theorem elementaryUnit_injective (i j : I) (h : i ≠ j) :
    Function.Injective (elementaryUnit (R := R) i j h) := by
  intro a b hab
  have he := congrArg (fun z : (Matrix I I R)ˣ ↦ (z : Matrix I I R) i j) hab
  simpa [elementaryUnit, Matrix.one_apply, h] using he

/-- `x_{ij}(a)` and `x_{kl}(b)` commute if `j ≠ k` and `l ≠ i`. -/
theorem elementaryUnit_commute_of_ne
    (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (elementaryUnit i j hij a) (elementaryUnit k l hkl b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single k l b) =
    (1 + Matrix.single k l b) * (1 + Matrix.single i j a)
  have hxy : Matrix.single i j a * Matrix.single k l b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) i j k hjk b
  have hyx : Matrix.single k l b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) k l i hli a
  noncomm_ring [hxy, hyx]

/-- The commutator of `x_{ij}(a)` and `x_{jk}(b)` is `x_{ik}(ab)`. -/
theorem elementaryUnit_commutator (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅elementaryUnit i j hij a, elementaryUnit j k hjk b⁆ =
      elementaryUnit i k hik (a * b) := by
  apply Units.ext
  change
    (1 + Matrix.single i j a) * (1 + Matrix.single j k b) *
      (1 - Matrix.single i j a) * (1 - Matrix.single j k b) =
      1 + Matrix.single i k (a * b)
  have hxx := single_mul_self_eq_zero i j hij a
  have hyy := single_mul_self_eq_zero j k hjk b
  have hyx : Matrix.single j k b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) j k i hik.symm a
  have hxy : Matrix.single i j a * Matrix.single j k b =
      Matrix.single i k (a * b) :=
    Matrix.single_mul_single_same (c := a) i j k b
  have hzx : Matrix.single i k (a * b) * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k i hik.symm a
  have hzy : Matrix.single i k (a * b) * Matrix.single j k b = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k j hjk.symm b
  have hzz := single_mul_self_eq_zero i k hik (a * b)
  noncomm_ring [hxx, hyy, hyx, hxy, hzx, hzy, hzz]

end Elementary

/-! ### The presentation -/

/-- A Steinberg generator `xᵢⱼ(a)`, including the off-diagonal condition. -/
structure SteinbergGenerator (I R : Type*) where
  row : I
  column : I
  row_ne_column : row ≠ column
  coefficient : R

namespace SteinbergGroup

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- The generator with these data. -/
def generator (i j : I) (hij : i ≠ j) (a : R) :
    SteinbergGenerator I R :=
  ⟨i, j, hij, a⟩

/-- The three families of Steinberg relators. -/
inductive IsRelation : FreeGroup (SteinbergGenerator I R) → Prop
  | add (i j : I) (hij : i ≠ j) (a b : R) :
      IsRelation
        (FreeGroup.of (generator i j hij a) *
          FreeGroup.of (generator i j hij b) *
          (FreeGroup.of (generator i j hij (a + b)))⁻¹)
  | commute (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
      (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
      IsRelation
        ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator k l hkl b)⁆
  | adjacent (i j k : I) (hij : i ≠ j) (hjk : j ≠ k)
      (hik : i ≠ k) (a b : R) :
      IsRelation
        (⁅FreeGroup.of (generator i j hij a),
            FreeGroup.of (generator j k hjk b)⁆ *
          (FreeGroup.of (generator i k hik (a * b)))⁻¹)

/-- The relator set defining the Steinberg group. -/
def relations : Set (FreeGroup (SteinbergGenerator I R)) :=
  {w | IsRelation w}

end SteinbergGroup

/-- The Steinberg group `St_I(R)`. -/
abbrev SteinbergGroup (I R : Type*) [Fintype I] [DecidableEq I] [Ring R] :=
  PresentedGroup (SteinbergGroup.relations (I := I) (R := R))

namespace SteinbergGroup

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- The canonical generator `xᵢⱼ(a)` in the Steinberg group. -/
def x (i j : I) (hij : i ≠ j) (a : R) : SteinbergGroup (I := I) (R := R) :=
  PresentedGroup.of (generator i j hij a)

/-- Additivity of each Steinberg root subgroup. -/
theorem x_mul (i j : I) (hij : i ≠ j) (a b : R) :
    x i j hij a * x i j hij b = x i j hij (a + b) := by
  apply eq_of_mul_inv_eq_one
  have hrel :
      FreeGroup.of (generator i j hij a) *
          FreeGroup.of (generator i j hij b) *
          (FreeGroup.of (generator i j hij (a + b)))⁻¹ ∈
        relations (I := I) (R := R) :=
    IsRelation.add i j hij a b
  simpa only [x, PresentedGroup.of, map_mul, map_inv] using
    (PresentedGroup.one_of_mem hrel)

@[simp] theorem x_zero (i j : I) (hij : i ≠ j) :
    x (R := R) i j hij 0 = 1 := by
  have h := x_mul (R := R) i j hij 0 0
  rw [zero_add] at h
  apply mul_left_cancel (a := x (R := R) i j hij 0)
  simpa only [mul_one] using h

@[simp] theorem x_neg (i j : I) (hij : i ≠ j) (a : R) :
    x i j hij (-a) = (x i j hij a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [x_mul]
  simp

/-- Non-addable Steinberg roots commute. -/
theorem x_commute_of_ne
    (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (x i j hij a) (x k l hkl b) := by
  rw [commute_iff_eq]
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have hrel :
      ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator k l hkl b)⁆ ∈
        relations (I := I) (R := R) :=
    IsRelation.commute i j k l hij hkl hjk hli a b
  simpa only [x, PresentedGroup.of, map_commutatorElement] using
    (PresentedGroup.one_of_mem hrel)

/-- The adjacent-root Steinberg commutator relation. -/
theorem x_commutator (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅x i j hij a, x j k hjk b⁆ = x i k hik (a * b) := by
  apply eq_of_mul_inv_eq_one
  have hrel :
      ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator j k hjk b)⁆ *
          (FreeGroup.of (generator i k hik (a * b)))⁻¹ ∈
        relations (I := I) (R := R) :=
    IsRelation.adjacent i j k hij hjk hik a b
  simpa only [x, PresentedGroup.of, map_mul, map_inv,
      map_commutatorElement] using
    (PresentedGroup.one_of_mem hrel)

/-! ### The map to matrices -/

/-- The elementary matrix of a generator. -/
def generatorImage (g : SteinbergGenerator I R) : (Matrix I I R)ˣ :=
  elementaryUnit g.row g.column g.row_ne_column g.coefficient

theorem generatorImage_kills_relations
    (w : FreeGroup (SteinbergGenerator I R))
    (hw : w ∈ relations (I := I) (R := R)) :
    FreeGroup.lift generatorImage w = 1 := by
  change IsRelation w at hw
  cases hw with
  | add i j hij a b =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      change elementaryUnit i j hij a * elementaryUnit i j hij b *
        (elementaryUnit i j hij (a + b))⁻¹ = 1
      rw [elementaryUnit_mul, mul_inv_cancel]
  | commute i j k l hij hkl hjk hli a b =>
      simp only [map_commutatorElement, FreeGroup.lift_apply_of]
      change ⁅elementaryUnit i j hij a, elementaryUnit k l hkl b⁆ = 1
      exact (elementaryUnit_commute_of_ne i j k l hij hkl hjk hli a b).commutator_eq
  | adjacent i j k hij hjk hik a b =>
      simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
      change ⁅elementaryUnit i j hij a, elementaryUnit j k hjk b⁆ *
        (elementaryUnit i k hik (a * b))⁻¹ = 1
      rw [elementaryUnit_commutator i j k hij hjk hik, mul_inv_cancel]

/-- The homomorphism from `St_I(R)` to the invertible matrices. -/
def projection : SteinbergGroup (I := I) (R := R) →* (Matrix I I R)ˣ :=
  PresentedGroup.toGroup (f := generatorImage) generatorImage_kills_relations

theorem projection_x (i j : I) (hij : i ≠ j) (a : R) :
    projection (x i j hij a) = elementaryUnit i j hij a :=
  PresentedGroup.toGroup.of _

/-- The element `xᵢⱼ(a)` determines `a`: look at its matrix. -/
theorem x_injective (i j : I) (hij : i ≠ j) :
    Function.Injective (x (R := R) i j hij) := by
  intro a b hab
  have hp := congrArg (projection (I := I) (R := R)) hab
  rw [projection_x, projection_x] at hp
  exact elementaryUnit_injective i j hij hp

end SteinbergGroup

namespace SteinbergGroup

/-! ### Ring homomorphisms -/

variable {I R S : Type*} [Fintype I] [DecidableEq I] [Ring R] [Ring S]

/-- Apply a ring homomorphism to the coefficient of a Steinberg generator. -/
def mapGenerator (f : R →+* S) (g : SteinbergGenerator I R) :
    SteinbergGroup I S :=
  x g.row g.column g.row_ne_column (f g.coefficient)

theorem mapGenerator_kills_relations (f : R →+* S)
    (w : FreeGroup (SteinbergGenerator I R))
    (hw : w ∈ relations (I := I) (R := R)) :
    FreeGroup.lift (mapGenerator f) w = 1 := by
  change IsRelation w at hw
  cases hw with
  | add i j hij a b =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mapGenerator]
      change x i j hij (f a) * x i j hij (f b) *
        (x i j hij (f (a + b)))⁻¹ = 1
      rw [x_mul, map_add]
      simp
  | commute i j k l hij hkl hjk hli a b =>
      simp only [map_commutatorElement, FreeGroup.lift_apply_of, mapGenerator]
      change ⁅x i j hij (f a), x k l hkl (f b)⁆ = 1
      exact (x_commute_of_ne i j k l hij hkl hjk hli (f a) (f b)).commutator_eq
  | adjacent i j k hij hjk hik a b =>
      simp only [map_mul, map_inv, map_commutatorElement,
        FreeGroup.lift_apply_of, mapGenerator]
      change ⁅x i j hij (f a), x j k hjk (f b)⁆ *
        (x i k hik (f (a * b)))⁻¹ = 1
      rw [x_commutator, map_mul]
      simp
      all_goals assumption

/-- The coefficientwise homomorphism `St_I(R) → St_I(S)` induced by a
unital ring homomorphism `R → S`. -/
def ringMap (f : R →+* S) : SteinbergGroup I R →* SteinbergGroup I S :=
  PresentedGroup.toGroup (f := mapGenerator f)
    (mapGenerator_kills_relations f)

@[simp] theorem ringMap_x (f : R →+* S)
    (i j : I) (hij : i ≠ j) (a : R) :
    ringMap f (x i j hij a) = x i j hij (f a) := by
  exact PresentedGroup.toGroup.of _

/-- A surjective ring homomorphism gives a surjective homomorphism of Steinberg groups. -/
theorem ringMap_surjective_of_surjective (f : R →+* S)
    (hf : Function.Surjective f) :
    Function.Surjective (ringMap (I := I) f) := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  intro g _
  apply PresentedGroup.generated_by
    (relations (I := I) (R := S)) (ringMap f).range _ g
  rintro ⟨i, j, hij, b⟩
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨x i j hij a, ?_⟩
  change ringMap f (x i j hij a) = x i j hij (f a)
  exact ringMap_x f i j hij a

/-- A coefficient-ring isomorphism induces an isomorphism of Steinberg
groups. -/
def coefficientEquiv (e : R ≃+* S) :
    SteinbergGroup I R ≃* SteinbergGroup I S := by
  refine MonoidHom.toMulEquiv (ringMap (I := I) e.toRingHom)
    (ringMap (I := I) e.symm.toRingHom) ?_ ?_
  · apply PresentedGroup.ext
    rintro ⟨i, j, hij, a⟩
    change ringMap (I := I) e.symm.toRingHom
      (ringMap (I := I) e.toRingHom (x i j hij a)) = x i j hij a
    simp only [ringMap_x]
    exact congrArg (x i j hij) (e.symm_apply_apply a)
  · apply PresentedGroup.ext
    rintro ⟨i, j, hij, a⟩
    change ringMap (I := I) e.toRingHom
      (ringMap (I := I) e.symm.toRingHom (x i j hij a)) = x i j hij a
    simp only [ringMap_x]
    exact congrArg (x i j hij) (e.apply_symm_apply a)

end SteinbergGroup

end DirectSquare
