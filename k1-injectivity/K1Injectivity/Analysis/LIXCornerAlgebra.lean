/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXProjectiveSpaceModel

/-! # The corner algebra `p A p` of a projection, and the section algebras of LIX -/

@[expose] public section

set_option autoImplicit false

namespace K1Injectivity
namespace STW59

open scoped Matrix ComplexOrder CStarAlgebra

noncomputable section

/-! ### Corner units, over a bare monoid -/

theorem idem_left_unit {A : Type*} [Monoid A] {p a : A} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) : p * a = a := by
  calc p * a = p * (p * a * p) := by rw [ha]
    _ = (p * p) * a * p := by simp only [mul_assoc]
    _ = p * a * p := by rw [hp.eq]
    _ = a := ha

theorem idem_right_unit {A : Type*} [Monoid A] {p a : A} (hp : IsIdempotentElem p)
    (ha : p * a * p = a) : a * p = a := by
  calc a * p = (p * a * p) * p := by rw [ha]
    _ = p * a * (p * p) := by simp only [mul_assoc]
    _ = p * a * p := by rw [hp.eq]
    _ = a := ha

/-! ### The corner of a projection in a unital C-star algebra -/

section Corner

variable {A : Type*} [CStarAlgebra A]

/-- The underlying set of the corner `p A p`. -/
def cornerCarrier (p : A) : Set A := {a | p * a * p = a}

/-- `p` is a left unit on its corner. -/
theorem corner_left_unit {p a : A} (hp : IsStarProjection p) (ha : p * a * p = a) :
    p * a = a := by
  calc p * a = p * (p * a * p) := by rw [ha]
    _ = (p * p) * a * p := by simp only [mul_assoc]
    _ = p * a * p := by rw [hp.isIdempotentElem.eq]
    _ = a := ha

/-- `p` is a right unit on its corner. -/
theorem corner_right_unit {p a : A} (hp : IsStarProjection p) (ha : p * a * p = a) :
    a * p = a := by
  calc a * p = (p * a * p) * p := by rw [ha]
    _ = p * a * (p * p) := by simp only [mul_assoc]
    _ = p * a * p := by rw [hp.isIdempotentElem.eq]
    _ = a := ha

/-- **The corner `Γ(p) = p A p`** as a non-unital `*`-subalgebra of `A`. -/
def cornerAlgebra (p : A) (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ A where
  carrier := cornerCarrier p
  zero_mem' := by
    show p * 0 * p = 0
    rw [mul_zero, zero_mul]
  add_mem' := by
    intro a b ha hb
    have ha' : p * a * p = a := ha
    have hb' : p * b * p = b := hb
    show p * (a + b) * p = a + b
    rw [mul_add, add_mul, ha', hb']
  mul_mem' := by
    intro a b ha hb
    have ha' : p * a * p = a := ha
    have hb' : p * b * p = b := hb
    show p * (a * b) * p = a * b
    calc p * (a * b) * p = (p * a) * (b * p) := by simp only [mul_assoc]
      _ = a * b := by rw [corner_left_unit hp ha', corner_right_unit hp hb']
  smul_mem' := by
    intro c a ha
    have ha' : p * a * p = a := ha
    show p * (c • a) * p = c • a
    rw [mul_smul_comm, smul_mul_assoc, ha']
  star_mem' := by
    intro a ha
    have ha' : p * a * p = a := ha
    show p * star a * p = star a
    have hstar : star (p * a * p) = p * star a * p := by
      rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← hstar, ha']

theorem mem_cornerAlgebra_iff {p : A} {hp : IsStarProjection p} {a : A} :
    a ∈ cornerAlgebra p hp ↔ p * a * p = a := Iff.rfl

/-- **`Γ(p)`**: the corner of `A` cut out by the projection `p`.

For `A = M_ι(C(X))` and `p` a projection-valued function this is the repo's stand-in for
the section algebra `Γ(X, End E)` of the endomorphism bundle of the bundle presented by
`p`. -/
abbrev Corner (p : A) (hp : IsStarProjection p) := ↥(cornerAlgebra p hp)

theorem coe_corner_mem {p : A} {hp : IsStarProjection p} (a : Corner p hp) :
    p * (a : A) * p = (a : A) := a.2

theorem self_mem_cornerAlgebra (p : A) (hp : IsStarProjection p) :
    p ∈ cornerAlgebra p hp := by
  show p * p * p = p
  rw [hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]

theorem isClosed_cornerCarrier (p : A) : IsClosed (cornerCarrier p) := by
  have hcont : Continuous fun a : A => p * a * p :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact isClosed_eq hcont continuous_id

instance cornerAlgebra_isClosed (p : A) (hp : IsStarProjection p) :
    IsClosed ((cornerAlgebra p hp : NonUnitalStarSubalgebra ℂ A) : Set A) :=
  isClosed_cornerCarrier p

/-! ### The unital C-star structure, built as an explicit ladder -/

instance cornerOne (p : A) (hp : IsStarProjection p) : One (Corner p hp) :=
  ⟨⟨p, self_mem_cornerAlgebra p hp⟩⟩

@[simp]
theorem coe_cornerOne (p : A) (hp : IsStarProjection p) :
    ((1 : Corner p hp) : A) = p := rfl

@[simp]
theorem coe_corner_mul (p : A) (hp : IsStarProjection p) (a b : Corner p hp) :
    ((a * b : Corner p hp) : A) = (a : A) * (b : A) := rfl

@[simp]
theorem coe_corner_add (p : A) (hp : IsStarProjection p) (a b : Corner p hp) :
    ((a + b : Corner p hp) : A) = (a : A) + (b : A) := rfl

@[simp]
theorem coe_corner_star (p : A) (hp : IsStarProjection p) (a : Corner p hp) :
    ((star a : Corner p hp) : A) = star (a : A) := rfl

@[simp]
theorem coe_corner_zero (p : A) (hp : IsStarProjection p) :
    ((0 : Corner p hp) : A) = 0 := rfl

@[simp]
theorem coe_corner_smul (p : A) (hp : IsStarProjection p) (c : ℂ) (a : Corner p hp) :
    ((c • a : Corner p hp) : A) = c • (a : A) := rfl

theorem corner_ext {p : A} {hp : IsStarProjection p} {a b : Corner p hp}
    (h : (a : A) = (b : A)) : a = b := Subtype.ext h

theorem coe_corner_sum {p : A} {hp : IsStarProjection p} {κ : Type*} (s : Finset κ)
    (f : κ → Corner p hp) :
    ((∑ k ∈ s, f k : Corner p hp) : A) = ∑ k ∈ s, ((f k : A)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, coe_corner_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, coe_corner_add, ih]

/-- The corner is a ring with unit `p`. -/
noncomputable instance cornerRing (p : A) (hp : IsStarProjection p) : Ring (Corner p hp) :=
  { (inferInstance : NonUnitalRing (Corner p hp)) with
    one := (1 : Corner p hp)
    one_mul := fun a => Subtype.ext
      (show p * (a : A) = (a : A) from corner_left_unit hp (mem_cornerAlgebra_iff.mp a.2))
    mul_one := fun a => Subtype.ext
      (show (a : A) * p = (a : A) from corner_right_unit hp (mem_cornerAlgebra_iff.mp a.2)) }

noncomputable instance cornerNormedRing (p : A) (hp : IsStarProjection p) :
    NormedRing (Corner p hp) :=
  { (inferInstance : NonUnitalNormedRing (Corner p hp)), (cornerRing p hp) with }

noncomputable instance cornerAlgebraInstance (p : A) (hp : IsStarProjection p) :
    Algebra ℂ (Corner p hp) where
  algebraMap :=
    { toFun := fun c => c • (1 : Corner p hp)
      map_one' := one_smul ℂ _
      map_mul' := fun c c' => by
        show (c * c') • (1 : Corner p hp)
          = (c • (1 : Corner p hp)) * (c' • (1 : Corner p hp))
        rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ _
      map_add' := fun c c' => add_smul c c' _ }
  commutes' := fun c a => by
    show (c • (1 : Corner p hp)) * a = a * (c • (1 : Corner p hp))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  smul_def' := fun c a => by
    show c • a = (c • (1 : Corner p hp)) * a
    rw [smul_mul_assoc, one_mul]

noncomputable instance cornerNormedAlgebra (p : A) (hp : IsStarProjection p) :
    NormedAlgebra ℂ (Corner p hp) where
  norm_smul_le c a := norm_smul_le c a

/-- **The corner is a unital C-star algebra**, with unit `p`, in the norm inherited from
the ambient algebra. -/
noncomputable instance cornerCStarAlgebra (p : A) (hp : IsStarProjection p) :
    CStarAlgebra (Corner p hp) where

end Corner

/-! ### The ambient section algebra of the LIX tower -/

/-- The ambient homogeneous algebra `M_ι(C(X))`, realized as continuous matrix-valued
functions so that Mathlib's C-star instances apply directly.  It is a unital
C-star algebra whenever `X` is compact. -/
abbrev SectionAlgebra (X : Type*) [TopologicalSpace X] (ι : Type*) [Fintype ι]
    [DecidableEq ι] := C(X, CStarMatrix ι ι ℂ)

/-! ### Instance diagnostics for the ambient algebra -/

section Diagnostics

example (ι : Type*) [Fintype ι] [DecidableEq ι] : Mul (CStarMatrix ι ι ℂ) := inferInstance

example (ι : Type*) [Fintype ι] [DecidableEq ι] :
    NonUnitalNonAssocSemiring (CStarMatrix ι ι ℂ) := inferInstance

example (ι : Type*) [Fintype ι] [DecidableEq ι] : ContinuousMul (CStarMatrix ι ι ℂ) :=
  inferInstance

example (ι : Type*) [Fintype ι] [DecidableEq ι] : IsTopologicalSemiring (CStarMatrix ι ι ℂ) :=
  inferInstance

example (ι : Type*) [Fintype ι] [DecidableEq ι] : CStarAlgebra (CStarMatrix ι ι ℂ) :=
  inferInstance

example (X : Type*) [TopologicalSpace X] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Ring C(X, CStarMatrix ι ι ℂ) := inferInstance

example (X : Type*) [TopologicalSpace X] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    StarRing C(X, CStarMatrix ι ι ℂ) := inferInstance

example (X : Type*) [TopologicalSpace X] [CompactSpace X] (ι : Type*) [Fintype ι]
    [DecidableEq ι] : CStarAlgebra C(X, CStarMatrix ι ι ℂ) := inferInstance

example (X : Type*) [TopologicalSpace X] [CompactSpace X] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (a b c : SectionAlgebra X ι) : a * b * c = a * (b * c) :=
  mul_assoc a b c

/- **Not a diagnostic that can be stated with the generic lemmas.** The two are defeq but not the same term. A bundled
query (`Ring`, `StarRing`, `CStarAlgebra`, or `Semigroup` via `mul_assoc` above) commits to
one internally-consistent instance throughout and succeeds, as the examples above show; a
bare `Mul (SectionAlgebra X ι)` elaborated fresh for `a * (b + c) = a * b + a * c` or
`star (a * b) = star b * star a` picks up the *other* branch of the diamond, for which no
`LeftDistribClass`/compatible `star` instance is registered, and `mul_add`/`star_mul` fail
outright rather than merely being slow. -/

end Diagnostics

/-! ### Passing between matrices of functions and functions of matrices -/

section Bridge

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix of continuous scalar functions, viewed as a continuous matrix-valued
function.  This is the identification `M_ι(C(X)) ≅ C(X, M_ι)`. -/
def ofFunctionMatrix (M : Matrix ι ι C(X, ℂ)) : SectionAlgebra X ι :=
  ⟨fun x => CStarMatrix.ofMatrix (matEval x M), by
    show Continuous fun x => (matEval x M : Matrix ι ι ℂ)
    exact continuous_matrix fun i j => (M i j).continuous⟩

@[simp]
theorem ofFunctionMatrix_apply (M : Matrix ι ι C(X, ℂ)) (x : X) (i j : ι) :
    ofFunctionMatrix M x i j = M i j x := rfl

theorem ofFunctionMatrix_mul (M N : Matrix ι ι C(X, ℂ)) :
    ofFunctionMatrix (M * N) = ofFunctionMatrix M * ofFunctionMatrix N := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (M * N)) i j = ((ofFunctionMatrix M * ofFunctionMatrix N) x) i j
  rw [matEval_mul]
  rfl

theorem ofFunctionMatrix_star (M : Matrix ι ι C(X, ℂ)) :
    ofFunctionMatrix (star M) = star (ofFunctionMatrix M) := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (star M)) i j = ((star (ofFunctionMatrix M)) x) i j
  rw [Matrix.star_eq_conjTranspose, matEval_conjTranspose, Matrix.conjTranspose_apply]
  rfl

theorem ofFunctionMatrix_add (M N : Matrix ι ι C(X, ℂ)) :
    ofFunctionMatrix (M + N) = ofFunctionMatrix M + ofFunctionMatrix N := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (M + N)) i j = ((ofFunctionMatrix M + ofFunctionMatrix N) x) i j
  rfl

theorem ofFunctionMatrix_smul (c : ℂ) (M : Matrix ι ι C(X, ℂ)) :
    ofFunctionMatrix (c • M) = c • ofFunctionMatrix M := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (c • M)) i j = ((c • ofFunctionMatrix M) x) i j
  rfl

theorem ofFunctionMatrix_zero : ofFunctionMatrix (0 : Matrix ι ι C(X, ℂ)) = 0 := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (0 : Matrix ι ι C(X, ℂ))) i j = ((0 : SectionAlgebra X ι) x) i j
  rw [matEval_zero]
  rfl

theorem ofFunctionMatrix_injective :
    Function.Injective (ofFunctionMatrix : Matrix ι ι C(X, ℂ) → SectionAlgebra X ι) := by
  intro M N h
  refine matrix_ext_of_matEval fun x => ?_
  exact CStarMatrix.ofMatrix.injective (DFunLike.congr_fun h x)

theorem ofFunctionMatrix_one : ofFunctionMatrix (1 : Matrix ι ι C(X, ℂ)) = 1 := by
  refine ContinuousMap.ext fun x => CStarMatrix.ext fun i j => ?_
  show (matEval x (1 : Matrix ι ι C(X, ℂ))) i j = ((1 : SectionAlgebra X ι) x) i j
  rw [matEval_one]
  rfl

theorem isStarProjection_ofFunctionMatrix {M : Matrix ι ι C(X, ℂ)}
    (h : IsStarProjection M) : IsStarProjection (ofFunctionMatrix M) where
  isIdempotentElem := by
    show ofFunctionMatrix M * ofFunctionMatrix M = ofFunctionMatrix M
    rw [← ofFunctionMatrix_mul, h.isIdempotentElem.eq]
  isSelfAdjoint := by
    show star (ofFunctionMatrix M) = ofFunctionMatrix M
    rw [← ofFunctionMatrix_star, h.isSelfAdjoint.star_eq]

end Bridge

end

end STW59
end K1Injectivity
