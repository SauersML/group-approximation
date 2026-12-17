/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Free presentations of finitely generated rings
-/

@[expose] public section

namespace GroupApproximation

universe u

variable (R : Type u) [Ring R]

/-- Every finitely generated unital associative ring is a quotient of a free
`ℤ`-algebra on a finite type.  By
`finiteType_int_iff_exists_finset_subring_closure_eq_top` the hypothesis is
just finite generation as a ring. -/
theorem exists_finite_freeAlgebraInt_surjection [Algebra.FiniteType ℤ R] :
    ∃ (X : Type u) (_ : Fintype X) (f : FreeAlgebra ℤ X →ₐ[ℤ] R),
      Function.Surjective f :=
  (Algebra.FiniteType.iff_quotient_freeAlgebra' (R := ℤ) (A := R)).mp inferInstance

/-- Ring-homomorphism form of `exists_finite_freeAlgebraInt_surjection`, which
is the shape consumed by `SteinbergGroup.ringMap`. -/
theorem exists_finite_freeAlgebraInt_ringHom_surjection [Algebra.FiniteType ℤ R] :
    ∃ (X : Type u) (_ : Fintype X) (f : FreeAlgebra ℤ X →+* R),
      Function.Surjective f := by
  obtain ⟨X, hX, f, hf⟩ := exists_finite_freeAlgebraInt_surjection R
  exact ⟨X, hX, f.toRingHom, hf⟩

end GroupApproximation
