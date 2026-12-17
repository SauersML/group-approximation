/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The free product `G ∗ ℤ` as an indexed free product

Mathlib has reduced words for the indexed free product `Monoid.CoprodI`, and none for the binary
free product `Monoid.Coprod`.  `binaryEquivIndexed` is the isomorphism between the two for the
factors `G` and `ℤ`.  The factor `ℤ` is lifted to the universe of `G`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination
namespace BinaryCoprodNormalForm

open Monoid Monoid.CoprodI

universe u

variable (G : Type u) [Group G]

/-- The two factors, in one universe. -/
def factor : Bool → Type u
  | false => G
  | true => ULift.{u} (Multiplicative ℤ)

instance factorGroup (i : Bool) : Group (factor G i) := by
  cases i <;> simp only [factor] <;> infer_instance

/-- The binary free product maps to the indexed free product of the same two
factors. -/
def toIndexed :
    Monoid.Coprod G (Multiplicative ℤ) →* CoprodI (factor G) :=
  Monoid.Coprod.lift
    (CoprodI.of (M := factor G) (i := false))
    ((CoprodI.of (M := factor G) (i := true)).comp
      MulEquiv.ulift.symm.toMonoidHom)

/-- The inverse map, defined by the indexed universal property. -/
def fromIndexed :
    CoprodI (factor G) →* Monoid.Coprod G (Multiplicative ℤ) :=
  CoprodI.lift fun i ↦ by
    cases i with
    | false =>
        exact (Monoid.Coprod.inl : G →* Monoid.Coprod G (Multiplicative ℤ))
    | true =>
        exact (Monoid.Coprod.inr : Multiplicative ℤ →*
          Monoid.Coprod G (Multiplicative ℤ)).comp
            MulEquiv.ulift.toMonoidHom

@[simp] theorem toIndexed_inl (g : G) :
    toIndexed G (Monoid.Coprod.inl g) = CoprodI.of (i := false) g := by
  simp [toIndexed]; rfl

@[simp] theorem toIndexed_inr (z : Multiplicative ℤ) :
    toIndexed G (Monoid.Coprod.inr z) =
      CoprodI.of (i := true) (MulEquiv.ulift.symm z) := by
  simp [toIndexed]; rfl

@[simp] theorem fromIndexed_of_false (g : G) :
    fromIndexed G (CoprodI.of (i := false) g) = Monoid.Coprod.inl g := by
  simp [fromIndexed]; rfl

@[simp] theorem fromIndexed_of_true (z : ULift.{u} (Multiplicative ℤ)) :
    fromIndexed G (CoprodI.of (i := true) z) =
      Monoid.Coprod.inr (MulEquiv.ulift z) := by
  simp [fromIndexed]; rfl

theorem fromIndexed_comp_toIndexed :
    (fromIndexed G).comp (toIndexed G) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · ext g
    simp
  · ext z
    simp

theorem toIndexed_comp_fromIndexed :
    (toIndexed G).comp (fromIndexed G) = MonoidHom.id _ := by
  apply CoprodI.ext_hom
  intro i
  cases i with
  | false =>
      refine MonoidHom.ext fun g ↦ ?_
      change toIndexed G (fromIndexed G (CoprodI.of (M := factor G) (i := false) g)) =
        CoprodI.of (M := factor G) (i := false) g
      exact (congrArg (toIndexed G) (fromIndexed_of_false G g)).trans (toIndexed_inl G g)
  | true =>
      refine MonoidHom.ext fun z ↦ ?_
      change toIndexed G (fromIndexed G (CoprodI.of (M := factor G) (i := true) z)) =
        CoprodI.of (M := factor G) (i := true) z
      exact (congrArg (toIndexed G) (fromIndexed_of_true G z)).trans
        (toIndexed_inr G (MulEquiv.ulift z))

/-- The binary and indexed free products are canonically isomorphic. -/
def binaryEquivIndexed :
    Monoid.Coprod G (Multiplicative ℤ) ≃*
      CoprodI (factor G) :=
  MonoidHom.toMulEquiv (toIndexed G) (fromIndexed G)
    (fromIndexed_comp_toIndexed G) (toIndexed_comp_fromIndexed G)

end BinaryCoprodNormalForm
end BorsukMutualDomination
