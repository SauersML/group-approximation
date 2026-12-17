/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarStateSeparation
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductConcrete

/-!
# The GNS representations of states, as a jointly isometric family
-/

@[expose] public section

namespace GroupApproximation
namespace CStarState

open scoped ComplexOrder InnerProductSpace

universe u

/-! ## States, bundled -/

/-- A **state** on a unital C⋆-algebra, in the order-free spelling of this
development: a unital contraction.  By `CStarStateSeparation` such a
functional is automatically positive (real on selfadjoint elements,
nonnegative on `star x * x`), which is Kadison's characterization; bundling
the unital-contraction side keeps the definition free of order instances. -/
structure State (A : Type u) [CStarAlgebra A] where
  /-- The underlying continuous linear functional. -/
  toCLM : A →L[ℂ] ℂ
  /-- A state is unital. -/
  map_one : toCLM 1 = 1
  /-- A state is a contraction. -/
  norm_le : ‖toCLM‖ ≤ 1

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]

/-- States are positive on elements of the form `star x * x`, with real
value: the order-free Kadison positivity, restated on the bundle. -/
theorem State.star_mul_self_nonneg (φ : State A) (x : A) :
    0 ≤ (φ.toCLM (star x * x)).re ∧ (φ.toCLM (star x * x)).im = 0 :=
  state_apply_star_mul_self_nonneg φ.toCLM φ.map_one φ.norm_le x

/-! ## The spectral-order bridge and the GNS space

Everything in this section mentions the spectral order; nothing outside it
does. -/

section SpectralBridge

noncomputable local instance (priority := 0) instSpectralOrder :
    PartialOrder A :=
  CStarAlgebra.spectralOrder A

noncomputable local instance (priority := 0) instSpectralStarOrdered :
    StarOrderedRing A :=
  CStarAlgebra.spectralOrderedRing A

end SpectralBridge

/-! ## The joint isometry and separation -/

end CStarState
end GroupApproximation
