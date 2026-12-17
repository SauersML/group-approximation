/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.CStarKOneInjectivityCriterion

/-! # The endpoint shape for STW Problem LIX -/

@[expose] public section

namespace K1Injectivity

universe u

noncomputable section

section Spectral

variable {A : Type u} [inst : CStarAlgebra A]

noncomputable local instance instSpectralPartialOrder (B : Type u) [CStarAlgebra B] :
    PartialOrder B := CStarAlgebra.spectralOrder B

local instance instSpectralStarOrderedRing (B : Type u) [CStarAlgebra B] :
    StarOrderedRing B := CStarAlgebra.spectralOrderedRing B

variable (A) in
/-- **The witness condition**, as a named proposition: `A` carries a unitary that is not
null-homotopic in `U(A)` but whose block sum `diag (u, 1)` is null-homotopic in `U(M_2(A))`.

`diagOne` and `CStarMat 2 A` elaborate only under `[PartialOrder A]` and
`[StarOrderedRing A]`, which the two local instances above fix to the spectral order; the same
existential written out under a differently named pair of local instances is a different term,
definitionally equal but not syntactically so, and joining the two then costs a transport
lemma. A producer should write `HasK1InjWitness A` and re-register the same two instances

    attribute [local instance] K1Injectivity.instSpectralPartialOrder
                               K1Injectivity.instSpectralStarOrderedRing

rather than declare its own. -/
def HasK1InjWitness : Prop :=
  ∃ u : unitary A, u ∉ unitaryComponentOne A ∧
    diagOne u ∈ unitaryComponentOne (CStarMat 2 A)

end Spectral

end

end K1Injectivity
