/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLHRingData
public import K1Injectivity.CharClass.LemmaTwoTopClass
public import K1Injectivity.CharClass.LerayHirschCompact

/-! # The degreewise mod-2 Chern classes on the mapping-torus base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

variable {ℓ : ℕ}

open scoped Classical in
/-- **The degreewise mod-2 Chern classes** of a projection-valued family on the
mapping-torus base.  Total: zero off the families of constant positive rank. -/
def lixChern (dd : Fin ℓ → ℕ) : LixChernDeg dd :=
  fun P hcont hproj k =>
    have : CompactSpace ↥sphereOne :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have : Nonempty ↥sphereOne :=
      (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    if h : ∃ s : ℕ, 1 ≤ s ∧ ∀ x, (⟨P, hcont, hproj⟩ : Bundle _ _).rank x = s then
      TotalH.component (lixN dd) (2 * k)
        ((LHCast.lerayHirschData_of_graded
          (LH.lerayHirschGraded_compact (⟨P, hcont, hproj⟩ : Bundle _ _)
            h.choose h.choose_spec.2 h.choose_spec.1)).chern k)
    else 0

end

end CharClass
end K1Injectivity
