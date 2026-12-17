/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernSliceNaturality
public import K1Injectivity.CharClass.CohomologyLIXSliceBridge
public import K1Injectivity.CharClass.LIXChernValue

/-! # The mod-2 Chern classes of a family on `N`, restricted to the slice -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-- **The slice of `lixN`** as a continuous map of the concrete bases: `y ↦ (p₁, (q₅, y))`. -/
def lixSliceMap (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne) (q5 : ↥(unitVectors (Fin 3))) :
    C(baseY dd, ↥sphereOne × baseM dd) :=
  ⟨fun y => (p1, (q5, y)),
    continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩

theorem cmap_lixSliceMap (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne)
    (q5 : ↥(unitVectors (Fin 3))) :
    cmap (lixSliceMap dd p1 q5) = lixSlice dd p1 q5 := rfl

/-- **Naturality of `lixChern` along the slice of `lixN`.**  For a family of
constant positive rank, the classes restricted to the slice are the classes of the
restricted family over `baseY dd`.

The rank hypothesis is exactly the branch condition of `lixChern`, so no
generality is lost: off that branch `lixChern` is `0` by fiat and there is nothing
to be natural about. -/
theorem pull_lixChern_lixSlice (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne)
    (q5 : ↥(unitVectors (Fin 3))) (P : LixFamily dd) (hcont : Continuous P)
    (hproj : ∀ p, IsStarProjection (P p)) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : ∀ x, (⟨P, hcont, hproj⟩ :
      Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)).rank x = s) (k : ℕ) :
    pull (lixSlice dd p1 q5) (2 * k) (lixChern dd P hcont hproj k)
      = LH.chernOf (comap (lixSliceMap dd p1 q5)
          (⟨P, hcont, hproj⟩ :
            Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))) s
          (fun y => hs (lixSliceMap dd p1 q5 y)) hs1 k := by
  have hcomap := LH.chern_comap (lixSliceMap dd p1 q5)
    (⟨P, hcont, hproj⟩ : Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)) s hs hs1 k
  have h2 : LH.chernOf (comap (lixSliceMap dd p1 q5)
        (⟨P, hcont, hproj⟩ :
          Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))) s
        (fun y => hs (lixSliceMap dd p1 q5 y)) hs1 k
      = pull (lixSlice dd p1 q5) (2 * k)
          (TotalH.component (TopCat.of (↥sphereOne × baseM dd)) (2 * k)
            ((LHCast.lerayHirschData_of_graded
              (LH.lerayHirschGraded_compact
                (⟨P, hcont, hproj⟩ :
                  Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))
                s hs hs1)).chern k)) := by
    simp only [LH.chernOf]
    rw [hcomap, Wu.totalH_component_map, cmap_lixSliceMap]
    rfl
  rw [lixChern_eq_of_rank P hcont hproj s hs1 hs k]
  exact h2.symm

end

end CharClass
end K1Injectivity
