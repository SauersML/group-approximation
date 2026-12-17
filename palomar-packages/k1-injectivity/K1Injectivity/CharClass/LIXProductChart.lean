/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXProjectiveChartDeriv
public import K1Injectivity.CharClass.LIXSectionLocalHomeo

/-! # The product chart at the full rank -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The projective block over the whole tower -/

/-- The projective block of the section, over every factor at once. -/
def cpChartSectionPi (dd : Fin ℓ → ℕ) (z : ∀ j : Fin ℓ, Fin (dd j) → ℂ) :
    ∀ j : Fin ℓ, Fin (dd j) → ℂ :=
  fun j => cpChartSection (z j)

/-- Componentwise conjugation over the whole tower. -/
def conjPiPiCLE (dd : Fin ℓ → ℕ) :
    (∀ j : Fin ℓ, Fin (dd j) → ℂ) ≃L[ℝ] (∀ j : Fin ℓ, Fin (dd j) → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun j => conjPiCLE (dd j)

theorem proj_comp_conjPiPiCLE (j : Fin ℓ) :
    (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun k : Fin ℓ => Fin (dd k) → ℂ) j).comp
      (conjPiPiCLE dd : _ →L[ℝ] _)
      = (conjPiCLE (dd j) : (Fin (dd j) → ℂ) →L[ℝ] (Fin (dd j) → ℂ)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun k : Fin ℓ => Fin (dd k) → ℂ) j) := by
  refine ContinuousLinearMap.ext fun z => ?_
  funext i
  simp [conjPiPiCLE]

/-- **The strict derivative of the projective block at the origin.** -/
theorem hasStrictFDerivAt_cpChartSectionPi :
    HasStrictFDerivAt (cpChartSectionPi dd)
      ((conjPiPiCLE dd : (∀ j : Fin ℓ, Fin (dd j) → ℂ) →L[ℝ] _)) 0 := by
  refine hasStrictFDerivAt_pi'.mpr fun j => ?_
  have h := (hasStrictFDerivAt_cpChartSection (d := dd j)).comp (0 : ∀ k : Fin ℓ, Fin (dd k) → ℂ)
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin ℓ => Fin (dd k) → ℂ) j).hasStrictFDerivAt
  rw [← proj_comp_conjPiPiCLE (dd := dd) j] at h
  exact h

/-! ## 2. The projective factor of the chart -/

/-- The projective factor, from the inverse function theorem. -/
def cpLocalHomeo (dd : Fin ℓ → ℕ) :
    OpenPartialHomeomorph (∀ j : Fin ℓ, Fin (dd j) → ℂ) (∀ j : Fin ℓ, Fin (dd j) → ℂ) :=
  (hasStrictFDerivAt_cpChartSectionPi (dd := dd)).toOpenPartialHomeomorph
    (cpChartSectionPi dd)

theorem cpChartSectionPi_zero :
    cpChartSectionPi dd (0 : ∀ j : Fin ℓ, Fin (dd j) → ℂ) = 0 := by
  funext j i
  simp [cpChartSectionPi, cpChartSection]

theorem zero_mem_cpLocalHomeo_source :
    (0 : ∀ j : Fin ℓ, Fin (dd j) → ℂ) ∈ (cpLocalHomeo dd).source :=
  (hasStrictFDerivAt_cpChartSectionPi (dd := dd)).mem_toOpenPartialHomeomorph_source

theorem cpLocalHomeo_zero :
    cpLocalHomeo dd (0 : ∀ j : Fin ℓ, Fin (dd j) → ℂ)
      = (0 : ∀ j : Fin ℓ, Fin (dd j) → ℂ) := by
  rw [show cpLocalHomeo dd (0 : ∀ j : Fin ℓ, Fin (dd j) → ℂ)
      = cpChartSectionPi dd 0 from
    congrFun (hasStrictFDerivAt_cpChartSectionPi
      (dd := dd)).toOpenPartialHomeomorph_coe 0]
  exact cpChartSectionPi_zero

/-! ## 3. The product -/

/-- **The product chart**, the trivial block times the projective block. -/
def lixProductChart (dd : Fin ℓ → ℕ) :
    OpenPartialHomeomorph (ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      ((Fin 3 → ℂ) × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) :=
  eulerLocalHomeo.prod (cpLocalHomeo dd)

theorem zero_mem_lixProductChart_source :
    ((0, 0) : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) ∈ (lixProductChart dd).source :=
  ⟨zero_mem_eulerLocalHomeo_source, zero_mem_cpLocalHomeo_source⟩

theorem lixProductChart_zero :
    lixProductChart dd ((0, 0) : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      = ((0, 0) : (Fin 3 → ℂ) × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) := by
  refine Prod.ext ?_ ?_
  · exact eulerLocalHomeo_zero
  · exact cpLocalHomeo_zero

end K1Injectivity.CharClass
