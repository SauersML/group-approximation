/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoParity

/-! # Lemma 2, assembled from Steps A, C and D -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59
open K1Injectivity.AlgTop.CPn

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The two complements -/

/-- `s sᴴ`, the rank-one projection onto the tautological line of `S⁵`, sitting in the
trivial block of `V`. -/
def sProj (m : baseM dd) : Matrix (VIdx dd) (VIdx dd) ℂ :=
  Matrix.fromBlocks (rankOneProj (bVec m)) 0 0 0

/-- `e eᴴ`, the rank-one projection onto the constant line `ℂ e₃`. -/
def eProj (_m : baseM dd) : Matrix (VIdx dd) (VIdx dd) ℂ :=
  Matrix.fromBlocks (rankOneProj eThree) 0 0 0

/-- `F ⊕ H`, the complement of the section `s` in `V`. -/
def FHmat (m : baseM dd) : Matrix (VIdx dd) (VIdx dd) ℂ := Vmat m - sProj m

/-- `𝟏² ⊕ H`, the complement of the section `e` in `V`. -/
def EHmat (m : baseM dd) : Matrix (VIdx dd) (VIdx dd) ℂ := Vmat m - eProj m

/-- `F ⊕ H` really is `(𝟏³ − x xᴴ) ⊕ H`; the first block is the repo's `STW59.Fproj`
evaluated at the point of `S⁵`. -/
theorem FHmat_eq_fromBlocks (m : baseM dd) :
    FHmat m = Matrix.fromBlocks (1 - rankOneProj (bVec m)) 0 0 (Hmat m) := by
  rw [FHmat, Vmat, sProj]
  ext p q
  cases p <;> cases q <;> simp [Matrix.sub_apply]

/-- `𝟏² ⊕ H` really is `(𝟏³ − e₃ e₃ᴴ) ⊕ H`. -/
theorem EHmat_eq_fromBlocks (m : baseM dd) :
    EHmat m = Matrix.fromBlocks (1 - rankOneProj eThree) 0 0 (Hmat m) := by
  rw [EHmat, Vmat, eProj]
  ext p q
  cases p <;> cases q <;> simp [Matrix.sub_apply]

/-! ## 2. Murray--von Neumann equivalence of continuous fields -/

/-- Murray--von Neumann equivalence in the continuous-field model: a continuous field of
partial isometries with the prescribed initial and final projections. -/
def ContinuousMvNEquiv {ι M : Type*} [Fintype ι] [TopologicalSpace M]
    (P Q : M → Matrix ι ι ℂ) : Prop :=
  ∃ w : M → Matrix ι ι ℂ, Continuous w ∧ (∀ m, (w m)ᴴ * w m = P m) ∧ (∀ m, w m * (w m)ᴴ = Q m)

/-! ## 3. Step A's output -/

/-- **What Step A produces.** A continuous unitary of the whole matrix algebra which
preserves `V` and carries the section `e` to the section `s`. -/
def HasStepAUnitary (dd : Fin ℓ → ℕ) : Prop :=
  ∃ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G ∧
    (∀ m, IsCornerUnitary (Vmat m) (G m)) ∧
    (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0)

/-! ## 4. The contradiction -/

/-- **Steps A, C and D are inconsistent.**

`topClass` stands for the top mod-2 Chern class of a rank-`r` bundle over
`S¹ × S⁵ × Y`, valued in any type with a zero; `stepC` is the odd side and `stepD` the
even side. -/
theorem false_of_stepC_stepD {K : Type*} [Zero K]
    (topClass : (↥sphereOne × baseM dd →
      Matrix (VIdx dd ⊕ VIdx dd) (VIdx dd ⊕ VIdx dd) ℂ) → K)
    (hA : HasStepAUnitary dd)
    (stepC : ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) →
      topClass (mappingTorus Vmat G circHoriz circHeight) ≠ 0)
    (stepD : ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      topClass (mappingTorus Vmat G circHoriz circHeight) = 0) :
    False := by
  obtain ⟨G, hGc, hGu, hGe⟩ := hA
  exact stepC G hGc hGu hGe (stepD G hGc hGu)

/-- **Lemma 2**, in the continuous-field model: over `S⁵ × Y` the complements `F ⊕ H` and
`𝟏² ⊕ H` of the two unit sections of `V = 𝟏³ ⊕ H` are not Murray--von Neumann
equivalent. -/
theorem not_continuousMvNEquiv {K : Type*} [Zero K]
    (topClass : (↥sphereOne × baseM dd →
      Matrix (VIdx dd ⊕ VIdx dd) (VIdx dd ⊕ VIdx dd) ℂ) → K)
    (stepA : ContinuousMvNEquiv (FHmat (dd := dd)) EHmat → HasStepAUnitary dd)
    (stepC : ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) →
      topClass (mappingTorus Vmat G circHoriz circHeight) ≠ 0)
    (stepD : ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      topClass (mappingTorus Vmat G circHoriz circHeight) = 0) :
    ¬ ContinuousMvNEquiv (FHmat (dd := dd)) EHmat :=
  fun h => false_of_stepC_stepD topClass (stepA h) stepC stepD

end K1Injectivity.CharClass
