/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneReduction

/-!
# Root estimates supplied directly by the integral control set

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public noncomputable section

namespace GroupApproximation

universe u v

namespace IntegralColumnPlaneRootReduction

open IntegralCharacterMass IntegralColumnPlaneReduction

/-! ### Quantitative transport between adjacent roots -/

/-! ### Reindexing the integral control set -/

/-- Reindex an ordered `A₂` root by a permutation of the three matrix
coordinates. -/
def reindexA2Root (e : Equiv.Perm (Fin 3)) (a : A2Root) : A2Root :=
  ⟨(e a.1.1, e a.1.2), e.injective.ne a.2⟩

/-- Reindexing an integral control element only reindexes its ordered root;
its coefficient is unchanged. -/
@[simp] theorem elementaryReindexEquiv_integralControlElement
    (X : Type u) [Fintype X] (e : Equiv.Perm (Fin 3))
    (p : A2Root × Option X) :
    elementaryReindexEquiv (R := FreeAlgebra ℤ X) e
        (integralControlElement X p) =
      integralControlElement X (reindexA2Root e p.1, p.2) := by
  exact elementaryReindexEquiv_elementaryRoot
    e p.1.1.1 p.1.1.2 p.1.2 (integralControlCoefficient X p.2)

/-- The integral control set is invariant under every permutation of the
three matrix coordinates. -/
theorem elementaryReindexEquiv_mem_integralControlSet
    (X : Type u) [Fintype X] (e : Equiv.Perm (Fin 3))
    {g : elementaryGroup (Fin 3) (FreeAlgebra ℤ X)}
    (hg : g ∈ integralControlSet X) :
    elementaryReindexEquiv (R := FreeAlgebra ℤ X) e g ∈
      integralControlSet X := by
  classical
  rw [integralControlSet, Finset.mem_image] at hg ⊢
  obtain ⟨p, _, rfl⟩ := hg
  exact ⟨(reindexA2Root e p.1, p.2), Finset.mem_univ _, by simp⟩

/-- The coordinate map which sends `0` to `i`, `1` to `k`, and `2` to the
remaining coordinate. -/
def orderedPairReindex (i k : Fin 3) : Fin 3 → Fin 3 :=
  ![i, k, a2ThirdIndex i k]

theorem orderedPairReindex_injective (i k : Fin 3) (hik : i ≠ k) :
    Function.Injective (orderedPairReindex i k) := by
  intro s t hst
  fin_cases i <;> fin_cases k <;> fin_cases s <;> fin_cases t <;>
    simp_all [orderedPairReindex, a2ThirdIndex]

/-- The coordinate permutation determined by an ordered pair of distinct
indices. -/
noncomputable def orderedPairReindexEquiv (i k : Fin 3) (hik : i ≠ k) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (orderedPairReindex i k)
    ⟨orderedPairReindex_injective i k hik,
      Finite.surjective_of_injective (orderedPairReindex_injective i k hik)⟩

@[simp] theorem orderedPairReindexEquiv_zero
    (i k : Fin 3) (hik : i ≠ k) :
    orderedPairReindexEquiv i k hik 0 = i := rfl

@[simp] theorem orderedPairReindexEquiv_one
    (i k : Fin 3) (hik : i ≠ k) :
    orderedPairReindexEquiv i k hik 1 = k := rfl

/-! ### Reduction to one fixed root -/

/-- The remaining integral coefficient estimate restricted to the fixed root
`(0,1)`.  The representation is still arbitrary, so coordinate reindexing can
transport this estimate to every ordered root. -/
def IntegralFixedRootCoefficientDisplacementBound
    (X : Type u) [Fintype X] (C : ℝ) : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E],
    ∀ (rho : elementaryGroup (Fin 3) (FreeAlgebra ℤ X) →* (E ≃ₗᵢ[ℝ] E))
      (z : E) (delta : ℝ),
      0 < delta →
        (∀ s ∈ integralControlSet X, ‖rho s z - z‖ < delta) →
          ∀ a : FreeAlgebra ℤ X,
            ‖rho (elementaryRoot (0 : Fin 3) (1 : Fin 3) (by decide) a) z - z‖ ≤
              C * delta

/-- Control of the fixed root `(0,1)` controls every root with exactly the
same constant.  Apply the fixed-root hypothesis to the representation
precomposed with the coordinate permutation sending `(0,1)` to `(i,k)`; the
preceding invariance theorem supplies near invariance for that representation.
-/
theorem rootCoefficientDisplacementBound_of_fixedRootBound
    (X : Type u) [Fintype X] {C : ℝ}
    (hfixed : IntegralFixedRootCoefficientDisplacementBound.{u, v} X C) :
    RootCoefficientDisplacementBound.{u, v}
      (FreeAlgebra ℤ X) (integralControlSet X) C := by
  intro E _ _ _ rho z delta hdelta hnear i k hik a
  let e : Equiv.Perm (Fin 3) := orderedPairReindexEquiv i k hik
  let rho' : elementaryGroup (Fin 3) (FreeAlgebra ℤ X) →* (E ≃ₗᵢ[ℝ] E) :=
    rho.comp (elementaryReindexEquiv (R := FreeAlgebra ℤ X) e).toMonoidHom
  have hnear' : ∀ s ∈ integralControlSet X, ‖rho' s z - z‖ < delta := by
    intro s hs
    exact hnear _ (elementaryReindexEquiv_mem_integralControlSet X e hs)
  have hbound := hfixed E rho' z delta hdelta hnear' a
  simpa [rho', e] using hbound

end IntegralColumnPlaneRootReduction

end GroupApproximation
