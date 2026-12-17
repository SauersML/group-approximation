/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyProjectiveParity

/-! # No odd cohomology on a dependent product of projective spaces -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

/-- **Peeling the last factor off a dependent product over `Fin (ℓ + 1)`.** -/
def baseYSnocHomeo (ℓ : ℕ) (dd : Fin (ℓ + 1) → ℕ) :
    (∀ j : Fin (ℓ + 1), CP (dd j))
      ≃ₜ ((∀ i : Fin ℓ, CP (dd i.castSucc)) × CP (dd (Fin.last ℓ))) where
  toFun f := (fun i => f i.castSucc, f (Fin.last ℓ))
  invFun p := Fin.lastCases p.2 p.1
  left_inv f := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · simp
  continuous_toFun :=
    Continuous.prodMk (continuous_pi fun i => continuous_apply _) (continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun j => ?_
    refine Fin.lastCases ?_ ?_ j
    · simpa using continuous_snd
    · intro i
      simpa using (continuous_apply i).fst'

/-- The absence of odd cohomology transports along a homeomorphism. -/
theorem noOddCohomology_of_homeomorph {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (hB : KnHemi.NoOddCohomology B) :
    KnHemi.NoOddCohomology A :=
  fun j hj => isZero_of_linearEquiv (pullEquivOfHomeomorph e j) (hB j hj)

/-- **A dependent product of projective spaces has no odd cohomology.** -/
theorem noOddCohomology_piCP :
    ∀ (ℓ : ℕ) (dd : Fin ℓ → ℕ),
      KnHemi.NoOddCohomology (∀ j : Fin ℓ, CP (dd j)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro dd j hj
    have : Subsingleton (∀ j : Fin 0, CP (dd j)) :=
      ⟨fun f g => funext fun i => i.elim0⟩
    have : Nonempty (∀ j : Fin 0, CP (dd j)) := ⟨fun i => i.elim0⟩
    exact cohomology_isZero_of_contractible _ j (by rw [Nat.odd_iff] at hj; omega)
  | succ e ih =>
    intro dd
    refine noOddCohomology_of_homeomorph (baseYSnocHomeo e dd) ?_
    exact noOddCohomology_prod_CP _ (ih fun i => dd i.castSucc) (dd (Fin.last e))

end KnCP

end

end K1Injectivity.CharClass
