/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyAssoc
public import K1Injectivity.CharClass.RelativeExcision

/-! # The cup product of two relative cochains vanishes on small chains -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney
open K1Injectivity.Singular.AffineBarycentricSubdivision

noncomputable section

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-! ## 1. The two Alexander–Whitney faces stay inside -/

/-- A map of `SimplexCategory` as a continuous map between standard simplices in coordinates. -/
noncomputable def coordMap {n m : ℕ}
    (g : (SimplexCategory.mk n) ⟶ (SimplexCategory.mk m)) : C(Delta n, Delta m) :=
  ContinuousMap.comp ⟨(bridge m).symm, (bridge m).symm.continuous⟩
    (ContinuousMap.comp (SimplexCategory.toTop₀.map g).hom ⟨bridge n, (bridge n).continuous⟩)

/-- A face of a singular simplex, as a continuous map, is a composition. -/
theorem map_continuousMap (X : TopCat.{0}) {n m : ℕ}
    (g : (SimplexCategory.mk n) ⟶ (SimplexCategory.mk m)) (σ : singularSimplices X m) :
    singularSimplexAsContinuousMap X n ((TopCat.toSSet.obj X).map g.op σ)
      = (singularSimplexAsContinuousMap X m σ).comp (coordMap g) := by
  apply ContinuousMap.ext
  intro x
  have h := congrArg (fun q : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ↦ q (bridge n x))
    (toSSetObjEquiv_map_op_naturality X n m g σ)
  exact h.trans (congrArg (X.toSSetObjEquiv (Opposite.op (SimplexCategory.mk m)) σ)
    ((bridge m).apply_symm_apply _).symm)

/-- The front face, as a continuous map. -/
theorem frontSimplex_continuousMap (X : TopCat.{0}) (p q : ℕ)
    (σ : singularSimplices X (p + q)) :
    singularSimplexAsContinuousMap X p (frontSimplex X p q σ)
      = (singularSimplexAsContinuousMap X (p + q) σ).comp (coordMap (frontFace p q)) :=
  map_continuousMap X (frontFace p q) σ

/-- The back face, as a continuous map. -/
theorem backSimplex_continuousMap (X : TopCat.{0}) (p q : ℕ)
    (σ : singularSimplices X (p + q)) :
    singularSimplexAsContinuousMap X q (backSimplex X p q σ)
      = (singularSimplexAsContinuousMap X (p + q) σ).comp (coordMap (backFace p q)) :=
  map_continuousMap X (backFace p q) σ

/-- **A front face of a simplex inside `S` is inside `S`.** -/
theorem isSubordinate_frontSimplex {S : Set X} {p q : ℕ}
    {σ : singularSimplices X (p + q)} (hσ : IsSubordinate S σ) :
    IsSubordinate S (frontSimplex X p q σ) :=
  hσ.comp_of_range_subset (coordMap (frontFace p q))
    (frontSimplex_continuousMap X p q σ)

/-- **A back face of a simplex inside `S` is inside `S`.** -/
theorem isSubordinate_backSimplex {S : Set X} {p q : ℕ}
    {σ : singularSimplices X (p + q)} (hσ : IsSubordinate S σ) :
    IsSubordinate S (backSimplex X p q σ) :=
  hσ.comp_of_range_subset (coordMap (backFace p q))
    (backSimplex_continuousMap X p q σ)

/-! ## 2. The combinatorial core -/

/-- **The core.**  On a simplex lying in `U` or in `V`, the cup product of a
`U`-vanishing cochain and a `V`-vanishing cochain is zero.  Which of the two
factors dies depends on which set the simplex lies in, and nothing else. -/
theorem cochainCup_eval_eq_zero_of_subordinate {U V : Set X} {p q : ℕ}
    {α : singularCochainGroup R X p} {β : singularCochainGroup R X q}
    (hα : α ∈ relCochainSubmodule R X U p) (hβ : β ∈ relCochainSubmodule R X V q)
    (σ : singularSimplices X (p + q)) (hσ : IsSubordinate U σ ∨ IsSubordinate V σ) :
    cochainEval (p + q) (cochainCup p q α β) σ = 0 := by
  rw [cochainCup_eval]
  rcases hσ with h | h
  · rw [hα _ (isSubordinate_frontSimplex h), zero_mul]
  · rw [hβ _ (isSubordinate_backSimplex h), mul_zero]

/-! ## 3. Against a two-member cover -/

/-- **The product kills every small simplex.** A simplex small for the two-member
cover lies in one of them, which is exactly the hypothesis of the core. -/
theorem cochainCup_mem_smallAnn (U V : Opens X) (hUV : U ⊔ V = ⊤) {p q : ℕ}
    {α : singularCochainGroup R X p} {β : singularCochainGroup R X q}
    (hα : α ∈ relCochainSubmodule R X (U : Set X) p)
    (hβ : β ∈ relCochainSubmodule R X (V : Set X) q) :
    cochainCup p q α β ∈ smallAnnSubmodule R X (twoSetCover U V hUV) (p + q) :=
  fun _ hσ => cochainCup_eval_eq_zero_of_subordinate hα hβ _
    (subordinate_or_of_isSmallSimplex U V hUV hσ)

end

end K1Injectivity.CharClass
