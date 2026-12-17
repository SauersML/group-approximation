/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.SmallSimplices

/-! # The subcomplex of `𝒰`-small singular chains -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology

namespace K1Injectivity.Singular

open AffineBarycentricSubdivision

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-! ## 1. The small-chain submodule -/

/-- **Induction principle for the small-chain submodule.** To prove a property
`p` of every chain in `smallChainSubmodule R X 𝒰 n`, it suffices to prove it for
the small generators and check that it is preserved under `0`, addition and
scalar multiplication. -/
theorem smallChainSubmodule_induction
    {𝒰 : OpenCoverData X} {n : ℕ}
    {p : singularChainGroup R X n → Prop}
    (mem : ∀ σ : singularSimplices X n, IsSmallSimplex 𝒰 σ → p (chainGenerator R X n σ))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (a : R) x, p x → p (a • x))
    {c : singularChainGroup R X n} (hc : c ∈ smallChainSubmodule R X 𝒰 n) :
    p c := by
  refine Submodule.span_induction (p := fun x _ => p x) ?_ zero ?_ ?_ hc
  · rintro x ⟨σ, hσ, rfl⟩
    exact mem σ hσ
  · intro x y _ _ hx hy
    exact add x y hx hy
  · intro a x _ hx
    exact smul a x hx

end K1Injectivity.Singular
