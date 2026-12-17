/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion

/-!
# Self-maps of degree one of closed aspherical manifolds: the statement

This file states the negative answers as propositions and proves none of them.  They are proved in
`LargeAnswer.lean`.

Hopf's question for aspherical manifolds: is every self-map of degree `±1` of a closed orientable
aspherical manifold a homotopy equivalence?  S. Ivanov (MathOverflow 20827, 2010) asks whether the
fundamental groups of these manifolds are Hopfian; C. Neofytidis (arXiv:2211.06803, Problems 2.11
and 2.12) asks both.

Homology, closed orientable manifolds and degree one are those of `Construction.Statement`,
unchanged.

* *Aspherical*: connected, and all homotopy groups in degree at least two vanish.  For manifolds
  this is equivalent to "the universal cover is contractible" (Whitehead's theorem, not used here).
* `NonHopfAnswerIn n`: in dimension `n` the answer is no, already on the fundamental group, and this group has a surjective endomorphism that is not
  injective, so it is not Hopfian.  That this endomorphism comes from the map is not stated.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory AsphericalHopfQuestion.Construction
open scoped Manifold ContDiff

/-- `M` is aspherical: connected, and its homotopy groups in degree at least two vanish. -/
def IsAspherical (M : Type) [TopologicalSpace M] : Prop :=
  ConnectedSpace M ∧ ∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)

/-- `f` has degree one and is not injective on the fundamental group.  So it is not a homotopy
equivalence; this is stated too, to make the answer readable. -/
structure IsDegreeOneWithKernel (n : ℕ) {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop where
  degree : HasDegreeOne n f
  notInjective : ∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)
  notEquivalence : ¬ IsHomotopyEquivalence f

/-- In dimension `n` there is a closed orientable aspherical manifold with a self-map of degree one
that is not injective on the fundamental group, and this group has a surjective endomorphism that is
not injective. -/
def NonHopfAnswerIn (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧ IsAspherical M ∧ IsDegreeOneWithKernel n f ∧
      ∃ (x : M) (φ : FundamentalGroup M x →* FundamentalGroup M x),
        Function.Surjective φ ∧ ¬ Function.Injective φ

end AsphericalHopfQuestion.Aspherical
