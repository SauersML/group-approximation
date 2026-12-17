/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CoversOnceOnto
public import AsphericalHopfQuestion.Aspherical.Statement

/-!
# The answer with a map that is onto on the fundamental group

* `OntoAnswerIn n`: in dimension `n` there is a closed orientable aspherical manifold with a self-map of
  degree one that is onto on the fundamental group, but not injective.
* `OntoAnswerIn.nonHopfAnswerIn`: the fundamental group of the manifold is not Hopfian.

This file proves none of the answers.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open AsphericalHopfQuestion.Construction

/-- In dimension `n` there is a closed orientable aspherical manifold with a self-map of degree one that
is onto on the fundamental group at every base point, and not injective at some base point. -/
def OntoAnswerIn (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧ IsAspherical M ∧ IsDegreeOneWithKernel n f ∧
      ∀ x : M, Function.Surjective (FundamentalGroup.map f x)

/-- **The fundamental group of the manifold is not Hopfian.**  Its endomorphism is the map of the
fundamental groups, followed by an isomorphism for a path back to the base point. -/
theorem OntoAnswerIn.nonHopfAnswerIn {n : ℕ} (h : OntoAnswerIn n) : NonHopfAnswerIn n := by
  obtain ⟨M, _, f, hM, hA, hf, hs⟩ := h
  obtain ⟨x, hx⟩ := hf.notInjective
  obtain ⟨hc⟩ := hM.charts
  haveI := hM.connected
  haveI : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  haveI : PathConnectedSpace M := .of_locallyPathConnectedSpace
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (f x) x)
  refine ⟨M, inferInstance, f, hM, hA, hf, x, e.toMonoidHom.comp (FundamentalGroup.map f x),
    e.surjective.comp (hs x), fun h ↦ hx ?_⟩
  have h' : Function.Injective (e ∘ FundamentalGroup.map f x) := h
  exact h'.of_comp

/-- The composite of two maps that are onto on the fundamental group is onto. -/
theorem surjective_map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} {x : X}
    (hf : Function.Surjective (FundamentalGroup.map f x))
    (hg : Function.Surjective (FundamentalGroup.map g (f x))) :
    Function.Surjective (FundamentalGroup.map (g.comp f) x) := by
  intro c
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  have h1 : FundamentalGroup.map (g.comp f) x a
      = FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) :=
    congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.map_comp (p := a.toPath) (f := f) (g := g))
  exact ⟨a, h1.trans ((congrArg (FundamentalGroup.map g (f x)) ha).trans hb)⟩

end AsphericalHopfQuestion.Aspherical
