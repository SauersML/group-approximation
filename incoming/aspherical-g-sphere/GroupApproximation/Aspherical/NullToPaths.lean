import Mathlib

/-!
# Spaces whose maps to spaces of paths are homotopic to constant maps

`NullToPaths K` says that every continuous map from `K` to a space of paths `Path x y`, in any
space, is homotopic to a constant map.  It depends only on the homotopy type of `K`.

For a finite complex `K` this holds if and only if `K` is connected and acyclic: a space of paths
has commutative fundamental group.  `BalancedComplex.lean` proves it for the complexes of certain
presentations, without homology.
-/

namespace GroupApproximation.Aspherical

open ContinuousMap

/-- Every map from `K` to a space of paths is homotopic to a constant map. -/
def NullToPaths (K : Type) [TopologicalSpace K] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (x y : Z) (f : C(K, Path x y)), f.Nullhomotopic

theorem NullToPaths.of_homotopyEquiv {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    (e : ContinuousMap.HomotopyEquiv K L) (h : NullToPaths L) : NullToPaths K := by
  intro Z _ x y f
  obtain ⟨p, hp⟩ := h Z x y (f.comp e.invFun)
  have h₁ : (f.comp (e.invFun.comp e.toFun)).Homotopic (f.comp (ContinuousMap.id K)) :=
    (ContinuousMap.Homotopic.refl f).comp e.left_inv
  have h₂ : ((f.comp e.invFun).comp e.toFun).Homotopic
      ((ContinuousMap.const L p).comp e.toFun) := hp.comp (ContinuousMap.Homotopic.refl e.toFun)
  exact ⟨p, h₁.symm.trans h₂⟩

end GroupApproximation.Aspherical
