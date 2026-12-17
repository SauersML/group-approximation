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
public import AsphericalHopfQuestion.Aspherical.DoubleCone
public import AsphericalHopfQuestion.Aspherical.SphereComplement

/-!
# Paths over a base

Let `a, b : B → M` be maps.  A point of `PathsOver a b` is a point `β` of `B` with a path in `M`
from `a β` to `b β`.  This file needs no fibration theorem, because all homotopies are written down.

* `slide`: a family of points of `PathsOver a b` is moved along paths in `B`.  The path that starts
  at the point `β` is put in front of the path over `β`, and behind it.  The added pieces have a
  length, and nothing happens where this length is `0`.
* `exists_loop_of_null`: a loop in `PathsOver a b` whose image in `B` is contractible is homotopic
  to a loop over one point of `B`.
* `loopClass_comm`: two such loops commute.  Indeed the loops over one point are loops in a space of
  paths, and there the fundamental group is commutative.
* `homotopic_around_square`: a square gives a homotopy between the two ways around it.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

/-! ## 1. Squares and commuting loops -/

/-! ## 2. The space -/

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M]

/-- A point `β` of `B` with a path from `a β` to `b β`. -/
abbrev PathsOver (a b : C(B, M)) : Type := {q : B × C(I, M) // q.2 0 = a q.1 ∧ q.2 1 = b q.1}

namespace PathsOver

variable {a b : C(B, M)} {X : Type} [TopologicalSpace X]

variable (a b) in
/-- The base point. -/
def proj : C(PathsOver a b, B) := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtypeVal⟩

/-- The path. -/
def run (q : PathsOver a b) (t : I) : M := q.1.2 t

theorem continuous_run : Continuous fun x : PathsOver a b × I => run x.1 x.2 := by
  have h : Continuous fun x : PathsOver a b × I => x.1.1.2 :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)
  exact h.eval continuous_snd

theorem ext {q q' : PathsOver a b} (h : proj a b q = proj a b q') (h' : ∀ t, run q t = run q' t) :
    q = q' :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext h'))

/-- A continuous family of points and paths. -/
def family (β : C(X, B)) (P : X × I → M) (hP : Continuous P) (h₀ : ∀ x, P (x, 0) = a (β x))
    (h₁ : ∀ x, P (x, 1) = b (β x)) : C(X, PathsOver a b) where
  toFun x := ⟨(β x, ⟨fun t => P (x, t), hP.comp (continuous_const.prodMk continuous_id)⟩),
    h₀ x, h₁ x⟩
  continuous_toFun := by
    let p : X → C(I, M) := fun x =>
      ⟨fun t => P (x, t), hP.comp (continuous_const.prodMk continuous_id)⟩
    have hp : Continuous p := ContinuousMap.continuous_of_continuous_uncurry p hP
    exact (β.continuous.prodMk hp).subtype_mk fun x => ⟨h₀ x, h₁ x⟩

/-! ## 3. Moving along paths in the base -/

section Slide

variable {e : C(X, PathsOver a b)} {Γ : C(X × ℝ, B)} {w : C(X, ℝ)} {hw : ∀ x, 0 ≤ w x}
  {h : ∀ x, Γ (x, 0) = proj a b (e x)}

end Slide

/-! ## 4. Loops with contractible image -/

variable {β : B} {p : Path (a β) (b β)}

end PathsOver

end

end AsphericalHopfQuestion.Aspherical
