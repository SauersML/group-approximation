/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Theta

/-!
# What the sphere has to satisfy

`Sphere` is defined in `Theta.lean`.  This file states the two results about it.

* `StatementD`: for every finite graph the sphere exists, in every large dimension.  Proved in
  `Fan.lean`.
* `StatementLink`: the cone on the link of a clique is a space `ℝ^m`.  Proved in `Link.lean`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-- The point of the space of the fan. -/
def Sphere.toFan {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (x : S.U → ℝ) : I → ℝ :=
  ∑ v, x v • S.w v

/-- The rays of the doubled complex are the unit vectors, and there are `k` more coordinates. -/
def Sphere.IsUnit {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (S : Sphere G ((V × Bool) ⊕ Fin k)) : Prop :=
  ∀ a, S.w (S.ι a) = Pi.single (Sum.inl a) 1

/-- The sphere exists in large dimension: the space of the fan has dimension `2 |V| + k`. -/
def StatementD : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    ∃ S : Sphere G ((V × Bool) ⊕ Fin k), S.IsUnit

/-- The cone on the link of the pairs of all `y` in `C`. -/
def Sphere.linkCone {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (C : Set V) :
    Set (S.U → ℝ) :=
  {x | x ∈ CliqueCone S.H ∧ ∀ y ∈ C, ∀ b, x (S.ι (y, b)) = 0 ∧
    ∀ v, x v ≠ 0 → S.H.Adj (S.ι (y, b)) v}

/-- The cone on the link of a clique is a space `ℝ^m`, and the homeomorphism
commutes with scaling.  So the part with all coordinates `≤ 1` is a ball, and the part with largest
coordinate `1` is its sphere. -/
def StatementLink : Prop :=
  ∀ (V I : Type) [Fintype I] (G : SimpleGraph V) (S : Sphere G I) (C : Finset V),
    G.IsClique (C : Set V) →
      ∃ e : S.linkCone (C : Set V) ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card)),
        ∀ (s : ℝ) (x y : S.linkCone (C : Set V)), 0 ≤ s → (y : S.U → ℝ) = s • (x : S.U → ℝ) →
          e y = s • e x

end

end AsphericalHopfQuestion.Aspherical
