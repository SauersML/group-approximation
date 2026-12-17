/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# The complex of cliques of a graph, and group elements on its edges

* `CliqueCone H`: the functions with values `≥ 0` on the vertices of a graph `H` whose support is a
  clique.
* `Realization H`: the geometric realization of the complex of cliques of `H`.
* `Voltage G Γ`: an element of the group `Γ` for every oriented edge of `G`, multiplicative on
  triangles.  This is a covering of the complex of cliques with the group `Γ`.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

/-- The functions on the vertices with values `≥ 0` whose support is a clique. -/
def CliqueCone {U : Type} (H : SimpleGraph U) : Set (U → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ v w, v ≠ w → ¬ H.Adj v w → x v = 0 ∨ x w = 0}

/-- The geometric realization of the complex of cliques: finite support and sum one.  For a graph in
which every vertex has finitely many neighbours this is the usual topology. -/
def Realization {U : Type} (H : SimpleGraph U) : Set (U → ℝ) :=
  {x | x ∈ CliqueCone H ∧ (Function.support x).Finite ∧ ∑ᶠ v, x v = 1}

/-- A group element for each oriented edge of `G`, multiplicative on triangles, and `1` for a
vertex with itself.  This is a covering of the complex of cliques of `G` with the group `Γ`. -/
structure Voltage {V : Type} (G : SimpleGraph V) (Γ : Type) [Group Γ] where
  g : V → V → Γ
  self : ∀ y, g y y = 1
  symm : ∀ y z, G.Adj y z → g z y = (g y z)⁻¹
  tri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → g x y * g y z = g x z

end AsphericalHopfQuestion.Aspherical
