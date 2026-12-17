/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Light Steiner spanners: the definitions

The definitions of `LightRoadNetworks/Challenge.lean`, word for word, for use in the proof.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LightRoadNetworks/Challenge.lean` and `LightRoadNetworks/Defs.lean`)

set_option autoImplicit false

namespace LightRoadNetworks

variable {d : ℕ}

/-- The length of the segment with the end points `a` and `b`, for the unordered pair of `a` and `b`. -/
noncomputable def edgeLength : Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ :=
  Sym2.lift ⟨fun a b ↦ dist a b, fun a b ↦ dist_comm a b⟩

/-- The length of a shortest spanning tree of `P`: the smallest total length of the edges of a tree whose vertices are the
points of `P`. It is `0` if `P` has at most one point. -/
noncomputable def mstLength (P : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {l : ℝ | ∃ T : SimpleGraph P, T.IsTree ∧ l = ∑ᶠ e ∈ T.edgeSet, edgeLength (Sym2.map Subtype.val e)}

/-- The finite set `S` of segments is a Steiner spanner of `P` with stretch `1 + ε`: any two points `a`, `b` of `P` are joined
by a walk along segments of `S` whose length is at most `(1 + ε) * dist a b`. A segment is given by the unordered pair of its
end points, which need not be in `P`. -/
def IsSteinerSpanner (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) (ε : ℝ) :
    Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∃ w : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (EuclideanSpace ℝ (Fin d))))).Walk a b,
    (w.edges.map edgeLength).sum ≤ (1 + ε) * dist a b

-- END SHARED BLOCK

end LightRoadNetworks
