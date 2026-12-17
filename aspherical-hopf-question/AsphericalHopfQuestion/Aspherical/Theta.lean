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
public import AsphericalHopfQuestion.Aspherical.TorusGroup

/-!
# The space `Theta`

A sphere is given by a complete fan whose complex of cliques contains the doubled complex of a graph
`G`: two vertices for each vertex `y` of `G`.  This file has the definitions only.  The
covering exists by `thetaCover` in `ThetaCover.lean`, for a nonempty graph with
`Voltage.IsUniversal`.

* For each `y` the two coordinates are one complex number `om y`.  It is `1` if both are `0`.
* `Theta` is the part of the ball where all `‖om y‖ ≥ 1/4`, with equality for some `y`.
* The circle of `y` turns `om y` (`rot`); this stays in `Theta` where `‖om y‖ ≤ 1/2`.  And `Theta`
  contains a copy of the complex of cliques of `G` (`lam`).
* `IsThetaCover`: a covering of `Theta` with the group `Cgrp` that is simply connected and has no
  homology in positive degrees.  In it one turn of the circle of `y` lifts to a conjugate of `t y`,
  and it contains the covering complex of `G`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory Topology
open AsphericalHopfQuestion.Construction (Homology)

noncomputable section

/-- Simply connected, and no homology in positive degree.  By the theorem of Hurewicz all homotopy
groups of such a space vanish.  Contractible spaces are of this kind. -/
structure IsWeakPoint (X : Type) [TopologicalSpace X] : Prop where
  simplyConnected : SimplyConnectedSpace X
  acyclic : ∀ i : ℕ, 0 < i → Limits.IsZero (Homology i X)

/-! ## The covering complex -/

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- The covering graph, with the vertices over `V₁` and the sheets in the subgroup `P`. -/
def cover (P : Subgroup Γ) (V₁ : Set V) : SimpleGraph (P × V₁) :=
  SimpleGraph.fromRel fun a b ↦
    G.Adj a.2 b.2 ∧ (b.1 : Γ) = (a.1 : Γ) * γ.g a.2 b.2

/-- The point of the complex of `G` below a point of the covering. -/
def push {P : Subgroup Γ} {V₁ : Set V} (x : P × V₁ → ℝ) (y : V) : ℝ :=
  ∑ᶠ a : {a : P × V₁ // (a.2 : V) = y}, x a.1

end Voltage

/-! ## The sphere -/

/-- The vectors `w v` span a complete simplicial fan with the complex of cliques of `H`. -/
def IsCompleteFan {U I : Type} [Fintype U] (H : SimpleGraph U) (w : U → I → ℝ) : Prop :=
  IsHomeomorph fun x : CliqueCone H ↦ ∑ v, x.1 v • w v

/-- A sphere, given by a complete fan in `ℝ^I`, whose complex is flag and contains the doubled complex
of `G` as a full subcomplex. -/
structure Sphere {V : Type} (G : SimpleGraph V) (I : Type) where
  U : Type
  [fin : Fintype U]
  [dec : DecidableEq U]
  H : SimpleGraph U
  ι : V × Bool ↪ U
  full : ∀ a b, H.Adj (ι a) (ι b) ↔ a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1)
  w : U → I → ℝ
  fan : IsCompleteFan H w

attribute [instance] Sphere.fin Sphere.dec

/-- The coordinates of a pair from its complex number. -/
def coord (z : ℂ) (b : Bool) : ℝ := if b then (1 - z.re + z.im) / 2 else (1 - z.re - z.im) / 2

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- The ball. -/
def Ball : Set (S.U → ℝ) := {x | x ∈ CliqueCone S.H ∧ ∀ v, x v ≤ 1}

/-- The complex number of the pair of `y`.  It is `1` if both coordinates are `0`. -/
def om (y : V) (x : S.U → ℝ) : ℂ :=
  ⟨1 - x (S.ι (y, true)) - x (S.ι (y, false)), x (S.ι (y, true)) - x (S.ι (y, false))⟩

/-- The space made of tori. -/
def Theta : Set (S.U → ℝ) :=
  {x | x ∈ S.Ball ∧ (∀ y, 1 / 4 ≤ ‖S.om y x‖) ∧ ∃ y, ‖S.om y x‖ = 1 / 4}

/-- Turn the pair of `y` by the angle `2 π a y`, for all `y`; leave the other coordinates. -/
def rot (a : V → ℝ) (x : S.U → ℝ) : S.U → ℝ :=
  Function.extend S.ι
    (fun e ↦ coord (Complex.exp (2 * Real.pi * a e.1 * Complex.I) * S.om e.1 x) e.2) x

/-- The copy of the complex of `G` in `Theta`: here all `om y` are real, and at least `1/4`. -/
def lam [Fintype V] (ξ : V → ℝ) : S.U → ℝ :=
  Function.extend S.ι (fun e ↦ 3 / 8 * (ξ e.1 / ‖ξ‖)) 0

end Sphere

/-! ## The covering of `Theta` -/

/-- A covering `p : E → Theta` with the group `Cgrp`, simply connected and without homology in
positive degrees. -/
structure IsThetaCover {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : Type}
    [Group Γ] (S : Sphere G I) (γ : Voltage G Γ) {E : Type} [TopologicalSpace E]
    [MulAction γ.Cgrp E] (p : E → S.Theta) : Prop where
  covering : IsQuotientCoveringMap p γ.Cgrp
  point : IsWeakPoint E
  /-- One turn of the circle of `y` lifts to a conjugate of `t y`. -/
  turn : ∀ (x : E) (y : V), ‖S.om y (p x)‖ ≤ 1 / 2 → ∃ (c : γ.Cgrp) (q : C(ℝ, E)),
    q 0 = x ∧ (∀ s, (p (q s) : S.U → ℝ) = S.rot (Pi.single y s) (p x)) ∧
      q 1 = (c * γ.t y * c⁻¹) • x
  /-- The covering complex of `G` lies in `E`, over `lam`, compatible with the action of `Γ`. -/
  base : ∃ q : C(Realization (γ.cover ⊤ Set.univ), E),
    (∀ ξ, (p (q ξ) : S.U → ℝ) = S.lam (Voltage.push ξ.1)) ∧
      ∀ (a : Γ) (ξ ξ' : Realization (γ.cover ⊤ Set.univ)),
        (∀ b : (⊤ : Subgroup Γ) × (Set.univ : Set V),
          ξ'.1 (⟨a * b.1, Subgroup.mem_top _⟩, b.2) = ξ.1 b) → q ξ' = γ.ofG a • q ξ

end

end AsphericalHopfQuestion.Aspherical
