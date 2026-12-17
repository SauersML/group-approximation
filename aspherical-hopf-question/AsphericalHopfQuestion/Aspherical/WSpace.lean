/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.LocalChart
public import AsphericalHopfQuestion.Aspherical.Mirrors
public import AsphericalHopfQuestion.Aspherical.Theta

/-!
# The space `W` and its mirrors: definitions

`Theta` is defined in `Theta.lean`. A graph with integers on its edges gives a map from `Theta` to the circle, by a
formula. `W` is its fibre.

* `flow`: turn each pair with a speed that is positive only near the middle. The speeds have sum one, so the map to the
  circle turns with constant speed along the flow.
* `hAt y₀`: the map to the circle, written at a vertex `y₀` whose pair is near the middle.
* `W`: the fibre over `1`.
* `mir`: the mirror functions, those of `Mirrors.lean`. `Mirror`: the cells whose mirror meets `W`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-- The integer of an edge. -/
def Voltage.zeta {V Γ : Type} {G : SimpleGraph V} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)
    (y z : V) : ℤ := Multiplicative.toAdd (l (γ.g y z))

instance instNonemptySphere {V I : Type} {G : SimpleGraph V} [Nonempty V] (S : Sphere G I) : Nonempty S.U :=
  ⟨S.ι (Classical.arbitrary V, true)⟩

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- The weight of `y`. It is positive exactly if `‖om y‖ < 5/16`. -/
def wt (y : V) (x : S.U → ℝ) : ℝ := max 0 (5 / 16 - ‖S.om y x‖)

/-- The mirror function of a cell. -/
abbrev mir [Nonempty V] (r : HalfCube.Cell S.U) (x : S.U → ℝ) : ℝ := HalfCube.mir r x

/-- The dimension of `W`. -/
def dim [Fintype I] (_ : Sphere G I) : ℕ := Fintype.card I - 2

variable [Fintype V]

/-- The weights with sum one. On `Theta` the sum of the `wt` is at least `1/16`. -/
def nwt (y : V) (x : S.U → ℝ) : ℝ := S.wt y x / ∑ z, S.wt z x

/-- The flow. -/
def flow (s : ℝ) (x : S.U → ℝ) : S.U → ℝ := S.rot (fun y => s * S.nwt y x) x

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The map to the circle, written at a vertex `y₀` with `‖om y₀ x‖ < 5/16`. It does not depend on `y₀`, because `zeta` is
additive on triangles and has integer values. -/
def hAt (y₀ : V) (x : S.U → ℝ) : ℂ :=
  (∏ y, S.om y x / (‖S.om y x‖ : ℂ)) *
    Complex.exp (2 * Real.pi * (∑ y, S.nwt y x * γ.zeta l y₀ y : ℝ) * Complex.I)

/-- The fibre of the map to the circle. -/
def W : Set (S.U → ℝ) := {x | x ∈ S.Theta ∧ ∀ y₀, ‖S.om y₀ x‖ = 1 / 4 → S.hAt γ l y₀ x = 1}

/-- The cells whose mirror meets `W`. -/
def Mirror [Nonempty V] : Type := {r : HalfCube.Cell S.U // ∃ x ∈ S.W γ l, S.mir r x = 0}

end Sphere

end

end AsphericalHopfQuestion.Aspherical
