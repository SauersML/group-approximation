/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Data.Set.Card

/-!
# The definitions of `BelegradekQuestion82/Challenge.lean`

The registry compares the Challenge and the Solution constant by constant, and the Challenge may import
nothing but Mathlib. So its definitions are repeated here byte for byte. The files of the proof import
this file.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BelegradekQuestion82/Challenge.lean` and `BelegradekQuestion82/Defs.lean`)

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter

universe u

/-! ## Bounded cohomology with coefficients in the regular representation -/

section Cohomology

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G]

/-- A bounded homogeneous cochain with values in the left regular representation `ℓ^2(G)`: a
function `f` of `n` elements of `G` with `f (k g₁, …, k gₙ) = k • f (g₁, …, gₙ)`, where
`(k • v)(k y) = v y`, and with bounded norm. Its cohomological degree is `n - 1`. -/
structure IsBoundedCochain {n : ℕ} (f : (Fin n → G) → lp (fun _ : G => 𝕜) 2) : Prop where
  /-- Equivariance for the diagonal left translation and the left regular representation. -/
  equivariant : ∀ (k : G) (g : Fin n → G) (y : G), f (fun i => k * g i) (k * y) = f g y
  /-- Boundedness. -/
  bounded : ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C

/-- The homogeneous coboundary: the alternating sum over the omitted variables. -/
def coboundary {n : ℕ} {V : Type*} [AddCommGroup V] (f : (Fin n → G) → V) :
    (Fin (n + 1) → G) → V :=
  fun g => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f (fun j => g (i.succAbove j))

variable (G)

/-- The class `C_reg` of Monod and Shalom: `G` is countable and `H²_b(G; ℓ²(G)) ≠ 0`, that is, some
bounded 2-cocycle is not the coboundary of a bounded 1-cochain. -/
def InCreg : Prop :=
  Countable G ∧ ∃ f : (Fin 3 → G) → lp (fun _ : G => 𝕜) 2,
    IsBoundedCochain 𝕜 f ∧ coboundary f = 0 ∧
      ∀ b : (Fin 2 → G) → lp (fun _ : G => 𝕜) 2, IsBoundedCochain 𝕜 b → coboundary b ≠ f

end Cohomology

/-! ## Acylindrically hyperbolic groups -/

section Hyperbolic

/-- The Gromov product of `x` and `y`, seen from `w`. -/
noncomputable def gromovProduct {X : Type*} [MetricSpace X] (w x y : X) : ℝ :=
  (dist x w + dist y w - dist x y) / 2

/-- A Gromov hyperbolic space: a geodesic metric space whose Gromov products satisfy
`(x|z) ≥ min ((x|y), (y|z)) - δ` for some constant `δ`. -/
structure IsGromovHyperbolic (X : Type*) [MetricSpace X] : Prop where
  /-- Any two points are the end points of a geodesic segment. -/
  geodesic : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|
  /-- Gromov's inequality. -/
  hyperbolic : ∃ δ : ℝ, ∀ w x y z : X,
    min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z

/-- A sequence converges to infinity if the Gromov products of its members tend to infinity. -/
def ConvergesToInfinity {X : Type*} [MetricSpace X] (s : ℕ → X) : Prop :=
  ∀ w : X, Tendsto (fun p : ℕ × ℕ => gromovProduct w (s p.1) (s p.2)) atTop atTop

/-- The Gromov boundary: the sequences that converge to infinity, where two sequences are identified
if the Gromov products of their members tend to infinity. -/
def GromovBoundary (X : Type*) [MetricSpace X] : Type _ :=
  Quot fun s t : {s : ℕ → X // ConvergesToInfinity s} =>
    ∀ w : X, Tendsto (fun p : ℕ × ℕ => gromovProduct w (s.1 p.1) (t.1 p.2)) atTop atTop

variable (G : Type*) [Group G] (X : Type*) [MetricSpace X] [MulAction G X]

/-- The limit set: the points of the Gromov boundary that are limits of sequences in an orbit. -/
def limitSet : Set (GromovBoundary X) :=
  {ξ | ∃ (x : X) (g : ℕ → G) (h : ConvergesToInfinity fun n => g n • x),
    Quot.mk _ ⟨fun n => g n • x, h⟩ = ξ}

/-- An action is non-elementary if its limit set consists of more than two points. -/
def IsNonElementary : Prop :=
  2 < (limitSet G X).encard

/-- An action is acylindrical if for each `ε > 0` there are `R`, `N` such that for all points
`x`, `y` with `d(x, y) ≥ R` at most `N` elements `g` satisfy `d(x, gx) ≤ ε` and `d(y, gy) ≤ ε`. -/
def IsAcylindrical : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (N : ℕ), ∀ x y : X, R ≤ dist x y →
    {g : G | dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε}.encard ≤ N

end Hyperbolic

/-- A group is acylindrically hyperbolic if it admits a non-elementary acylindrical isometric action
on a Gromov hyperbolic space. -/
def IsAcylindricallyHyperbolic (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction G X), IsIsometricSMul G X ∧
    IsGromovHyperbolic X ∧ IsAcylindrical G X ∧ IsNonElementary G X

-- END SHARED BLOCK

end BelegradekQuestion82
