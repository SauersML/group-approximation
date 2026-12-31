/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Data.Set.Card

/-!
# Is every group in the class of Monod and Shalom acylindrically hyperbolic?

I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256v3, Section
"Monod-Shalom's class and rank one elements", Question 8.2, verbatim:

> Is every group in `C_reg` acylindrically hyperbolic?

The class is defined there as follows: "Let `C_reg` be the class of countable groups `G` such that
`H^2_b(G; ℓ^2(G)) ≠ 0`, which refers to the bounded cohomology of `G` with coefficients in the
regular representation."

Acylindrical hyperbolicity is defined in the section "Acylindrically hyperbolic groups and rank one
elements" (one misprint is corrected here): "An isometric action of a group `G` on a Gromov hyperbolic space `(X, d)` is called
*non-elementary* if its limit set consists of `> 2` points, *acylindrical* if for each `ε > 0` there
are `R`, `N` such that if `d(x, y) ≥ R`, then at most `N` elements `g ∈ G` satisfy `d(x, gx) ≤ ε`
and `d(y, gy) ≤ ε`. A group `G` is acylindrically hyperbolic if it admits a non-elementary
acylindrical isometric action on a Gromov hyperbolic space."

The first theorem below says no. The second is the criterion that shows that the group is not
acylindrically hyperbolic.

## Conventions

* Bounded cohomology is computed by the homogeneous bar complex: an `n`-cochain is a bounded
  function of `n + 1` elements of the group, equivariant for the diagonal left translations. The
  left regular representation is `(k • v)(y) = v (k⁻¹ y)`.
* The coefficients `ℓ^2(G)` may be real or complex; the first theorem gives one group for both.
* A Gromov hyperbolic space is a *geodesic* metric space, as in D. Osin, *Acylindrically hyperbolic
  groups*, arXiv:1304.1246v4, Section 2.2. Hyperbolicity is written with Gromov products. For a
  geodesic space this is equivalent to thin triangles (Bridson and Haefliger, Proposition
  III.H.1.22).
* The space of an acylindrically hyperbolic group lives in the universe of the group. By Osin's
  Theorem 1.2 one can always take a Cayley graph of the group, so nothing is lost.

## What is not stated

* The group is not claimed to be finitely generated, torsion-free or simple.
* Finitely presented groups are not treated.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `MonodShalomNotAcylindrical/Challenge.lean` and `MonodShalomNotAcylindrical/Defs.lean`)

namespace MonodShalomNotAcylindrical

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

end MonodShalomNotAcylindrical

-- END SHARED BLOCK

namespace MonodShalomNotAcylindrical

/-- **Belegradek's Question 8.2 has a negative answer.** There is a countable group `G` with
`H²_b(G; ℓ²(G)) ≠ 0`, for real and for complex coefficients (countability is part of `InCreg`),
in which every element has finite order or is conjugate to its square, and which is not
acylindrically hyperbolic. The group built here is not claimed to be finitely generated. -/
theorem exists_inCreg_not_acylindricallyHyperbolic :
    ∃ (G : Type) (_ : Group G), InCreg ℝ G ∧ InCreg ℂ G ∧
      (∀ g : G, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2) ∧
      ¬ IsAcylindricallyHyperbolic G := by
  sorry

/-- A group in which every element has finite order or is conjugate to its square is not
acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_of_finite_order_or_conj_sq
    {G : Type*} [Group G]
    (hG : ∀ g : G, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2) :
    ¬ IsAcylindricallyHyperbolic G := by
  sorry

end MonodShalomNotAcylindrical
