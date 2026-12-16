/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Data.Set.Card

/-!
# Belegradek's Question 8.2: groups with bounded cohomology in the regular representation

I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256v3, section
"Monod-Shalom's class and rank one elements", Question 8.2, page 16, verbatim:

> Is every group in `C_reg` acylindrically hyperbolic?

The class is defined in the same section, verbatim: "Let `C_reg` be the class of countable groups `G`
such that `H^2_b(G; ℓ^2(G)) ≠ 0`, which refers to the bounded cohomology of `G` with coefficients in
the regular representation."

Acylindrical hyperbolicity is defined in the section "Acylindrically hyperbolic groups and rank one
elements" of the same paper, verbatim with one misprint corrected: "An isometric action of a group
`G` on a Gromov hyperbolic space `(X, d)` is called *non-elementary* if its limit set consists of
`> 2` points, *acylindrical* if for each `ε > 0` there are `R`, `N` such that if `d(x, y) ≥ R`, then at
most `N` elements `g ∈ G` satisfy `d(x, gx) ≤ ε` and `d(y, gy) ≤ ε`. A group `G` is acylindrically
hyperbolic if it admits a non-elementary acylindrical isometric action on a Gromov hyperbolic
space."

The theorem below answers the question: no.

## Vocabulary

Groups, actions, metric spaces, `ℓ²(G)` (as `lp (fun _ : G => 𝕜) 2`) and the cardinality `Set.encard`
are Mathlib's. The following is defined here.

* `IsBoundedCochain`, `coboundary`: the homogeneous bar complex of bounded cochains, as in N. Monod,
  *Continuous bounded cohomology of locally compact groups*, Lecture Notes in Mathematics 1758. The left
  regular representation is `(k • v)(y) = v (k⁻¹ y)`.
* `InCreg`: the class `C_reg`.
* `gromovProduct`, `IsGromovHyperbolic`: a *geodesic* metric space with Gromov's inequality for
  products. D. Osin, *Acylindrically hyperbolic groups*, arXiv:1304.1246v4, Section 2.2, also takes
  hyperbolic spaces to be geodesic, and writes hyperbolicity with thin triangles; for geodesic spaces
  the two are equivalent (Bridson and Haefliger, *Metric spaces of non-positive curvature*, Proposition
  III.H.1.22).
* `ConvergesToInfinity`, `GromovBoundary`, `limitSet`: the boundary by sequences, and the limit points
  of orbits.
* `IsNonElementary`, `IsAcylindrical`, `IsAcylindricallyHyperbolic`: as in the quotation above.

## Scope, mismatches and limitations

* The group that is constructed is countable but not finitely generated. The question is printed for
  countable groups, and this answers it. The theorem itself does not say that the group is not finitely
  generated, and for finitely generated groups nothing is claimed.
* "Gromov hyperbolic space" means a geodesic space here. The paper does not say so; it takes the notion
  of an acylindrically hyperbolic group from Osin, who asks for geodesic spaces.
* The question does not say whether `ℓ²(G)` is real or complex. The theorem gives one group for both.
* `H²_b ≠ 0` is written out: some bounded 2-cocycle is not the coboundary of a bounded 1-cochain.
* The spaces in `IsAcylindricallyHyperbolic` live in the universe of the group. By Osin's Theorem 1.2 a
  Cayley graph of the group can be taken, so nothing is lost.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was made.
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

/-- **The answer to Belegradek's Question 8.2 is no.** There is a group in the class `C_reg` of Monod
and Shalom, that is, a countable group `G` with `H²_b(G; ℓ²(G)) ≠ 0`, that is not acylindrically
hyperbolic. One and the same group works for real and for complex coefficients. -/
theorem main_result : ∃ (G : Type) (_ : Group G),
    InCreg ℝ G ∧ InCreg ℂ G ∧ ¬ IsAcylindricallyHyperbolic G := by
  sorry

end BelegradekQuestion82
