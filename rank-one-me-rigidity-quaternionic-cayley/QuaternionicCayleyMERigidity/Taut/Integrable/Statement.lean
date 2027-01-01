/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Algebra.HyperbolicGroup
public import QuaternionicCayleyMERigidity.Kazhdan.Kazhdan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cocycles of groups with property (T) into hyperbolic groups: the statements

Let `G` have Kazhdan's property (T), and let `H` be a hyperbolic group. `IntegrabilityStatement`
says: every measurable cocycle `c : G × X → H` over an ergodic probability measure preserving action
of `G` on `X` can be written in other coordinates, `f (g x) * c (g, x) * (f x)⁻¹`, so that the word
length of its values is in `L ^ p`, with an exponent `p > 1` that depends on `G` only.

For a coupling of two groups a change of `f` is a change of the fundamental domain.

The other statements are steps of the proof.

* `FixedStatement`: a translation invariant seminorm on finitely supported functions on `G` that
  satisfies Clarkson's inequality with an exponent close to `2` has almost invariant convex
  combinations at bounded distance. It is a form of the theorem of D. Fisher and G. Margulis on
  fixed points in `L ^ r`, `r` slightly above `2`; see U. Bader, A. Furman, T. Gelander and N.
  Monod, *Property (T) and rigidity for actions on Banach spaces*, Acta Math. 198 (2007), Section 3.
* `NearlyFixedStatement`: a map `z : X → H` that is moved little, compared with a large number
  `lam`, outside of a small set, is close to a map that is moved much less.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

universe u v w

/-! ## The theorem -/

section Cocycle

variable {G X H : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [Group H]

/-- `c` is a measurable *cocycle* over the action of `G` on `(X, μ)`, with values in the countable
group `H`. The equation holds almost everywhere. -/
structure IsCocycle (μ : Measure X) (c : G → X → H) : Prop where
  measurableSet_eq : ∀ g h, MeasurableSet {x | c g x = h}
  map_mul : ∀ g k, ∀ᵐ x ∂μ, c (g * k) x = c g (k • x) * c k x

end Cocycle

/-- **Integrability.** `T` is a finite symmetric generating set of `H` whose word metric satisfies
Gromov's four-point condition. -/
def IntegrabilityStatement : Prop :=
  ∀ (G : Type u) [Group G], HasKazhdanPropertyT.{u, u} G → ∃ p : ℝ, 1 < p ∧
    ∀ (H : Type v) [Group H] (T : Finset H) (δ : ℕ), IsSymmetricGeneratingSet (T : Set H) →
      IsFourPointHyperbolic (T : Set H) δ →
    ∀ (X : Type w) [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X)
      [IsProbabilityMeasure μ] [ErgodicSMul G X μ] (c : G → X → H), IsCocycle μ c →
      ∃ f : X → H, (∀ h, MeasurableSet {x | f x = h}) ∧
        ∀ g, Integrable (fun x => (wordNorm (T : Set H) (f (g • x) * c g x * (f x)⁻¹) : ℝ) ^ p) μ

/-! ## Seminorms on finitely supported functions -/

section Seminorm

variable {G : Type*} [Group G]

/-- Left translation: `translate s` maps the point mass at `g` to the point mass at `s * g`. -/
noncomputable def translate (s : G) : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ fun g => s * g

/-- The sum of the values. -/
noncomputable def total : (G →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

/-- `c` is a probability measure with finite support. -/
structure IsConvexComb (c : G →₀ ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ c g
  total_eq : total c = 1

/-- `N` is a translation invariant seminorm on the functions with sum `0`, with Clarkson's
inequality for the exponent `r`. Nothing is said about other functions. -/
structure IsClarksonSeminorm (r : ℝ) (N : (G →₀ ℝ) → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ N a
  smul : ∀ (t : ℝ) (a), total a = 0 → N (t • a) = |t| * N a
  add_le : ∀ a b, total a = 0 → total b = 0 → N (a + b) ≤ N a + N b
  clarkson : ∀ a b, total a = 0 → total b = 0 →
    N (a + b) ^ r + N (a - b) ^ r ≤ 2 ^ (r - 1) * (N a ^ r + N b ^ r)
  translate : ∀ (s : G) (a), total a = 0 → N (translate s a) = N a

end Seminorm

/-- **Almost fixed convex combinations.** -/
def FixedStatement : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G), IsSymmetricGeneratingSet (S : Set G) →
    HasKazhdanPropertyT.{u, u} G →
    ∃ r₀ : ℝ, 2 < r₀ ∧ ∃ C : ℝ, ∀ r, 2 ≤ r → r ≤ r₀ → ∀ N : (G →₀ ℝ) → ℝ,
      IsClarksonSeminorm r N → ∀ η : ℝ, 0 < η →
        ∃ c, IsConvexComb c ∧ (∀ s ∈ S, N (translate s c - c) ≤ η) ∧
          N (c - Finsupp.single 1 1) ≤
            C * ∑ s ∈ S, N (Finsupp.single s 1 - Finsupp.single 1 1)

/-! ## Sections -/

section Sections

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The displacement of `z : X → H` at `x`: the largest distance from `z (s x)` to `c (s, x) * z x`,
for `s` in `S`, in the word metric of `T`. -/
noncomputable def disp (S : Finset G) (T : Set H) (c : G → X → H) (z : X → H) (x : X) : ℕ :=
  S.sup fun s => wordDist T (z (s • x)) (c s x * z x)

end Sections

/-- **Nearly fixed sections.** The equation of the cocycle holds everywhere here. The exponent `r`
depends on `G` and `S` only; the other constants may depend on the cocycle. -/
def NearlyFixedStatement : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G), IsSymmetricGeneratingSet (S : Set G) →
    HasKazhdanPropertyT.{u, u} G → ∃ r : ℝ, 1 < r ∧
    ∀ (H : Type v) [Group H] (T : Finset H) (δ : ℕ), IsSymmetricGeneratingSet (T : Set H) →
      IsFourPointHyperbolic (T : Set H) δ →
    ∀ (X : Type w) [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X)
      [IsProbabilityMeasure μ] [ErgodicSMul G X μ] (c : G → X → H),
      (∀ g h, MeasurableSet {x | c g x = h}) → (∀ g k x, c (g * k) x = c g (k • x) * c k x) →
    ∀ B : ℝ, ∃ C₀ : ℝ, ∀ τ : ℝ, 0 < τ → ∃ κ : ℝ, 0 < κ ∧
      ∀ (z : X → H) (lam ε : ℝ), (∀ h, MeasurableSet {x | z x = h}) → 0 < lam → 0 < ε → ε ≤ κ →
        lam⁻¹ ≤ κ → ∫ x, min (disp S (T : Set H) c z x / lam) 1 ^ r ∂μ ≤ B * ε →
        (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S (T : Set H) c z x} ≤ κ * ε →
        ∃ o : X → H, (∀ h, MeasurableSet {x | o x = h}) ∧
          μ.real {x | τ * lam < disp S (T : Set H) c o x} ≤ τ * ε ∧
          μ.real {x | lam / 16 < wordDist (T : Set H) (z x) (o x)} ≤ C₀ * ε

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
