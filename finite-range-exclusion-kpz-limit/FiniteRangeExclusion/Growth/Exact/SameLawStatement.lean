/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingBoxStatement

/-!
# One rescaled height has the same limit law for every asymmetry: statement

The exclusion process with the rates `1 + c` up and `c` down starts in equilibrium at slope `0`.
One looks at the height of the site `Z T` at the time `T` above the height of the site `X T` at the
start, on the scale `T ^ (1 / 3)` around the mean `T / 2`.

`SameOneHeight`: if this quantity has bounded second moments for `c = 0`, the totally asymmetric
process, then for every fixed `c`, and even for `c` that grows with `T` more slowly than
`T ^ (1 / 3)`, the second moments and the law are the same as for `c = 0`, up to an error that tends
to zero.  No exact formula for `c > 0` enters, and it is not assumed that the law converges.

For `c` of the order `T ^ (1 / 3)` one expects the KPZ equation, and other laws.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Growth.Exact

/-- The height difference `u`, rescaled. -/
noncomputable def scaled (T : ℝ) (u : ℤ) : ℝ :=
  T ^ (-(1 / 3) : ℝ) * ((u : ℝ) - T / 2)

/-- The mean of `φ` of the rescaled height difference `h_T(z) - h_0(x)`, on the line. -/
noncomputable def scaledMean (c T : ℝ) (x z : ℤ) (φ : ℝ → ℝ) : ℝ :=
  lineMean c T x z fun u ↦ φ (scaled T u)

/-- **The law of one height does not depend on the asymmetry**, as long as `c` is small against
`T ^ (1 / 3)`. -/
def SameOneHeight : Prop :=
  ∀ ⦃c : ℝ → ℝ⦄ ⦃X Z : ℝ → ℤ⦄ ⦃V : ℝ⦄, (∀ T, 0 ≤ c T) →
    Tendsto (fun T ↦ c T * T ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) →
    (∀ᶠ T in atTop, scaledMean 0 T (X T) (Z T) (fun y ↦ y ^ 2) ≤ V) →
      Tendsto (fun T ↦ scaledMean (c T) T (X T) (Z T) (fun y ↦ y ^ 2) -
        scaledMean 0 T (X T) (Z T) (fun y ↦ y ^ 2)) atTop (𝓝 0) ∧
      ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun T ↦ scaledMean (c T) T (X T) (Z T) φ -
        scaledMean 0 T (X T) (Z T) φ) atTop (𝓝 0)

end FiniteRangeExclusion.Growth.Exact
