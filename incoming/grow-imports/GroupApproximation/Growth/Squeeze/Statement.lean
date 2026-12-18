import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The squeeze: statements

A growing height function has the generator `L + c S + k S'`.  Here `L` lifts minima at rate one,
`S` flips every extremum at rate one, and `S'` is a sum of reversible moves that keep order.  For
increasing `F`, `G` one looks at the number `J k c`, the integral over all starts of
`F (start) * G (height at time T) - 1 (start at least 0 at the origin)`.  It goes down in `k` and in
`c`, and a local comparison bounds the derivative in `k` from below by a multiple of the derivative
in `c`, up to an error with a small factor `η`.

This file says what follows from these two facts and from a third: for one choice of `F` and `G`
the number `J` measures the size of the fluctuations up to a constant (`Measures`).  `J` is an
abstract function of the two rates, `w k c` is meant to be the mean size of the fluctuation of the
height at the origin at time `T`.

* `SqueezeOnRing`: `J k₁ c` lies between two values with `k = 0`, that is, of two exclusion
  processes, with an explicit error.  Nothing from the literature is assumed.
* `SameLimit`: **relative to** the hypothesis `ExclusionLimit` on the exclusion processes, which
  is a theorem of the literature, `T ^ (-1/3) * J` has the same limit for all rates `k ≥ 0` and
  `c ≥ 0`.

They are proved in the other files of this folder.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace GroupApproximation.Growth.Squeeze

/-! ### The squeeze at a fixed time -/

/-- `J` goes down when one of the two rates goes up. -/
def Falls (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃k k' c c' : ℝ⦄, 0 ≤ k → k ≤ k' → 0 ≤ c → c ≤ c' → J k' c' ≤ J k c

/-- The local comparison in the strip `0 ≤ k ≤ k₁`, `c₀ ≤ c`: `J` is differentiable there with
partial derivatives `Jk`, `Jc`, and `Jk ≥ C * Jc - η * (κ + w) - e`. -/
def Compared (k₁ c₀ C η κ e : ℝ) (w J : ℝ → ℝ → ℝ) : Prop :=
  ∃ Jk Jc : ℝ → ℝ → ℝ, ∀ k ∈ Icc 0 k₁, ∀ c ∈ Ici c₀,
    HasFDerivWithinAt (fun p : ℝ × ℝ ↦ J p.1 p.2)
      (Jk k c • ContinuousLinearMap.fst ℝ ℝ ℝ + Jc k c • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 k₁ ×ˢ Ici c₀) (k, c) ∧
    C * Jc k c - η * (κ + w k c) - e ≤ Jk k c

/-- `w` is nonnegative, and `A` measures it up to a constant. This holds for the `J` that belongs
to the two indicators `1 (h 0 ≥ 0)` and `1 (h 0 ≥ v * T)`. -/
def Measures (k₁ c₀ : ℝ) (A w : ℝ → ℝ → ℝ) : Prop :=
  ∀ k ∈ Icc 0 k₁, ∀ c ∈ Ici c₀,
    0 ≤ w k c ∧ -(w k c / 4) - 1 ≤ A k c ∧ A k c ≤ -(w k c / 4)

/-- The bound for the size along the path, from the size `w₀` at its beginning. -/
noncomputable def sizeBound (k₁ η κ₀ e w₀ : ℝ) : ℝ :=
  (w₀ + 4 + 4 * k₁ * (η * κ₀ + e)) * Real.exp (4 * k₁ * η)

/-- **The squeeze at a fixed time.**  On the straight path from `(0, c + C * k₁)` to `(k₁, c)` the
size stays below `sizeBound`, and `J k₁ c` lies between `J 0 c` and `J 0 (c + C * k₁)` minus an
explicit error.  The upper bound has no error. -/
def SqueezeOnRing : Prop :=
  ∀ ⦃k₁ c₀ C η κ κ₀ e : ℝ⦄ ⦃w A J : ℝ → ℝ → ℝ⦄, 0 ≤ k₁ → 0 ≤ c₀ → 0 ≤ C → 0 ≤ η → 0 ≤ κ₀ → 0 ≤ e →
    Measures k₁ c₀ A w → Compared k₁ c₀ C η κ₀ e w A → Compared k₁ c₀ C η κ e w J → Falls J →
    ∀ c ∈ Ici c₀,
      (∀ k ∈ Icc 0 k₁,
        w k (c + C * (k₁ - k)) ≤ sizeBound k₁ η κ₀ e (w 0 (c + C * k₁))) ∧
      J k₁ c ≤ J 0 c ∧
      J 0 (c + C * k₁) - k₁ * (η * (κ + sizeBound k₁ η κ₀ e (w 0 (c + C * k₁))) + e) ≤ J k₁ c

/-! ### Functions of finitely many heights, and the two masses -/

/-- An increasing function of finitely many real numbers with values in `[0, 1]`, equal to `1` if
all of them are large and to `0` if all of them are very negative. It need not be continuous. The
product of two such functions of different heights is again one, so `F (start) * G (end)`, and the
same for several times, is a single `ψ`. -/
structure Profile {ι : Type} (ψ : (ι → ℝ) → ℝ) : Prop where
  mono : Monotone ψ
  measurable : Measurable ψ
  nonneg : ∀ z, 0 ≤ ψ z
  le_one : ∀ z, ψ z ≤ 1
  ends : ∃ K : ℝ, (∀ z, (∀ i, K ≤ z i) → ψ z = 1) ∧ ∀ z, (∀ i, z i ≤ -K) → ψ z = 0

/-- The sum over all even heights `2 * u` of the start, on the scale `ε`.  The numbers `x i` are the
rescaled heights for the start at height `0`. -/
noncomputable def latticeMass {ι : Type} (ψ : (ι → ℝ) → ℝ) (ε : ℝ) (x : ι → ℝ) : ℝ :=
  ∑' u : ℤ, (ψ (fun i ↦ ε * (2 * u) + x i) - if 0 ≤ u then 1 else 0)

/-- The same with an integral over the height of the start, in the limit `ε → 0`. -/
noncomputable def mass {ι : Type} (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∫ r : ℝ, (ψ (fun i ↦ r + x i) - (Ici (0 : ℝ)).indicator 1 r)

/-! ### The limit -/

/-- **Hypothesis on the exclusion processes, from the literature.**  In the statements below `law`
is any family of laws with these two properties.  `law c T` is meant to be the joint law of finitely
many heights at times proportional to `T`, centred, at sites on the scale `T ^ (2/3)` and divided by
`T ^ (1/3)`, for the exclusion process with rates `1 + c` and `c` that starts in equilibrium at
density `1/2` with height `0` at the origin.

* `same_limit`: the laws have a limit that does not depend on `c`.  Aggarwal, Corwin, Hegde,
  arXiv:2412.18117, Theorem 2.10, prove this for fixed starts that converge, at times `s > 0`.  For
  the start in equilibrium one more step is needed: the mean over the start, which converges to
  Brownian motion.
* `second_moment`: second moments stay bounded.  Balázs, Seppäläinen, Ann. of Math. 171 (2010),
  Corollary 2.3, for the height at the origin; the other heights differ from it by sums of
  independent signs. -/
structure ExclusionLimit {ι : Type} [Fintype ι] (law : ℝ → ℝ → ProbabilityMeasure (ι → ℝ))
    (ν : ProbabilityMeasure (ι → ℝ)) : Prop where
  same_limit : ∀ c, 0 ≤ c → Tendsto (law c) atTop (𝓝 ν)
  second_moment : ∀ c, 0 ≤ c → ∃ M : ℝ, ∀ᶠ T in atTop,
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(law c T : Measure (ι → ℝ)) ≤ ENNReal.ofReal M

/-- `J` goes down when one of the two rates goes up, up to an additive constant `b`. On the line
the constant leaves room for the passage from rings to the line; it disappears after dividing by
`T ^ (1/3)`. -/
def FallsUpTo (b : ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃k k' c c' : ℝ⦄, 0 ≤ k → k ≤ k' → 0 ≤ c → c ≤ c' → J k' c' ≤ J k c + b

/-- The lower half of the squeeze for large times: for `k₁ ≥ 0` and `c > 0` there are constants
`C n`, `d n` and factors `η n → 0`, all independent of the time `T`, with
`J T 0 (c + C n * k₁) - k₁ * η n * (κ T + exp (4 * k₁ * η n) * w T 0 (c + C n * k₁)) - d n`
below `J T k₁ c` for all large `T`. -/
def SqueezedBelow (κ : ℝ → ℝ) (w J : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k₁, 0 ≤ k₁ → ∀ c, 0 < c → ∃ C η d : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ (∀ n, 0 ≤ η n) ∧
    Tendsto η atTop (𝓝 0) ∧ ∀ n, ∀ᶠ T in atTop,
      J T 0 (c + C n * k₁) -
        k₁ * η n * (κ T + Real.exp (4 * k₁ * η n) * w T 0 (c + C n * k₁)) - d n ≤ J T k₁ c

/-- **The same limit for all rates**, relative to `ExclusionLimit`. Let `J T k c` belong to the
profile `ψ`, and let `w T k c` be the mean absolute value of the centred height number `i₀` at
time `T`. For `k = 0` both are computed from the laws of the exclusion process. If `J T` falls in
both rates up to a constant independent of `T`, and is squeezed from below with a `κ` for which
`T ^ (-1/3) * κ T` stays bounded, then `T ^ (-1/3) * J T k c` has the same limit for all `k ≥ 0`,
`c ≥ 0`, the mean of `mass ψ` under the limit law of the exclusion process. -/
def SameLimit : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃law : ℝ → ℝ → ProbabilityMeasure (ι → ℝ)⦄
    ⦃ν : ProbabilityMeasure (ι → ℝ)⦄ ⦃ψ : (ι → ℝ) → ℝ⦄ ⦃i₀ : ι⦄ ⦃κ : ℝ → ℝ⦄
    ⦃w J : ℝ → ℝ → ℝ → ℝ⦄, ExclusionLimit law ν → Profile ψ →
    (∀ T, 0 < T → ∀ c, 0 ≤ c → J T 0 c =
      ∫ x, latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x ∂(law c T : Measure (ι → ℝ))) →
    (∀ T, 0 < T → ∀ c, 0 ≤ c → T ^ (-(1 / 3) : ℝ) * w T 0 c =
      ∫ x, |x i₀| ∂(law c T : Measure (ι → ℝ))) →
    (∃ b : ℝ, ∀ T, 0 < T → FallsUpTo b (J T)) → SqueezedBelow κ w J →
    (∃ B : ℝ, ∀ᶠ T in atTop, T ^ (-(1 / 3) : ℝ) * κ T ≤ B) →
    ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T k c) atTop
      (𝓝 (∫ x, mass ψ x ∂(ν : Measure (ι → ℝ))))

/-- **The size of the fluctuations**, relative to the same hypothesis on the exclusion processes in
the form that `T ^ (-1/3) * w T 0 c` tends to a number `ω` independent of `c`: then
`T ^ (-1/3) * w T k c` tends to `ω` for all `k ≥ 0`, `c ≥ 0`. -/
def SameSize : Prop :=
  ∀ ⦃κ : ℝ → ℝ⦄ ⦃w A : ℝ → ℝ → ℝ → ℝ⦄ ⦃ω : ℝ⦄,
    (∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * w T 0 c) atTop (𝓝 ω)) →
    (∀ T, 0 < T → ∀ k₁, Measures k₁ 0 (A T) (w T)) →
    (∃ b : ℝ, ∀ T, 0 < T → FallsUpTo b (A T)) → SqueezedBelow κ w A →
    (∃ B : ℝ, ∀ᶠ T in atTop, T ^ (-(1 / 3) : ℝ) * κ T ≤ B) →
    ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * w T k c) atTop (𝓝 ω)

end GroupApproximation.Growth.Squeeze
