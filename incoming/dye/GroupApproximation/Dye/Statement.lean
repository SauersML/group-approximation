import Mathlib

/-!
# There is no quantitative Dye theorem: the statement

H. Dye (1959): any two ergodic measure-preserving transformations of standard probability spaces
without atoms are orbit equivalent.  T. Delabie, J. Koivisto, F. Le Maître and R. Tessera
(arXiv:2002.00719, Question 1.5, for the group `ℤ`) ask whether one unbounded increasing function
`φ` works for all pairs: can the orbit equivalence always be chosen with `φ`-integrable cocycles?
The answer is no, for every nondecreasing unbounded `φ` (`NoRateForDye`), and for every `φ` that
tends to infinity (`NoRateForOdometer`, `NoRateForExtensions`).  One of the two transformations can
always be the odometer of the `2`-adic integers, which is ergodic (`OdometerIsErgodic`).

This file contains the definitions and the statements only, everything from Mathlib.

* Both cocycles have to be integrable.  Nothing is said here about one of them alone.
* A constant `C` is allowed inside `φ`.  So the notion is weaker than the one without `C`, and the
  theorem is stronger.
* "Tends to infinity" cannot be replaced by "unbounded".  If `φ` vanishes outside the whole numbers
  and `C` is irrational, then every orbit equivalence has `φ`-integrable cocycles.
* "Without atoms" means that every point has measure zero, `NullSingletonClass` in Mathlib.
* The transformation `T` in the proof has entropy zero.  This is not stated, since Mathlib has no
  entropy of measure-preserving maps.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

/-- `S` on `(X, μ)` and `T` on `(Y, ν)` are *`φ`-integrably orbit equivalent*.

There is an isomorphism of measure spaces up to null sets, `F : X → Y` with inverse `G`, that maps
the orbits of `S` onto the orbits of `T`, again up to a null set.  This is expressed by the two
cocycles `α, β : X → ℤ`: for almost every `x`

* `T (F x) = F (S ^ α(x) x)`, so the orbit of `F x` lies in the image of the orbit of `x`,
* `F (S x) = T ^ β(x) (F x)`, so the image of the orbit of `x` lies in the orbit of `F x`.

For some constant `C > 0` both `φ(|α| / C)` and `φ(|β| / C)` have a finite integral.

The powers are those of the group of permutations, with exponents in `ℤ`.  If almost all orbits are
infinite, as they are for ergodic maps of standard probability spaces without atoms, then `S`, `T`
and `F` determine `α` and `β` almost everywhere, and `α` and `β` are measurable up to a null set.
So measurability is not asked for. -/
def IntegrablyOrbitEquivalent (φ : ℝ≥0 → ℝ≥0) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (S : X ≃ᵐ X) (ν : Measure Y) (T : Y ≃ᵐ Y) : Prop :=
  ∃ (F : X → Y) (G : Y → X) (α β : X → ℤ) (C : ℝ≥0),
    MeasurePreserving F μ ν ∧ MeasurePreserving G ν μ ∧
    (∀ᵐ x ∂μ, G (F x) = x) ∧ (∀ᵐ y ∂ν, F (G y) = y) ∧
    (∀ᵐ x ∂μ, T (F x) = F ((S.toEquiv ^ α x) x)) ∧
    (∀ᵐ x ∂μ, F (S x) = (T.toEquiv ^ β x) (F x)) ∧
    0 < C ∧
    ∫⁻ x, φ ((α x).natAbs / C) ∂μ < ∞ ∧
    ∫⁻ x, φ ((β x).natAbs / C) ∂μ < ∞

/-- What a quantitative Dye theorem with the rate `φ` would say: any two ergodic transformations of
standard probability spaces without atoms are `φ`-integrably orbit equivalent. -/
def QuantitativeDye (φ : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (S : X ≃ᵐ X) (T : Y ≃ᵐ Y),
    Ergodic S μ → Ergodic T ν → IntegrablyOrbitEquivalent φ μ S ν T

/-- **No quantitative Dye theorem.**  No nondecreasing unbounded `φ : [0, ∞) → [0, ∞)` works for
all pairs of ergodic transformations. -/
def NoRateForDye : Prop :=
  ∀ φ : ℝ≥0 → ℝ≥0, Monotone φ → ¬ BddAbove (Set.range φ) → ¬ QuantitativeDye φ

/-! ## The stronger form: one of the two is always the odometer `x ↦ x + 1` of the `2`-adic
integers, and `φ` tends to infinity, monotone or not -/

noncomputable instance : MeasurableSpace ℤ_[2] := borel ℤ_[2]

instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The Haar measure of the compact group of `2`-adic integers, with total mass `1`. -/
noncomputable def haar : Measure ℤ_[2] :=
  Measure.addHaarMeasure ⊤

/-- The odometer `x ↦ x + 1` of the `2`-adic integers. -/
noncomputable def odometer : ℤ_[2] ≃ᵐ ℤ_[2] :=
  MeasurableEquiv.addRight 1

/-- The odometer is an ergodic transformation of a probability space without atoms. -/
def OdometerIsErgodic : Prop :=
  IsProbabilityMeasure haar ∧ NullSingletonClass haar ∧ Ergodic odometer haar

/-- For every `φ` that tends to infinity there is an ergodic transformation `T` of a standard
probability space without atoms that is not `φ`-integrably orbit equivalent to the `2`-adic
odometer. -/
def NoRateForOdometer : Prop :=
  ∀ φ : ℝ≥0 → ℝ≥0, Tendsto φ atTop atTop →
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y)
      (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν) (T : Y ≃ᵐ Y),
      Ergodic T ν ∧ ¬ IntegrablyOrbitEquivalent φ haar odometer ν T

/-- The same, and `T` is an extension of the odometer: there is a measure-preserving map `π` to the
`2`-adic integers with `π (T y) = π y + 1`. -/
def NoRateForExtensions : Prop :=
  ∀ φ : ℝ≥0 → ℝ≥0, Tendsto φ atTop atTop →
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y)
      (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν) (T : Y ≃ᵐ Y) (π : Y → ℤ_[2]),
      Ergodic T ν ∧ MeasurePreserving π ν haar ∧ (∀ᵐ y ∂ν, π (T y) = odometer (π y)) ∧
      ¬ IntegrablyOrbitEquivalent φ haar odometer ν T

end NoQuantitativeDye
