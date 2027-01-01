/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Natural
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Families of maps that depend measurably on a parameter

The derivatives of a measurable family of differentiable maps are measurable in both variables, and
the barycentres of the mixed measures of a measurable family of boundary maps are measurable in all
variables.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Deform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A family of linear maps is measurable if its values at each vector are. -/
theorem measurable_lin_of_apply {X : Type*} [MeasurableSpace X] {A : X → Lin E}
    (h : ∀ v, Measurable fun x => A x v) : Measurable A := by
  let e := stdOrthonormalBasis ℝ E
  have h1 : A = fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (e i)) (A x (e i)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : (∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (e i)) (A x (e i))) v =
        ∑ i, ⟪e i, v⟫ • A x (e i) :=
      map_sum (ContinuousLinearMap.apply ℝ E v)
        (fun i => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (e i)) (A x (e i))) Finset.univ
    rw [h2]
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, e.repr_apply_apply]
  rw [h1]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ (e i))).continuous.measurable.comp (h (e i))

section Deriv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The derivative of a measurable family of differentiable maps is measurable. -/
theorem measurable_fderiv_param {Q : Ω → E → E} (hQm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hQ : ∀ ω, Differentiable ℝ (Q ω)) : Measurable fun p : Ω × E => fderiv ℝ (Q p.1) p.2 := by
  refine measurable_lin_of_apply fun v => ?_
  have h1 : ∀ n : ℕ, Measurable fun p : Ω × E =>
      (n : ℝ) • (Q p.1 (p.2 + (n : ℝ)⁻¹ • v) - Q p.1 p.2) := fun n => by
    have h2 : Measurable fun p : Ω × E => (p.1, p.2 + (n : ℝ)⁻¹ • v) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    exact ((hQm.comp h2).sub hQm).const_smul (n : ℝ)
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p => ?_)
  refine ((hQ p.1) p.2).hasFDerivAt.lim v ?_
  exact tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_symm {L : E → E ≃L[ℝ] E} (hL : Continuous fun y => (L y : Lin E)) :
    Continuous fun y => ((L y).symm : Lin E) := by
  have h1 : (fun y => ((L y).symm : Lin E)) =
      fun y => ContinuousLinearMap.inverse (L y : Lin E) := by
    funext y
    rw [ContinuousLinearMap.inverse_equiv]
  rw [h1]
  exact continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (f := fun y => (L y : Lin E))
      (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (L y)).continuousAt hL.continuousAt

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_comp_lin {X : Type*} [MeasurableSpace X] {A A' : X → Lin E}
    (h : Measurable A) (h' : Measurable A') : Measurable fun x => (A x).comp (A' x) :=
  (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := E)).continuous.measurable.comp
    (h.prodMk h')

/-- The derivative in the frames is measurable. -/
theorem measurable_frameDeriv {L : E → E ≃L[ℝ] E} (hL : Continuous fun y => (L y : Lin E))
    {Q : Ω → E → E} (hQm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hQ : ∀ ω, Differentiable ℝ (Q ω)) :
    Measurable fun p : Ω × E => frameDeriv L (Q p.1) p.2 :=
  measurable_comp_lin (measurable_comp_lin (hL.measurable.comp hQm) (measurable_fderiv_param hQm hQ))
    ((continuous_symm hL).measurable.comp measurable_snd)

end Deriv

section Bar

variable {B : Type*} [MeasurableSpace B] {𝓗 : Space E B} {Ω : Type*} [MeasurableSpace Ω]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The mixed measures of a measurable family of boundary maps are a measurable family. -/
theorem measurable_mix {Φ : Ω × B → B} (hΦ : Measurable Φ) (p : ℝ × E × E) :
    Measurable fun ω => mix 𝓗 (fun b => Φ (ω, b)) p := by
  haveI := 𝓗.prob p.2.2
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : (fun ω => mix 𝓗 (fun b => Φ (ω, b)) p A) = fun ω =>
      ENNReal.ofReal (Real.cos p.1 ^ 2) * 𝓗.ν p.2.1 A +
        ENNReal.ofReal (Real.sin p.1 ^ 2) * 𝓗.ν p.2.2 (Prod.mk ω ⁻¹' (Φ ⁻¹' A)) := by
    funext ω
    have h2 : Measurable fun b => Φ (ω, b) := hΦ.comp measurable_prodMk_left
    rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact congrArg (fun r => ENNReal.ofReal (Real.cos p.1 ^ 2) * 𝓗.ν p.2.1 A +
      ENNReal.ofReal (Real.sin p.1 ^ 2) * r) (Measure.map_apply h2 hA)
  change Measurable fun ω => mix 𝓗 (fun b => Φ (ω, b)) p A
  rw [h1]
  exact measurable_const.add ((measurable_measure_prodMk_left (hΦ hA)).const_mul _)

/-- The barycentres of the mixed measures are measurable in all variables. -/
theorem measurable_bar_mix (𝓑 : Barycentre 𝓗) {Φ : Ω × B → B} (hΦ : Measurable Φ)
    (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b)) :
    Measurable fun x : (ℝ × E × E) × Ω => 𝓑.bar (mix 𝓗 (fun b => Φ (x.2, b)) x.1) := by
  have h1 : ∀ p : ℝ × E × E, Measurable fun ω => 𝓑.bar (mix 𝓗 (fun b => Φ (ω, b)) p) := fun p =>
    𝓑.measurable_bar.comp ((measurable_mix hΦ p).subtype_mk
      (h := fun ω => mix_prob 𝓗 (ha ω).measurable p))
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (p : ℝ × E × E) ω => 𝓑.bar (mix 𝓗 (fun b => Φ (ω, b)) p))
    (fun ω => (𝓑.smooth _ (ha ω).measurable (ha ω).noAtoms).continuous) h1

/-- The natural maps of a measurable family of boundary maps are measurable in both variables. -/
theorem measurable_natural (𝓑 : Barycentre 𝓗) {Φ : Ω × B → B} (hΦ : Measurable Φ)
    (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b)) :
    Measurable fun p : Ω × E => natural 𝓑 (fun b => Φ (p.1, b)) p.2 := by
  have h1 : (fun p : Ω × E => natural 𝓑 (fun b => Φ (p.1, b)) p.2) =
      (fun x : (ℝ × E × E) × Ω => 𝓑.bar (mix 𝓗 (fun b => Φ (x.2, b)) x.1)) ∘
        fun p : Ω × E => ((Real.pi / 2, (0 : E), p.2), p.1) :=
    funext fun p => natural_eq 𝓑 _ p.2 0
  rw [h1]
  exact (measurable_bar_mix 𝓑 hΦ ha).comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)

end Bar

end QuaternionicCayleyMERigidity.Lib.Taut.Deform
