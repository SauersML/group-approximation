/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Theta
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The cochain map of a measurable family of smooth maps is measurable
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Finset MeasureTheory Filter
open scoped ContDiff Topology

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]

theorem continuous_formComp (n : ℕ) :
    Continuous fun p : (E [⋀^Fin n]→L[ℝ] ℂ) × (E →L[ℝ] E) => p.1.compContinuousLinearMap p.2 := by
  rw [(ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap).continuous_iff]
  have h1 : Continuous fun p : (E [⋀^Fin n]→L[ℝ] ℂ) × (E →L[ℝ] E) =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => E) (fun _ : Fin n => E) ℂ (fun _ => p.2) :=
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin n => E) (fun _ : Fin n => E) ℂ).cont.comp
      (continuous_pi fun _ => continuous_snd)
  exact h1.clm_apply
    ((ContinuousAlternatingMap.isEmbedding_toContinuousMultilinearMap).continuous.comp
      continuous_fst)

theorem continuous_formCurry (q : ℕ) :
    Continuous fun p : (E [⋀^Fin (q + 1)]→L[ℝ] ℂ) × E => p.1.curryLeft p.2 := by
  have hB : IsBoundedBilinearMap ℝ fun p : (E [⋀^Fin (q + 1)]→L[ℝ] ℂ) × E => p.1.curryLeft p.2 :=
    { add_left := fun x y z => by rw [curryLeft_add]; rfl
      smul_left := fun r x y => by rw [curryLeft_smul]; rfl
      add_right := fun x y z => map_add _ _ _
      smul_right := fun r x y => map_smul _ _ _
      bound := ⟨1, one_pos, fun x y => by
        rw [one_mul]
        refine (x.curryLeft.le_opNorm y).trans ?_
        rw [norm_curryLeft]⟩ }
  exact hB.continuous

/-- A family of forms is jointly measurable. -/
def JMeas (b : Ω → Graded E) : Prop :=
  ∀ n, StronglyMeasurable fun p : Ω × E => b p.1 n p.2

theorem jMeas_pull {b : Ω → Graded E} (hb : JMeas b) {g : E → E} (hg : ContDiff ℝ ∞ g) :
    JMeas fun om => pullG g (b om) := by
  intro n
  have h1 : StronglyMeasurable fun p : Ω × E => b p.1 n (g p.2) :=
    (hb n).comp_measurable
      (measurable_fst.prodMk (hg.continuous.measurable.comp measurable_snd))
  have h2 : StronglyMeasurable fun p : Ω × E => fderiv ℝ g p.2 :=
    (hg.continuous_fderiv (by simp)).comp_stronglyMeasurable measurable_snd.stronglyMeasurable
  exact (continuous_formComp n).comp_stronglyMeasurable (h1.prodMk h2)

theorem jMeas_cone0 {b : Ω → Graded E} (hb : JMeas b) (q : ℕ) :
    StronglyMeasurable fun p : Ω × E => cone0 (b p.1 (q + 1)) p.2 := by
  have h : StronglyMeasurable fun r : (Ω × E) × ℝ =>
      r.2 ^ q • (b r.1.1 (q + 1) (r.2 • r.1.2)).curryLeft r.1.2 := by
    have h1 : StronglyMeasurable fun r : (Ω × E) × ℝ => b r.1.1 (q + 1) (r.2 • r.1.2) :=
      (hb (q + 1)).comp_measurable ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.smul (measurable_snd.comp measurable_fst)))
    have h2 : StronglyMeasurable fun r : (Ω × E) × ℝ => r.1.2 :=
      (measurable_snd.comp measurable_fst).stronglyMeasurable
    exact (measurable_snd.pow_const q).stronglyMeasurable.smul
      ((continuous_formCurry q).comp_stronglyMeasurable (h1.prodMk h2))
  have h3 := h.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
  have e : (fun p : Ω × E => cone0 (b p.1 (q + 1)) p.2) = fun p =>
      ∫ t, t ^ q • (b p.1 (q + 1) (t • p.2)).curryLeft p.2
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    funext p
    unfold cone0
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  exact h3

theorem jMeas_K {b : Ω → Graded E} (hb : JMeas b) (g : Diffeo E) :
    JMeas fun om => K g (b om) := by
  intro n
  have h1 : JMeas fun om => pullG g.toFun (b om) := jMeas_pull hb g.smooth
  have h2 : JMeas fun om (m : ℕ) => cone0 (pullF g.toFun (b om (m + 1))) :=
    fun m => jMeas_cone0 h1 m
  exact jMeas_pull h2 g.smooth_inv n

theorem jMeas_P {ι : Type*} (g : ι → Diffeo E) (l : List ι) {b : Ω → Graded E} (hb : JMeas b) :
    JMeas fun om => P g l (b om) := by
  induction l with
  | nil => exact hb
  | cons i l ih => exact jMeas_K ih (g i)

/-- Pullback of a fixed smooth form by a measurable family of smooth maps. -/
theorem jMeas_family {f : Ω → E → E} (hf : ∀ om, ContDiff ℝ ∞ (f om))
    (hfm : ∀ z, Measurable fun om => f om z) {a : Graded E} (ha : Smooth a) :
    JMeas fun om => pullG (f om) a := by
  have hj : StronglyMeasurable fun p : Ω × E => f p.1 p.2 := by
    have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (z : E) (om : Ω) => f om z) (fun om => (hf om).continuous)
      fun z => (hfm z).stronglyMeasurable
    exact h.comp_measurable (measurable_snd.prodMk measurable_fst)
  have hd : ∀ v : E, StronglyMeasurable fun p : Ω × E => fderiv ℝ (f p.1) p.2 v := by
    intro v
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (f := fun (N : ℕ) (p : Ω × E) =>
        ((N : ℝ) + 1) • (f p.1 (p.2 + ((N : ℝ) + 1)⁻¹ • v) - f p.1 p.2)) (fun N => ?_) ?_
    · have h1 : StronglyMeasurable fun p : Ω × E => f p.1 (p.2 + ((N : ℝ) + 1)⁻¹ • v) :=
        hj.comp_measurable (measurable_fst.prodMk
          (measurable_snd.add (measurable_const (a := ((N : ℝ) + 1)⁻¹ • v))))
      exact (h1.sub hj).const_smul _
    · rw [tendsto_pi_nhds]
      intro p
      have h1 : HasFDerivAt (f p.1) (fderiv ℝ (f p.1) p.2) p.2 :=
        ((hf p.1).differentiable (by simp) p.2).hasFDerivAt
      have h2 := h1.lim v (c := fun N : ℕ => (N : ℝ) + 1) (l := atTop) (by
        have h : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact tendsto_norm_atTop_atTop.comp h)
      exact h2
  have hD : StronglyMeasurable fun p : Ω × E => fderiv ℝ (f p.1) p.2 := by
    set β := Module.finBasis ℝ E with hβ
    have e : (fun p : Ω × E => fderiv ℝ (f p.1) p.2) = fun p =>
        ∑ i, (β.coord i).toContinuousLinearMap.smulRight (fderiv ℝ (f p.1) p.2 (β i)) := by
      funext p
      ext v
      conv_lhs => rw [← β.sum_repr v]
      rw [_root_.map_sum, sum_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    rw [e]
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
    have hc : Continuous fun y : E => (β.coord i).toContinuousLinearMap.smulRight y :=
      isBoundedBilinearMap_smulRight.continuous.comp
        (continuous_const.prodMk continuous_id :
          Continuous fun y : E => ((β.coord i).toContinuousLinearMap, y))
    exact hc.comp_stronglyMeasurable (hd (β i))
  intro n
  have h1 : StronglyMeasurable fun p : Ω × E => a n (f p.1 p.2) :=
    (ha n).continuous.comp_stronglyMeasurable hj
  exact (continuous_formComp n).comp_stronglyMeasurable (h1.prodMk hD)

variable {G H : Type*} [Group G] [Group H] [MulAction G E] [MulAction H E]
  (c : Cover G E) (c' : Cover H E)

theorem JMeas.at_point {b : Ω → Graded E} (hb : JMeas b) (m : ℕ) (w : E) :
    StronglyMeasurable fun om => b om m w :=
  (hb m).comp_measurable (measurable_id.prodMk measurable_const)

theorem JMeas.eval0 {b : Ω → Graded E} (hb : JMeas b) (z : E) :
    Measurable fun om => b om 0 z 0 := by
  have h : StronglyMeasurable fun om => b om 0 z :=
    (hb 0).comp_measurable (measurable_id.prodMk measurable_const)
  exact ((ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).continuous.comp_stronglyMeasurable
    h).measurable

theorem measurable_tmap {f : Ω → E → E} (hf : ∀ om, ContDiff ℝ ∞ (f om))
    (hfm : ∀ z, Measurable fun om => f om z) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ)
    (x : Fin (m + 1) → G) : Measurable fun om => tmap c c' (f om) m a x := by
  have h1 : JMeas fun om => pullG (f om) (c'.whit m a) :=
    jMeas_family hf hfm (c'.smooth_whit m a)
  have h2 := (jMeas_P c.diffeo (List.ofFn (Fin.tail x)) h1).eval0 (x 0 • (0 : E))
  simp only [tmap, Cover.J, Cover.integrals, Cover.cones]
  exact h2.const_mul _

end RankOneMERigidity.Lib.Whitney
