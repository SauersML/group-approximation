/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Bary.Measurable
public import HyperbolicLatticeCouplings.Taut.Bary.Smooth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-!
# Natural maps

The natural map of a map `Φ` of the boundary sends `y` to the barycentre of the image under `Φ` of
the measure seen from `y`. It is continuously differentiable, equivariant and measurable in all
variables, and its derivative is given by a formula of G. Besson, G. Courtois and S. Gallot
(`naturalDerivative`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

namespace Lines

/-! ### The densities -/

section Density

variable {Z : Type*} [MeasurableSpace Z]

theorem smoothFamily_density (L : Lines V) (h : ℝ) (lam : Measure Z) {Ψ : Z → Boundary V}
    (hΨ : Measurable Ψ) :
    SmoothFamily lam (ball 0 1) (fun y z => Real.exp (-h * L.busemann (Ψ z) y))
      fun y z => Real.exp (-h * L.busemann (Ψ z) y) • (-h) • innerSL ℝ (L.grad (Ψ z) y) := by
  have h1 : ContinuousOn (fun p : Boundary V × V => Real.exp (-h * L.busemann p.1 p.2))
      (univ ×ˢ ball 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul L.continuousOn_busemann)
  have h2 : ContinuousOn (fun p : Boundary V × V => innerSL ℝ (L.grad p.1 p.2))
      (univ ×ˢ ball 0 1) := (innerSL ℝ).continuous.comp_continuousOn L.continuousOn_grad
  have h3 : ContinuousOn (fun p : Boundary V × V => (-h) • innerSL ℝ (L.grad p.1 p.2))
      (univ ×ˢ ball 0 1) := h2.const_smul (-h)
  exact smoothFamily_comp (F := fun p => Real.exp (-h * L.busemann p.1 p.2))
    (F' := fun p => Real.exp (-h * L.busemann p.1 p.2) • (-h) • innerSL ℝ (L.grad p.1 p.2))
    h1 (h1.smul h3) (fun ξ _ hy => ((L.hasFDerivAt_busemann ξ hy).const_mul (-h)).exp) lam hΨ

end Density

/-! ### The measures seen from the points -/

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem visual_zero (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) : L.visual ν h 0 = ν := by
  have h1 : (fun ξ => ENNReal.ofReal (Real.exp (-h * L.busemann ξ 0))) = 1 := by
    funext ξ
    rw [busemann_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
  rw [visual, h1, withDensity_one]

variable {L : Lines V} {ν : Measure (Boundary V)} {h : ℝ}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem IsVisual.exists_motion (hL : L.Homogeneous) (hν : L.IsVisual ν h) {y : V}
    (hy : y ∈ ball (0 : V) 1) : ∃ g : L.Motion, g.toFun 0 = y ∧ L.visual ν h y = ν.map g.bd := by
  obtain ⟨g, hg⟩ := hL y hy
  have h1 : g.symm.toFun 0 = y := by
    rw [← hg]
    exact g.left_inv hy
  exact ⟨g.symm, h1, by rw [hν.map_eq, h1]⟩

omit [FiniteDimensional ℝ V] in
theorem IsVisual.isProbabilityMeasure (hL : L.Homogeneous) (hν : L.IsVisual ν h) {y : V}
    (hy : y ∈ ball (0 : V) 1) : IsProbabilityMeasure (L.visual ν h y) := by
  obtain ⟨g, -, hg⟩ := hν.exists_motion hL hy
  haveI := hν.prob
  rw [hg]
  exact Measure.isProbabilityMeasure_map g.bd.measurable.aemeasurable

omit [FiniteDimensional ℝ V] in
theorem IsVisual.map_visual (hL : L.Homogeneous) (hν : L.IsVisual ν h) (g : L.Motion) {y : V}
    (hy : y ∈ ball (0 : V) 1) : (L.visual ν h y).map g.bd = L.visual ν h (g.toFun y) := by
  obtain ⟨m, hm, hm'⟩ := hν.exists_motion hL hy
  have h1 := hν.map_eq (g.comp m)
  have h2 : (g.comp m).toFun 0 = g.toFun y := congrArg g.toFun hm
  rw [hm', Measure.map_map g.bd.measurable m.bd.measurable, ← h2, ← h1]
  rfl

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Admissible.map_singleton {Φ : Boundary V → Boundary V} [BorelSpace V]
    (hΦ : Admissible ν Φ) {ν' : Measure (Boundary V)} (hac : ν' ≪ ν) (ξ : Boundary V) :
    ν'.map Φ {ξ} = 0 := by
  rw [Measure.map_apply hΦ.measurable (measurableSet_singleton _)]
  exact hac (hΦ.noAtoms ξ)

omit [FiniteDimensional ℝ V] in
theorem IsVisual.smallAtoms (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Φ : Boundary V → Boundary V} (hΦ : Admissible ν Φ) {y : V} (hy : y ∈ ball (0 : V) 1) :
    SmallAtoms ((L.visual ν h y).map Φ) := by
  haveI := hν.isProbabilityMeasure hL hy
  haveI := Measure.isProbabilityMeasure_map (μ := L.visual ν h y) hΦ.measurable.aemeasurable
  exact SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _)
    (hΦ.map_singleton (withDensity_absolutelyContinuous _ _))

omit [FiniteDimensional ℝ V] in
theorem IsVisual.isFiniteMeasure_map (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Φ : Boundary V → Boundary V} {y : V} (hy : y ∈ ball (0 : V) 1) :
    IsFiniteMeasure ((L.visual ν h y).map Φ) := by
  haveI := hν.isProbabilityMeasure hL hy
  infer_instance

/-! ### The barycentre of the measure seen from a point -/

theorem naturalId (hL : L.Homogeneous) : L.NaturalId := by
  intro ν h hν y hy
  haveI := hν.prob
  have hs : SmallAtoms ν := SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _) hν.noAtoms
  have h0 : L.meanGrad ν 0 = 0 := by
    have h1 := L.integral_inner_bd ν (L.meanGrad ν 0)
    rw [hν.mean, eq_comm, neg_eq_zero] at h1
    exact inner_self_eq_zero.1 h1
  have h1 : L.bar ν = 0 := bar_eq hL hs (L.isBar_zero hs h0)
  obtain ⟨g, hg, hg'⟩ := hν.exists_motion hL hy
  rw [hg', barEquivariant hL ν inferInstance hs g, h1, hg]

/-! ### Smoothness and equivariance -/

theorem naturalSmooth (hL : L.Homogeneous) : L.NaturalSmooth := by
  intro ν h Φ hν hΦ
  haveI := hν.prob
  constructor
  · intro y hy
    haveI := hν.isFiniteMeasure_map hL (Φ := Φ) hy
    exact L.bar_mem (hν.smallAtoms hL hΦ hy)
  · exact (barSmooth (E := V) (Z := Boundary V) hL ν Φ (ball 0 1) _ _ inferInstance hΦ.measurable
      (L.smoothFamily_density h ν measurable_id) (fun _ _ _ => (Real.exp_pos _).le)
      fun y hy => hν.smallAtoms hL hΦ hy).1

theorem naturalEquivariant (hL : L.Homogeneous) : L.NaturalEquivariant := by
  intro ν h Φ Φ' hν hΦ hΦ' g k hgk y hy
  haveI := hν.isFiniteMeasure_map hL (Φ := Φ) hy
  have hs := hν.smallAtoms hL hΦ hy
  have hae : (Φ' ∘ g.bd) =ᵐ[L.visual ν h y] (k.bd ∘ Φ) :=
    (withDensity_absolutelyContinuous ν _).ae_le hgk
  rw [natural, natural, ← hν.map_visual hL g hy, Measure.map_map hΦ' g.bd.measurable,
    Measure.map_congr hae, ← Measure.map_map k.bd.measurable hΦ.measurable]
  exact barEquivariant hL _ inferInstance hs k

/-! ### Measurability in all variables -/

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem continuous_visualDensity (L : Lines V) (h : ℝ) :
    Continuous fun q : Boundary V × ball (0 : V) 1 =>
      ENNReal.ofReal (Real.exp (-h * L.busemann q.1 (q.2 : V))) := by
  have h0 : Continuous fun q : Boundary V × ball (0 : V) 1 => (q.1, (q.2 : V)) := by fun_prop
  have h1 : Continuous fun q : Boundary V × ball (0 : V) 1 => L.busemann q.1 (q.2 : V) :=
    L.continuousOn_busemann.comp_continuous h0 fun q => ⟨mem_univ _, q.2.2⟩
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul h1))

theorem measurable_visualDensity (L : Lines V) (h : ℝ) {X : Type*} [MeasurableSpace X]
    {a : X → Boundary V} {b : X → ball (0 : V) 1} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => ENNReal.ofReal (Real.exp (-h * L.busemann (a x) (b x : V))) := by
  have h1 := (L.continuous_visualDensity h).measurable
  have h2 := h1.comp (ha.prodMk hb)
  exact h2

theorem naturalMeasurable (hL : L.Homogeneous) (Ω : Type*) [MeasurableSpace Ω] :
    L.NaturalMeasurable Ω := by
  intro ν h Φ hν hΦ
  haveI := hν.prob
  refine (barMeasurable hL).comp (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  have hb : Measurable fun q : (Ω × ball (0 : V) 1) × Boundary V =>
      ENNReal.ofReal (Real.exp (-h * L.busemann q.2 (q.1.2 : V))) :=
    L.measurable_visualDensity h measurable_snd (measurable_snd.comp measurable_fst)
  have hpair : Measurable fun q : (Ω × ball (0 : V) 1) × Boundary V => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hS : MeasurableSet {q : (Ω × ball (0 : V) 1) × Boundary V | Φ q.1.1 q.2 ∈ s} := by
    have h1 := hΦ.comp hpair
    exact h1 hs
  have hm := (hb.indicator hS).lintegral_prod_right' (ν := ν)
  have he : (fun p : Ω × ball (0 : V) 1 => ((L.visual ν h (p.2 : V)).map (Φ p.1)) s) =
      fun p => ∫⁻ ξ, {q : (Ω × ball (0 : V) 1) × Boundary V | Φ q.1.1 q.2 ∈ s}.indicator
        (fun q => ENNReal.ofReal (Real.exp (-h * L.busemann q.2 (q.1.2 : V)))) (p, ξ) ∂ν := by
    funext p
    have hΦp : Measurable (Φ p.1) := hΦ.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hΦp hs, visual, withDensity_apply _ (hΦp hs),
      ← lintegral_indicator (hΦp hs)]
    exact lintegral_congr fun ξ => rfl
  change Measurable fun p : Ω × ball (0 : V) 1 => ((L.visual ν h (p.2 : V)).map (Φ p.1)) s
  rw [he]
  exact hm

/-! ### The derivative -/

/-- The formula (2.1) when the point and its image are the centre. -/
theorem fderiv_natural_zero (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Ψ : Boundary V → Boundary V} (hΨ : Admissible ν Ψ) (h0 : L.natural ν h Ψ 0 = 0) (v u : V) :
    ⟪L.hess (ν.map Ψ) (fderiv ℝ (L.natural ν h Ψ) 0 v), u⟫ =
      h * ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ * ⟪(Ψ ξ : V), u⟫ ∂ν := by
  haveI := hν.prob
  have h1 := (barSmooth (E := V) (Z := Boundary V) hL ν Ψ (ball 0 1) _ _ inferInstance
    hΨ.measurable (L.smoothFamily_density h ν measurable_id) (fun _ _ _ => (Real.exp_pos _).le)
    fun y hy => hν.smallAtoms hL hΨ hy).2 0 zero_mem_ball (Motion.refl L) h0 v u
  have h2 : (weighted ν Ψ fun z => Real.exp (-h * L.busemann (id z) 0)).map (Motion.refl L).bd =
      ν.map Ψ := by
    have h3 : (weighted ν Ψ fun z => Real.exp (-h * L.busemann (id z) 0)) =
        (L.visual ν h 0).map Ψ := rfl
    have h4 : ((Motion.refl L).bd : Boundary V → Boundary V) = id := rfl
    rw [h3, h4, Measure.map_id, visual_zero]
  rw [h2] at h1
  refine Eq.trans h1 ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h5 : ((Motion.refl L).bd (Ψ ξ) : V) = Ψ ξ := rfl
  simp only [h5, id, busemann_zero, grad_zero, mul_zero, Real.exp_zero, one_smul,
    smul_apply, innerSL_apply_apply, inner_neg_left, smul_eq_mul]
  ring

/-- `Φ` seen after motions of the source and the target. -/
theorem Admissible.conj (hν : L.IsVisual ν h) {Φ : Boundary V → Boundary V}
    (hΦ : Admissible ν Φ) (g k : L.Motion) : Admissible ν (k.bd ∘ Φ ∘ g.bd.symm) where
  measurable := k.bd.measurable.comp (hΦ.measurable.comp g.bd.symm.measurable)
  noAtoms ξ := by
    have h1 : (k.bd ∘ Φ ∘ g.bd.symm) ⁻¹' {ξ} = g.symm.bd ⁻¹' (Φ ⁻¹' {k.bd.symm ξ}) := by
      ext η
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
      exact k.bd.toEquiv.apply_eq_iff_eq_symm_apply
    rw [h1, ← Measure.map_apply g.symm.bd.measurable
      (hΦ.measurable (measurableSet_singleton _)), hν.map_eq]
    exact withDensity_absolutelyContinuous _ _ (hΦ.noAtoms _)

theorem natural_conj (hL : L.Homogeneous) (hν : L.IsVisual ν h) {Φ : Boundary V → Boundary V}
    (hΦ : Admissible ν Φ) (g k : L.Motion) {x : V} (hx : x ∈ ball (0 : V) 1) :
    L.natural ν h (k.bd ∘ Φ ∘ g.bd.symm) x = k.toFun (L.natural ν h Φ (g.invFun x)) := by
  have h1 := naturalEquivariant hL ν h Φ (k.bd ∘ Φ ∘ g.bd.symm) hν hΦ (hΦ.conj hν g k).measurable
    g k (ae_of_all _ fun ξ => by simp only [Function.comp_apply, g.bd.symm_apply_apply])
    (g.invFun x) (g.mapsTo_inv hx)
  rwa [g.right_inv hx] at h1

theorem naturalDeriv_eq (hL : L.Homogeneous) (hν : L.IsVisual ν h) {Φ : Boundary V → Boundary V}
    (hΦ : Admissible ν Φ) (g k : L.Motion) :
    L.naturalDeriv ν h Φ g k = fderiv ℝ (L.natural ν h (k.bd ∘ Φ ∘ g.bd.symm)) 0 := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [ball_mem_nhds (0 : V) one_pos] with x hx
  exact (natural_conj hL hν hΦ g k hx).symm

theorem natural_conj_zero (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Φ : Boundary V → Boundary V} (hΦ : Admissible ν Φ) {g k : L.Motion} {y : V}
    (hy : y ∈ ball (0 : V) 1) (hg : g.toFun y = 0) (hk : k.toFun (L.natural ν h Φ y) = 0) :
    L.natural ν h (k.bd ∘ Φ ∘ g.bd.symm) 0 = 0 := by
  have h1 : g.invFun 0 = y := by
    rw [← hg]
    exact g.left_inv hy
  rw [natural_conj hL hν hΦ g k zero_mem_ball, h1, hk]

theorem naturalDerivative (hL : L.Homogeneous) : L.NaturalDerivative := by
  intro ν h Φ hν hΦ y hy g k hg hk v u
  rw [naturalDeriv_eq hL hν hΦ g k]
  exact fderiv_natural_zero hL hν (hΦ.conj hν g k) (natural_conj_zero hL hν hΦ hy hg hk) v u

end Lines

end HyperbolicLatticeCouplings.Lib.Taut.Bary
