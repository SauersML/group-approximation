/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Bary.Natural
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Natural maps are smooth

The natural map of a map of the boundary is infinitely differentiable: its value solves the equation
that the mean of the gradients of the Busemann functions vanishes, and this equation is smooth.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff

universe u

namespace RankOneMERigidity.Lib.Taut.Bary

/-- An integral over a compact family of smooth functions is smooth. -/
theorem contDiffOn_integral_family {A E : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] {Z : Type*} [MeasurableSpace Z] (lam : Measure Z)
    [IsFiniteMeasure lam] {c : Z → A} (hc : Measurable c) {K : Set A} (hK : IsCompact K)
    (hcK : ∀ z, c z ∈ K) {U : Set E} (hU : IsOpen U) {O : Set (A × E)} (hO : IsOpen O)
    (hKU : K ×ˢ U ⊆ O) (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (H : A × E → W),
      ContDiffOn ℝ ∞ H O → ContDiffOn ℝ n (fun q => ∫ z, H (c z, q) ∂lam) U := by
  -- continuous functions of the parameter are measurable along `c`
  have hmeas : ∀ {W : Type u} [NormedAddCommGroup W] (H : A × E → W), ContinuousOn H O →
      ∀ q ∈ U, AEStronglyMeasurable (fun z => H (c z, q)) lam := by
    intro W _ H hH q hq
    have h1 : Continuous fun a : K => H ((a : A), q) :=
      hH.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun a => hKU ⟨a.2, hq⟩
    have h2 : Measurable fun z => (⟨c z, hcK z⟩ : K) := hc.subtype_mk
    exact (h1.stronglyMeasurable.comp_measurable h2).aestronglyMeasurable
  have hbound : ∀ {W : Type u} [NormedAddCommGroup W] (H : A × E → W), ContinuousOn H O →
      ∀ B : Set E, IsCompact B → B ⊆ U → ∃ C : ℝ, ∀ z, ∀ q ∈ B, ‖H (c z, q)‖ ≤ C := by
    intro W _ H hH B hB hBU
    obtain ⟨C, hC⟩ := (hK.prod hB).exists_bound_of_continuousOn
      (hH.mono ((prod_mono Subset.rfl hBU).trans hKU))
    exact ⟨C, fun z q hq => hC (c z, q) ⟨hcK z, hq⟩⟩
  have hderiv : ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (H : A × E → W), ContDiffOn ℝ ∞ H O → ∀ q ∈ U,
      HasFDerivAt (fun q => ∫ z, H (c z, q) ∂lam)
        (∫ z, (fderiv ℝ H (c z, q)).comp (ContinuousLinearMap.inr ℝ A E) ∂lam) q := by
    intro W _ _ _ H hH q hq
    have hH' : ContinuousOn (fun p => (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ A E)) O :=
      (hH.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hq)
    have hB : IsCompact (closedBall q r) := isCompact_closedBall q r
    obtain ⟨C, hC⟩ := hbound H hH.continuousOn _ hB hrU
    obtain ⟨D, hD⟩ := hbound _ hH' _ hB hrU
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun q z => H (c z, q))
      (F' := fun q z => (fderiv ℝ H (c z, q)).comp (ContinuousLinearMap.inr ℝ A E))
      (bound := fun _ => D) (closedBall_mem_nhds q hr) ?_ ?_ (hmeas _ hH' q hq)
      (ae_of_all _ fun z x hx => hD z x hx) (integrable_const D)
      (ae_of_all _ fun z x hx => ?_)
    · filter_upwards [hU.mem_nhds hq] with x hx using hmeas H hH.continuousOn x hx
    · exact Integrable.of_bound (hmeas H hH.continuousOn q hq) C
        (ae_of_all _ fun z => hC z q (mem_closedBall_self hr.le))
    · have hp : (c z, x) ∈ O := hKU ⟨hcK z, hrU hx⟩
      have h1 : HasFDerivAt H (fderiv ℝ H (c z, x)) (c z, x) :=
        ((hH.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp x (hasFDerivAt_prodMk_right (c z) x)
  induction n with
  | zero =>
    intro W _ _ _ H hH
    exact contDiffOn_zero.2 fun q hq => (hderiv H hH q hq).continuousAt.continuousWithinAt
  | succ n ih =>
    intro W _ _ _ H hH
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hderiv H hH q hq).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hH' : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ A E)) O :=
      (hH.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const
    exact (ih _ hH').congr fun q hq => (hderiv H hH q hq).fderiv

namespace Lines

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The natural map of a map of the boundary is smooth. -/
theorem contDiffOn_natural_top {L : Lines V} (hL : L.Homogeneous) {ν : Measure (Boundary V)}
    {h : ℝ} (hν : L.IsVisual ν h) {Φ : Boundary V → Boundary V} (hΦ : Admissible ν Φ) :
    ContDiffOn ℝ ∞ (L.natural ν h Φ) (ball 0 1) := by
  haveI := hν.prob
  borelize (V →L[ℝ] V)
  obtain ⟨hmap, hF1⟩ := naturalSmooth hL ν h Φ hν hΦ
  intro y₀ hy₀
  refine ContDiffAt.contDiffWithinAt ?_
  set F : V → V := L.natural ν h Φ with hFdef
  obtain ⟨g, hg⟩ := hL _ (hmap hy₀)
  set Ψ : Boundary V → Boundary V := g.bd ∘ Φ with hΨdef
  have hΨ : Measurable Ψ := g.bd.measurable.comp hΦ.measurable
  -- the data of a boundary point
  set d : Boundary V × Boundary V → (V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V)) :=
    fun s => (((s.1 : V), L.proj s.1), ((s.2 : V), L.proj s.2)) with hddef
  have hd : Continuous d :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (L.continuous_proj.comp continuous_fst)).prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (L.continuous_proj.comp continuous_snd))
  set c : Boundary V → (V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V)) := fun ξ => d (ξ, Ψ ξ) with hcdef
  have hc : Measurable c := hd.measurable.comp (measurable_id.prodMk hΨ)
  set H : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) → V := fun p =>
    Real.exp (-h * (Real.log ‖p.1.1.1 - p.1.1.2 p.2.1‖ - Real.log (1 - ‖p.2.1‖ ^ 2) / 2)) •
      ((1 - ‖p.2.2‖ ^ 2)⁻¹ • p.2.2 -
        (‖p.1.2.1 - p.1.2.2 p.2.2‖ ^ 2)⁻¹ • (p.1.2.1 - p.1.2.2 p.2.2)) with hHdef
  set O : Set (((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V)) :=
    {p | p.1.1.1 - p.1.1.2 p.2.1 ≠ 0 ∧ p.1.2.1 - p.1.2.2 p.2.2 ≠ 0 ∧
      0 < 1 - ‖p.2.1‖ ^ 2 ∧ 0 < 1 - ‖p.2.2‖ ^ 2} with hOdef
  have hO : IsOpen O := by
    rw [hOdef]
    simp only [Set.setOf_and]
    refine (isOpen_ne_fun ?_ continuous_const).inter ((isOpen_ne_fun ?_ continuous_const).inter
      ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)))
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  have hH : ContDiffOn ℝ ∞ H O := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ContDiffAt.contDiffWithinAt ?_
    have a1 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        p.1.1.1 - p.1.1.2 p.2.1) p :=
      ContDiffAt.sub (by fun_prop) (ContDiffAt.clm_apply (by fun_prop) (by fun_prop))
    have a2 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        p.1.2.1 - p.1.2.2 p.2.2) p :=
      ContDiffAt.sub (by fun_prop) (ContDiffAt.clm_apply (by fun_prop) (by fun_prop))
    have b1 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        1 - ‖p.2.1‖ ^ 2) p :=
      contDiffAt_const.sub (ContDiffAt.norm_sq ℝ (by fun_prop))
    have b2 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        1 - ‖p.2.2‖ ^ 2) p :=
      contDiffAt_const.sub (ContDiffAt.norm_sq ℝ (by fun_prop))
    have e1 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        Real.exp (-h * (Real.log ‖p.1.1.1 - p.1.1.2 p.2.1‖ -
          Real.log (1 - ‖p.2.1‖ ^ 2) / 2))) p :=
      (contDiffAt_const.mul (((a1.norm ℝ h1).log (norm_ne_zero_iff.2 h1)).sub
        ((b1.log h3.ne').div_const 2))).exp
    have e2 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        (1 - ‖p.2.2‖ ^ 2)⁻¹ • p.2.2) p :=
      (b2.inv h4.ne').smul (by fun_prop)
    have e3 : ContDiffAt ℝ ∞ (fun p : ((V × (V →L[ℝ] V)) × (V × (V →L[ℝ] V))) × (V × V) =>
        (‖p.1.2.1 - p.1.2.2 p.2.2‖ ^ 2)⁻¹ • (p.1.2.1 - p.1.2.2 p.2.2)) p :=
      ((a2.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 h2))).smul a2
    exact e1.smul (e2.sub e3)
  set G : V × V → V := fun q => ∫ ξ, H (c ξ, q) ∂ν with hGdef
  have hKU : range d ×ˢ (ball (0 : V) 1 ×ˢ ball (0 : V) 1) ⊆ O := by
    rintro ⟨a, q⟩ ⟨⟨s, rfl⟩, hq1, hq2⟩
    exact ⟨norm_pos_iff.1 (L.gap_pos (ξ := s.1) hq1), norm_pos_iff.1 (L.gap_pos (ξ := s.2) hq2),
      one_sub_sq_pos hq1, one_sub_sq_pos hq2⟩
  have hGs : ContDiffOn ℝ ∞ G (ball (0 : V) 1 ×ˢ ball (0 : V) 1) :=
    contDiffOn_infty.2 fun n => contDiffOn_integral_family ν hc (isCompact_range hd)
      (fun ξ => mem_range_self _) (isOpen_ball.prod isOpen_ball) hO hKU n H hH
  -- `G` is the mean of the gradients, seen after the motion
  have hfin : ∀ y ∈ ball (0 : V) 1, IsFiniteMeasure ((L.visual ν h y).map Φ) := fun y hy =>
    hν.isFiniteMeasure_map hL hy
  have hfin' : ∀ y ∈ ball (0 : V) 1, IsFiniteMeasure (((L.visual ν h y).map Φ).map g.bd) := by
    intro y hy
    haveI := hfin y hy
    infer_instance
  have hGm : ∀ y ∈ ball (0 : V) 1, ∀ x ∈ ball (0 : V) 1,
      G (y, x) = L.meanGrad (((L.visual ν h y).map Φ).map g.bd) x := by
    intro y hy x hx
    have h1 : ((L.visual ν h y).map Φ).map g.bd =
        weighted ν Ψ fun ξ => Real.exp (-h * L.busemann ξ y) := by
      rw [Measure.map_map g.bd.measurable hΦ.measurable]
      rfl
    rw [h1]
    exact (integral_weighted hΨ
      ((L.smoothFamily_density h ν measurable_id).measurable y hy)
      (fun _ => (Real.exp_pos _).le)
      (continuous_left L.continuousOn_grad hx).aestronglyMeasurable).symm
  -- the point to solve for
  set Fg : V → V := fun y => g.toFun (F y) with hFg
  have hzero : ∀ y ∈ ball (0 : V) 1, G (y, Fg y) = 0 := by
    intro y hy
    haveI := hfin y hy
    haveI := hfin' y hy
    have hs := hν.smallAtoms hL hΦ hy
    have hb : L.bar (((L.visual ν h y).map Φ).map g.bd) = Fg y := barEquivariant hL _ (hfin y hy) hs g
    rw [hGm y hy (Fg y) (g.mapsTo (hmap hy)), ← hb]
    exact (L.isBar_bar (hs.map g.bd)).meanGrad_eq_zero
  have hFg0 : Fg y₀ = 0 := hg
  have hmem : ((y₀, 0) : V × V) ∈ ball (0 : V) 1 ×ˢ ball (0 : V) 1 := ⟨hy₀, mem_ball_self one_pos⟩
  have hcd : ContDiffAt ℝ ∞ G (y₀, 0) :=
    hGs.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
  have hinv : (fderiv ℝ G (y₀, 0) ∘L .inr ℝ V V).IsInvertible := by
    haveI := hfin' y₀ hy₀
    set μ' := ((L.visual ν h y₀).map Φ).map g.bd with hμ'
    have h1 : HasFDerivAt (fun x => G (y₀, x)) (fderiv ℝ G (y₀, 0) ∘L .inr ℝ V V) 0 :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
        (hasFDerivAt_prodMk_right y₀ (0 : V))
    have h2 : HasFDerivAt (fun x => ∫ ξ, L.grad ξ x ∂μ') (∫ ξ, L.hessAt ξ 0 ∂μ') 0 :=
      (L.smoothFamily_grad μ' measurable_id).hasFDerivAt_integral (mem_ball_self one_pos)
    have h3 : (fun x => G (y₀, x)) =ᶠ[𝓝 0] fun x => ∫ ξ, L.grad ξ x ∂μ' := by
      filter_upwards [ball_mem_nhds (0 : V) one_pos] with x hx using hGm y₀ hy₀ x hx
    rw [h1.unique (h2.congr_of_eventuallyEq h3), ← L.hess_eq]
    exact L.hess_isInvertible ((hν.smallAtoms hL hΦ hy₀).map g.bd)
  have hpn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ : V → V := hcd.implicitFunction hpn hinv with hφ
  have hφ1 : ContDiffAt ℝ ∞ φ y₀ := hcd.contDiffAt_implicitFunction hpn hinv
  have hφ0 : φ y₀ = 0 := hcd.implicitFunction_apply_self hpn hinv
  have hFc : ContinuousAt F y₀ := hF1.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₀)
  have hFgc : ContinuousAt Fg y₀ :=
    (g.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds (hmap hy₀))).comp hFc
  have ht : Tendsto (fun y => (y, Fg y)) (𝓝 y₀) (𝓝 (y₀, 0)) := by
    have h1 : Tendsto (fun y => (y, Fg y)) (𝓝 y₀) (𝓝 (y₀, Fg y₀)) :=
      (continuousAt_id.prodMk hFgc)
    rwa [hFg0] at h1
  have hev : ∀ᶠ y in 𝓝 y₀, F y = g.invFun (φ y) := by
    filter_upwards [ht.eventually (hcd.eventually_apply_eq_iff_implicitFunction hpn hinv),
      isOpen_ball.mem_nhds hy₀] with y h1 hy
    have h2 : G (y, Fg y) = G (y₀, 0) := by
      have h3 := hzero y₀ hy₀
      rw [hFg0] at h3
      rw [hzero y hy, h3]
    have h3 : φ y = Fg y := h1.1 h2
    rw [h3]
    exact (g.left_inv (hmap hy)).symm
  have hgi : ContDiffAt ℝ ∞ g.invFun (φ y₀) := by
    rw [hφ0]
    exact g.smooth_inv.contDiffAt (ball_mem_nhds _ one_pos)
  exact (hgi.comp y₀ hφ1).congr_of_eventuallyEq hev

end Lines

end RankOneMERigidity.Lib.Taut.Bary
