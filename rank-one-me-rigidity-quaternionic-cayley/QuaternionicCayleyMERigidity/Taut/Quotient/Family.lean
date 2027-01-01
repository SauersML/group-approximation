/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Area.Main
public import QuaternionicCayleyMERigidity.Taut.Quotient.Adjugate
public import QuaternionicCayleyMERigidity.Taut.Quotient.Degree
public import QuaternionicCayleyMERigidity.Taut.Quotient.Domains
public import QuaternionicCayleyMERigidity.Taut.Quotient.Gaffney
public import QuaternionicCayleyMERigidity.Taut.Stokes.Constancy
public import QuaternionicCayleyMERigidity.Taut.Stokes.Weak

/-!
# The degree of an equivariant family of locally Lipschitz maps

`E` is a Riemannian space in one chart, with orthonormal frames `L y`, on which a group `Γ` acts by
isometries that preserve the orientation (`FrameAction`). A countable group `G` acts on `Ω`, and on
`E` in two ways, through `φ` and through `ψ`. The theorem `exists_hasDegree_of_action` is the degree
theorem for a family `Q ω : E → E` that is equivariant from `φ` to `ψ`: all its hypotheses are proved
here from the area formula and Stokes' theorem, except the integrability of the minors of order `N - 1`
and `N` over the quotient.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function Filter Module
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

open Deform (frameDeriv HasDegree)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E → E ≃L[ℝ] E}

section Chain

omit [FiniteDimensional ℝ E] in
/-- The chain rule in the frames. -/
theorem frameDeriv_comp (L : E → E ≃L[ℝ] E) {F S : E → E} {y : E} (hF : DifferentiableAt ℝ F (S y))
    (hS : DifferentiableAt ℝ S y) :
    frameDeriv L (fun y => F (S y)) y = (frameDeriv L F (S y)).comp (frameDeriv L S y) := by
  have h1 : fderiv ℝ (fun y => F (S y)) y = (fderiv ℝ F (S y)).comp (fderiv ℝ S y) :=
    fderiv_comp y hF hS
  refine ContinuousLinearMap.ext fun v => ?_
  change L (F (S y)) (fderiv ℝ (fun y => F (S y)) y ((L y).symm v)) =
    L (F (S y)) (fderiv ℝ F (S y) ((L (S y)).symm (L (S y) (fderiv ℝ S y ((L y).symm v)))))
  rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem frameDeriv_eq_zero (L : E → E ≃L[ℝ] E) {S : E → E} {y : E}
    (h : ¬DifferentiableAt ℝ S y) : frameDeriv L S y = 0 := by
  rw [frameDeriv, fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a map that is conjugate to `S` by two motions. -/
theorem frameDeriv_conj {Γ : Type*} [Group Γ] [MulAction Γ E] (L : E → E ≃L[ℝ] E)
    (hd : ∀ g : Γ, Differentiable ℝ fun y : E => g • y) {g h : Γ} {S F : E → E}
    (hF : ∀ y, F (g • y) = h • S y) (y : E) :
    frameDeriv L F (g • y) = ((frameDeriv L (fun z => h • z) (S y)).comp (frameDeriv L S y)).comp
      (frameDeriv L (fun z => g⁻¹ • z) (g • y)) := by
  by_cases hS : DifferentiableAt ℝ S y
  · have e : F = fun z => h • S (g⁻¹ • z) := funext fun z => by rw [← hF, smul_inv_smul]
    have hS' : DifferentiableAt ℝ S (g⁻¹ • g • y) := by rwa [inv_smul_smul]
    have h1 : frameDeriv L (fun z => h • S (g⁻¹ • z)) (g • y) =
        (frameDeriv L (fun z => h • S z) (g⁻¹ • g • y)).comp
          (frameDeriv L (fun z => g⁻¹ • z) (g • y)) :=
      frameDeriv_comp L (F := fun z => h • S z) (S := fun z => g⁻¹ • z)
        ((hd h _).comp _ hS') (hd g⁻¹ _)
    have h2 : frameDeriv L (fun z => h • S z) y =
        (frameDeriv L (fun z => h • z) (S y)).comp (frameDeriv L S y) :=
      frameDeriv_comp L (F := fun z => h • z) (hd h _) hS
    rw [e, h1, inv_smul_smul, h2]
  · have hF' : ¬DifferentiableAt ℝ F (g • y) := by
      intro hF'
      have e : S = fun z => h⁻¹ • F (g • z) := funext fun z => by rw [hF, inv_smul_smul]
      refine hS ?_
      rw [e]
      exact (hd h⁻¹ _).comp y (hF'.comp y (hd g y))
    rw [frameDeriv_eq_zero L hF', frameDeriv_eq_zero L hS, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.zero_comp]

omit [FiniteDimensional ℝ E] in
theorem minorNorm_le_one {A : E →L[ℝ] E} (h : ∀ v, ‖A v‖ = ‖v‖) (k : ℕ) : minorNorm k A ≤ 1 :=
  (minorNorm_le_pow k A).trans (pow_le_one₀ (norm_nonneg _)
    (A.opNorm_le_bound zero_le_one fun v => by rw [h, one_mul]))

variable [MeasurableSpace E] [BorelSpace E]

/-- The derivative in the frames is measurable in the parameter and the point. -/
theorem measurable_frameDeriv {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (hL : Continuous fun y => (L y : E →L[ℝ] E)) {Q : Ω → E → E}
    (hQ : Measurable fun p : Ω × E => Q p.1 p.2) (hc : ∀ ω, Continuous (Q ω)) :
    Measurable fun p : Ω × E => frameDeriv L (Q p.1) p.2 := by
  obtain ⟨D, hD, hDQ⟩ := Area.exists_measurable_fderiv isOpen_univ hQ fun ω => (hc ω).continuousOn
  have h1 : D = fun p : Ω × E => fderiv ℝ (Q p.1) p.2 := funext fun p => hDQ p (mem_univ _)
  rw [h1] at hD
  have h2 : (fun y => ((L y).symm : E →L[ℝ] E)) =
      fun y => ContinuousLinearMap.inverse (L y : E →L[ℝ] E) := by
    funext y
    rw [ContinuousLinearMap.inverse_equiv]
  have h3 : Continuous fun y => ((L y).symm : E →L[ℝ] E) := by
    rw [h2]
    exact continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y => (L y : E →L[ℝ] E))
        (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (L y)).continuousAt hL.continuousAt
  have h4 : Measurable fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := E)).continuous.measurable
  exact h4.comp ((h4.comp ((hL.measurable.comp hQ).prodMk hD)).prodMk
    (h3.measurable.comp measurable_snd))

end Chain

variable [MeasurableSpace E] [BorelSpace E]

/-- `Γ` acts on the space by isometries that preserve the orientation, and properly. -/
structure FrameAction (μ : Measure E) (L : E → E ≃L[ℝ] E) (Γ : Type*) [Group Γ] [MulAction Γ E] :
    Prop where
  differentiable : ∀ g : Γ, Differentiable ℝ fun y : E => g • y
  norm_eq : ∀ (g : Γ) (y v : E), ‖frameDeriv L (fun y => g • y) y v‖ = ‖v‖
  det_eq_one : ∀ (g : Γ) (y : E), (frameDeriv L (fun y => g • y) y).det = 1
  measurePreserving : ∀ g : Γ,
    MeasurePreserving (fun y : E => g • y) (frameVol μ L) (frameVol μ L)
  finite : ∀ A : Set E, IsCompact A → {g : Γ | ∃ y ∈ A, g • y ∈ A}.Finite

section Through

variable {G Γ Ω H : Type*} [Group G] [Countable G] [Group Γ] [MeasurableSpace Ω] [MeasurableSpace H]
  [MulAction G Ω] [MulAction Γ H] [MeasurableConstSMul G Ω] {m : Measure Ω}
  [SMulInvariantMeasure G Ω m] {φ : G →* Γ}

/-- `isFundamentalDomain_prod` for the action through `φ`. -/
theorem isFundamentalDomain_through [MeasurableConstSMul Γ H] [SFinite m] {μ : Measure H}
    [SFinite μ] [SMulInvariantMeasure Γ H μ] (hφ : Surjective φ) {X : Set Ω}
    (hX : IsFundamentalDomain φ.ker X m) {Δ : Set H} (hΔ : IsFundamentalDomain Γ Δ μ) :
    IsFundamentalDomain G (X ×ˢ (show Set (Through φ H) from Δ)) (m.prod (throughMeasure φ μ)) := by
  letI : MulAction Γ (Through φ H) := inferInstanceAs (MulAction Γ H)
  exact isFundamentalDomain_prod (H := Through φ H) (μ := throughMeasure φ μ) hφ (fun _ _ => rfl) hX hΔ

omit [MeasurableSpace H] in
/-- `boundedMultiplicity` for the action through `φ`. -/
theorem boundedMultiplicity_through {X : Set Ω} (hX : IsFundamentalDomain φ.ker X m)
    {K : ℕ → Set H} (hK : ∀ j, {γ : Γ | ∃ y ∈ K j, γ • y ∈ K j}.Finite) :
    BoundedMultiplicity (H₂ := Through φ H) G m K := by
  letI : MulAction Γ (Through φ H) := inferInstanceAs (MulAction Γ H)
  exact boundedMultiplicity (H := Through φ H) (φ := φ) (fun _ _ => rfl) hX fun j =>
    ⟨_, fun z => encard_le_of_finite (hK j) z⟩

end Through

/-- **The degree theorem for an equivariant family of locally Lipschitz maps.** -/
theorem exists_hasDegree_of_action {μ : Measure E} [μ.IsAddHaarMeasure]
    (hL : Continuous fun y => (L y : E →L[ℝ] E)) (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det)
    {k : ℕ} (hk : finrank ℝ E = k + 1) {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρc : ∀ r, IsCompact {y | ρ y ≤ r}) {C₀ : ℝ} (hρL : ∀ y v, |fderiv ℝ ρ y v| ≤ C₀ * ‖L y v‖)
    {Γ : Type*} [Group Γ] [MulAction Γ E] (h : FrameAction μ L Γ)
    {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction G Ω]
    [MeasurableConstSMul G Ω] {m : Measure Ω} [SFinite m] [ErgodicSMul G Ω m] {φ ψ : G →* Γ}
    (hφ : Surjective φ) (hψ : Surjective ψ) {X X' : Set Ω} (hX : IsFundamentalDomain φ.ker X m)
    (hX' : IsFundamentalDomain ψ.ker X' m) (hXf : m X' ≠ ∞) {Δ : Set E}
    (hΔ : IsFundamentalDomain Γ Δ (frameVol μ L)) (hΔc : IsCompact (closure Δ)) {Q : Ω → E → E}
    (hQ : Measurable fun p : Ω × E => Q p.1 p.2) (hQL : ∀ᵐ ω ∂m, LocallyLipschitz (Q ω))
    (hQe : ∀ g : G, ∀ᵐ ω ∂m, ∀ y, Q (g • ω) (φ g • y) = ψ g • Q ω y)
    (hint : ∀ r, r = k ∨ r = k + 1 →
      Integrable (fun p : Ω × E => minorNorm r (frameDeriv L (Q p.1) p.2))
        ((m.prod (frameVol μ L)).restrict (X ×ˢ Δ))) :
    ∃ d : ℤ, HasDegree ((m.prod (frameVol μ L)).restrict (X ×ˢ Δ))
      ((m.prod (frameVol μ L)).restrict (X' ×ˢ Δ))
      (fun q => ∀ g : G, ∀ᵐ ω ∂m, ∀ y, q (g • ω, ψ g • y) = q (ω, y))
      (fun p => (frameDeriv L (Q p.1) p.2).det) Q d := by
  haveI : SFinite (frameVol μ L) := by
    unfold frameVol
    infer_instance
  haveI : MeasurableConstSMul Γ E := ⟨fun g => (h.measurePreserving g).measurable⟩
  haveI : SMulInvariantMeasure Γ E (frameVol μ L) :=
    ⟨fun g _ hs => (h.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
  -- all maps of the family may be taken to be locally Lipschitz
  obtain ⟨Q', hQ', hlip', hQQ⟩ := Area.exists_locallyLipschitzOn (U := univ) hQ
    (hQL.mono fun ω hω => hω.locallyLipschitzOn)
  have hlip : ∀ ω, LocallyLipschitz (Q' ω) := fun ω => locallyLipschitzOn_univ.1 (hlip' ω)
  have he : ∀ g : G, ∀ᵐ ω ∂m, ∀ y, Q' (g • ω) (φ g • y) = ψ g • Q' ω y := by
    intro g
    filter_upwards [hQe g, hQQ, (measurePreserving_smul g m).quasiMeasurePreserving.ae hQQ]
      with ω h1 h2 h3 y
    have h4 : Q' (g • ω) = Q (g • ω) := h3
    rw [h4, h2]
    exact h1 y
  have he' : ∀ g : G, ∀ᵐ x ∂m.prod (frameVol μ L), ∀ y, Q' (g • x.1) (φ g • y) = ψ g • Q' x.1 y :=
    fun g => Measure.quasiMeasurePreserving_fst.ae (he g)
  have hQQ' : ∀ᵐ p ∂(m.prod (frameVol μ L)).restrict (X ×ˢ Δ), Q' p.1 = Q p.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hQQ)
  -- the Jacobian and the minors
  have hmD := measurable_frameDeriv hL hQ' fun ω => (hlip ω).continuous
  have hmJ : Measurable fun p : Ω × E => (frameDeriv L (Q' p.1) p.2).det :=
    ContinuousLinearMap.continuous_det.measurable.comp hmD
  have hmM : Measurable fun p : Ω × E => minorNorm k (frameDeriv L (Q' p.1) p.2) :=
    (continuous_minorNorm k).measurable.comp hmD
  have hconj : ∀ g : G, ∀ᵐ x ∂m.prod (frameVol μ L), frameDeriv L (Q' (g • x.1)) (φ g • x.2) =
      ((frameDeriv L (fun z => ψ g • z) (Q' x.1 x.2)).comp (frameDeriv L (Q' x.1) x.2)).comp
        (frameDeriv L (fun z => (φ g)⁻¹ • z) (φ g • x.2)) := fun g =>
    (he' g).mono fun x hx => frameDeriv_conj L h.differentiable hx x.2
  have hJs : ∀ g : G, ∀ᵐ x ∂m.prod (frameVol μ L),
      (frameDeriv L (Q' (g • x.1)) (φ g • x.2)).det = (frameDeriv L (Q' x.1) x.2).det := by
    intro g
    filter_upwards [hconj g] with x hx
    rw [hx, det_comp_clm, det_comp_clm, h.det_eq_one, h.det_eq_one, one_mul, mul_one]
  have hMle : ∀ g : G, ∀ᵐ x ∂m.prod (frameVol μ L),
      minorNorm k (frameDeriv L (Q' (g • x.1)) (φ g • x.2)) ≤
        minorNorm k (frameDeriv L (Q' x.1) x.2) := by
    intro g
    filter_upwards [hconj g] with x hx
    rw [hx]
    have h0 := minorNorm_nonneg k (frameDeriv L (Q' x.1) x.2)
    refine (minorNorm_comp_le k _ _).trans ((mul_le_of_le_one_right (minorNorm_nonneg k _)
      (minorNorm_le_one (h.norm_eq _ _) k)).trans ?_)
    exact (minorNorm_comp_le k _ _).trans
      (mul_le_of_le_one_left h0 (minorNorm_le_one (h.norm_eq _ _) k))
  have hmp : ∀ g : G, MeasurePreserving (fun x : Ω × E => (g • x.1, φ g • x.2))
      (m.prod (frameVol μ L)) (m.prod (frameVol μ L)) := fun g =>
    (measurePreserving_smul g m).prod (h.measurePreserving (φ g))
  have hMs : ∀ g : G, ∀ᵐ x ∂m.prod (frameVol μ L),
      minorNorm k (frameDeriv L (Q' (g • x.1)) (φ g • x.2)) =
        minorNorm k (frameDeriv L (Q' x.1) x.2) := by
    intro g
    filter_upwards [hMle g, (hmp g).quasiMeasurePreserving.ae (hMle g⁻¹)] with x h1 h2
    have h3 : minorNorm k (frameDeriv L (Q' (g⁻¹ • g • x.1)) (φ g⁻¹ • φ g • x.2)) ≤
        minorNorm k (frameDeriv L (Q' (g • x.1)) (φ g • x.2)) := h2
    rw [map_inv, inv_smul_smul, inv_smul_smul] at h3
    exact le_antisymm h1 h3
  have hint' : ∀ r, r = k ∨ r = k + 1 → IntegrableOn
      (fun p : Ω × E => minorNorm r (frameDeriv L (Q' p.1) p.2)) (X ×ˢ Δ)
        (m.prod (frameVol μ L)) := fun r hr =>
    Integrable.congr (hint r hr) (hQQ'.mono fun p hp => by
      change minorNorm r (frameDeriv L (Q p.1) p.2) = minorNorm r (frameDeriv L (Q' p.1) p.2)
      rw [hp])
  have hiJ : IntegrableOn (fun p : Ω × E => (frameDeriv L (Q' p.1) p.2).det) (X ×ˢ Δ)
      (m.prod (frameVol μ L)) := by
    refine Integrable.mono' (hint' (k + 1) (Or.inr rfl)) hmJ.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have h1 := topMinor E (frameDeriv L (Q' p.1) p.2)
    rw [hk] at h1
    rw [h1]
    exact le_rfl
  -- test functions, and the family
  obtain ⟨T, hTK, hT⟩ := exists_testSystem (μ := μ) hL hp (Stokes.constancyTest μ)
  obtain ⟨C₁, -, hadj⟩ := exists_norm_adj_le hk
  have hfam : EquivariantFamily (H₁ := Through φ E) (H₂ := Through ψ E) G m
      (throughMeasure φ (frameVol μ L)) (throughMeasure ψ (frameVol μ L)) (X ×ˢ Δ) T Q'
      (fun ω y => (frameDeriv L (Q' ω) y).det) (fun ω y => minorNorm k (frameDeriv L (Q' ω) y))
      (fun ω => (Area.signedCount (Q' ω) univ : E → ℤ)) :=
    { measurable_map := hQ'
      measurable_jac := hmJ
      measurable_minor := hmM
      map_smul := fun g => (he' g).mono fun x hx => hx x.2
      jac_smul := hJs
      minor_smul := hMs
      integrable_jac := hiJ
      integrable_minor := hint' k (Or.inl rfl)
      area := ae_of_all _ fun ω =>
        areaFormula_frames hL hp (Area.areaFormula μ) (Area.signedAreaFormula μ ℝ) (hlip ω)
      stokes := ae_of_all _ fun ω h1 h2 f hf => by
        obtain ⟨ξ, hξ, hξc, rfl⟩ := hT f hf
        obtain ⟨r, hr⟩ := hξc.isCompact.isBounded.subset_closedBall 0
        obtain ⟨j, hj⟩ := exists_nat_ge r
        have h3 : tsupport ξ ⊆ T.K j := by
          rw [hTK]
          exact hr.trans (Metric.closedBall_subset_closedBall hj)
        exact stokes_frames hL hp (Stokes.weakStokes μ) hρ hρc hρL (hlip ω)
          (M := fun y => minorNorm k (frameDeriv L (Q' ω) y)) (fun y => hadj _)
          (T.measurableSet_K j) (h1 j) (h2 j) hξ hξc h3 }
  have hF₂ : m.prod (frameVol μ L) (X' ×ˢ Δ) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hXf (measure_ne_top_of_subset subset_closure
      (frameVol_ne_top_of_isCompact hL hp hΔc))
  have hbm : BoundedMultiplicity (H₂ := Through ψ E) G m T.K :=
    boundedMultiplicity_through (H := E) (K := T.K) hX' fun j => by
      rw [hTK]
      exact h.finite _ (isCompact_closedBall _ _)
  obtain ⟨d, -, hd⟩ := hfam.exists_degree (isFundamentalDomain_through hφ hX hΔ)
    (isFundamentalDomain_through hψ hX' hΔ) hF₂ hbm
  refine ⟨d, fun q hq hqb hqi => Eq.trans ?_ (hd q hq hqb fun g =>
    (Measure.quasiMeasurePreserving_fst.ae (hqi g)).mono fun x hx => hx x.2)⟩
  refine integral_congr_ae (hQQ'.mono fun p hp => ?_)
  change (frameDeriv L (Q p.1) p.2).det * q (p.1, Q p.1 p.2) =
    (frameDeriv L (Q' p.1) p.2).det * q (p.1, Q' p.1 p.2)
  rw [hp]

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
