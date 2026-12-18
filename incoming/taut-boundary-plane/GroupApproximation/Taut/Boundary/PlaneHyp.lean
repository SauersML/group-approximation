import GroupApproximation.Taut.Boundary.Maps
import GroupApproximation.Taut.Boundary.PlaneRays
import GroupApproximation.Taut.Frame.PlaneStatement
import Mathlib.Probability.Kernel.WithDensity

/-!
# The boundary maps of a coupling of a cocompact lattice of the Cayley hyperbolic plane

`planeBoundaryStatement` proves the statement `PlaneBoundaryStatement` of
`Frame/PlaneStatement.lean`: an ergodic coupling of a cocompact lattice of the Cayley hyperbolic
plane with itself has measurable equivariant boundary maps in both directions, and the images of the
visual measure have no atoms.

It is `exists_boundaryMap_left` and `exists_boundaryMap_right` for the group of all isometries of
the plane, with the topology of pointwise convergence. The centre of a measure is its barycentre, a
point of the plane gives back its visual measure, and the gauge, the translations, the unipotent
elements and the rays are those of `PlaneAxis.lean` and `PlaneRays.lean`. All this is proved for the
plane of any product that multiplies the norms (`exists_boundaryMap_model`); only the last step
names the octonions. The orientation is not used.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set

namespace GroupApproximation.Taut.Plane

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} [FiniteDimensional ℝ E]

/-! ### The visual measures and the barycentre -/

section Measures

variable [MeasurableSpace E] [BorelSpace E] {δ : ℕ}

/-- The visual measures are carried along by the isometries. -/
theorem map_smul_visual (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (g : M.Isom) (y : E) :
    (M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt y)).map (fun ξ => g • ξ) =
      M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt (act g y)) := by
  have hv := isVisual (M := M) hN hδ
  have hy := norm_pt_lt y
  have e1 := hv.map_eq (motion (M := M) hy).symm
  have e2 := hv.map_eq ((isoMotion g).comp (motion (M := M) hy).symm)
  have k1 : (motion (M := M) hy).symm.toFun 0 = pt y := mot_inv_zero hy
  have k2 : ((isoMotion g).comp (motion (M := M) hy).symm).toFun 0 = pt (act g y) :=
    (congrArg (isoMotion g).toFun k1).trans (isoMotion_pt g y)
  have k3 : (((isoMotion g).comp (motion (M := M) hy).symm).bd :
      Bary.Boundary E → Bary.Boundary E) =
      (isoMotion g).bd ∘ (motion (M := M) hy).symm.bd := rfl
  rw [k1] at e1
  rw [k2, k3, ← Measure.map_map (isoMotion g).bd.measurable
    (motion (M := M) hy).symm.bd.measurable, e1] at e2
  exact e2

/-- The barycentre and the visual measures. -/
theorem hasCentre_boundary (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) :
    Boundary.HasCentre M.Isom (Bary.Boundary E) M.Point := by
  haveI := isProbabilityMeasure_vis0 (E := E) (by omega)
  have hb : Measurable fun q : M.Point × Bary.Boundary E =>
      (⟨pt (M.chart q.1), mem_ball_zero_iff.2 (norm_pt_lt _)⟩ : ball (0 : E) 1) :=
    (((contDiff_pt (n := 0)).continuous.comp (M.chart.continuous.comp continuous_fst)).subtype_mk
      fun q => mem_ball_zero_iff.2 (norm_pt_lt (M.chart q.1))).measurable
  have hd : Measurable (Function.uncurry fun (y : M.Point) (ξ : Bary.Boundary E) =>
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) + δ - 2) *
        M.lines.busemann ξ (pt (M.chart y))))) :=
    M.lines.measurable_visualDensity ((Module.finrank ℝ E : ℝ) + δ - 2) measurable_snd hb
  obtain ⟨κ, hκ⟩ : ∃ κ : Kernel M.Point (Bary.Boundary E), ∀ y, κ y =
      M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt (M.chart y)) :=
    ⟨(Kernel.const M.Point (vis0 E)).withDensity fun y ξ =>
      ENNReal.ofReal (Real.exp (-((Module.finrank ℝ E : ℝ) + δ - 2) *
        M.lines.busemann ξ (pt (M.chart y)))), fun y => by
      rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
      rfl⟩
  refine ⟨fun μ => M.chart.symm (Bary.IsModel.cbar M.lines (MeasurableEquiv.refl _) μ), κ,
    ⟨fun y => ?_⟩, ?_, fun g μ hμ => ?_, fun g y => ?_⟩
  · rw [hκ]
    exact isProbabilityMeasure_visual (by omega) hδ rfl (norm_pt_lt _)
  · exact M.chart.symm.continuous.measurable.comp
      ((Bary.IsModel.measurable_cbar (homogeneous M) (MeasurableEquiv.refl _)).comp
        measurable_subtype_coe)
  · haveI := hμ.1
    have hs : Bary.Lines.SmallAtoms (μ.map (MeasurableEquiv.refl (Bary.Boundary E))) := by
      have h : μ.map (MeasurableEquiv.refl (Bary.Boundary E)) = μ := Measure.map_id
      rw [h]
      refine ⟨IsProbabilityMeasure.ne_zero μ, fun ξ => ?_⟩
      rw [measure_univ, one_div]
      exact hμ.2 ξ
    have h := (Bary.IsModel.cbar_map (homogeneous M) (MeasurableEquiv.refl _)
      (isoMotion g).bd.measurable (isoMotion g) (fun _ => rfl) hs).trans
        ((congrArg ofPt (isoMotion_pt g
          (Bary.IsModel.cbar M.lines (MeasurableEquiv.refl _) μ))).trans (ofPt_pt _))
    exact congrArg M.chart.symm h
  · rw [hκ, hκ]
    exact (map_smul_visual hN hδ g (M.chart y)).symm

theorem quasiMeasurePreserving_visual (hN : 3 ≤ Module.finrank ℝ E)
    (hδ : ∀ ξ : Bary.Boundary E, LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ)
    (g : M.Isom) (y : E) : Measure.QuasiMeasurePreserving (fun ξ : Bary.Boundary E => g • ξ)
      (M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt y))
      (M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt y)) := by
  refine ⟨(isoMotion g).bd.measurable, ?_⟩
  rw [map_smul_visual hN hδ]
  exact visual_absolutelyContinuous _ _ (norm_pt_lt y)

end Measures

/-! ### A group of isometries -/

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ E]
  (hΓ : ∀ (g : Γ) (y z : E), M.dst (g • y) (g • z) = M.dst y z)

/-- A group that keeps the distances maps to the group of isometries. -/
def isomHom : Γ →* M.Isom where
  toFun g := mkIsom (fun y => g • y) (fun y => g⁻¹ • y) (inv_smul_smul g) (smul_inv_smul g) (hΓ g)
  map_one' := IsometryEquiv.ext fun y => one_smul Γ (y : E)
  map_mul' g h := IsometryEquiv.ext fun y => mul_smul g h (y : E)

theorem isomHom_smul (g : Γ) (ξ : Bary.Boundary E) :
    isomHom hΓ g • ξ = (grpMotion hΓ g).bd ξ :=
  smul_eq_bd (isomHom hΓ g) (grpMotion hΓ g) (fun y => grpMotion_pt hΓ g y) ξ

omit [FiniteDimensional ℝ E] in
/-- The group acts on the metric space as it acts on the chart. -/
theorem isUniformAction_point (hu : IsUniformAction Γ E) :
    letI := MulAction.compHom M.Point (isomHom hΓ)
    IsUniformAction Γ M.Point := by
  letI := MulAction.compHom M.Point (isomHom hΓ)
  refine ⟨fun g => (isomHom hΓ g).continuous, fun g y h => hu.free g (y : E) h,
    fun K L hK hL => ?_, ?_⟩
  · refine (hu.finite_inter (M.chart '' K) (M.chart '' L) (hK.image M.chart.continuous)
      (hL.image M.chart.continuous)).subset ?_
    rintro g ⟨y, hy, hgy⟩
    exact ⟨M.chart y, mem_image_of_mem _ hy, mem_image_of_mem M.chart hgy⟩
  · obtain ⟨K, hK, h⟩ := hu.cocompact
    exact ⟨M.chart ⁻¹' K, M.chart.isCompact_preimage.2 hK, fun y => h (M.chart y)⟩

variable [MeasurableSpace E] [BorelSpace E] {δ : ℕ}

/-- **Lemma 1 for the plane of a product that multiplies the norms.** -/
theorem exists_boundaryMap_model (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hu : IsUniformAction Γ E)
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (hc : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) (i : Bool) :
    letI := boundaryAction hΓ
    ∃ Φ : Ω × Bary.Boundary E → Bary.Boundary E, Measurable Φ ∧
      (∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂(M.space hN hδ).ν 0,
        Φ (γ • ω, side i γ • b) = side (!i) γ • Φ (ω, b)) ∧
      ∀ᵐ ω ∂m, ∀ c, (M.space hN hδ).ν 0 {b | Φ (ω, b) = c} = 0 := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : MulAction Γ M.Isom := MulAction.compHom M.Isom (isomHom hΓ)
  letI : MulAction Γ M.Point := MulAction.compHom M.Point (isomHom hΓ)
  letI : MulAction Γ (Bary.Boundary E) := boundaryAction hΓ
  have hb : ∀ (g : Γ) (ξ : Bary.Boundary E), g • ξ = isomHom hΓ g • ξ := fun g ξ =>
    (isomHom_smul hΓ g ξ).symm
  haveI : IsScalarTower Γ M.Isom M.Isom := ⟨fun g k l => mul_assoc (isomHom hΓ g) k l⟩
  haveI : IsScalarTower Γ M.Isom M.Point := ⟨fun g k y => mul_smul (isomHom hΓ g) k y⟩
  haveI : IsScalarTower Γ M.Isom (Bary.Boundary E) := ⟨fun g k ξ =>
    (mul_smul (isomHom hΓ g) k ξ).trans (hb g (k • ξ)).symm⟩
  haveI := (M.space hN hδ).prob 0
  haveI := (M.space hN hδ).noAtoms 0
  haveI := isPretransitive_boundary (M := M)
  have hu' : IsUniformAction Γ M.Point := isUniformAction_point hΓ hu
  haveI : Countable Γ := countable_of_isUniformAction hu'
  haveI : ProperlyDiscontinuousSMul Γ M.Point := by
    constructor
    intro A B hA hB
    refine (hu'.finite_inter A B hA hB).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    exact ⟨y, hy, hy'⟩
  have hF := fundamentalDomainOfUniform Γ M.Point hu'
  obtain ⟨o⟩ : Nonempty M.Point := inferInstance
  have hproper : ∀ L : Set M.Point, IsCompact L →
      ∃ C : Set M.Isom, IsCompact C ∧ ∀ g : M.Isom, g • o ∈ L → g ∈ C := fun L hL => by
    obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall o
    exact ⟨_, IsomGroup.isCompact_setOf_dist_le o r, fun g hg => mem_closedBall.1 (hr hg)⟩
  have hν : ∀ g : M.Isom, Measure.QuasiMeasurePreserving
      (fun ξ : Bary.Boundary E => g • ξ) ((M.space hN hδ).ν 0) ((M.space hN hδ).ν 0) := fun g =>
    quasiMeasurePreserving_visual hN hδ g 0
  have R := rays M Γ (isomHom hΓ) (fun _ _ => rfl) hb
  cases i with
  | true =>
    obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := Boundary.exists_boundaryMap_left hc he hν (northSouth M) R o
      hproper hF hF (hasCentre_boundary hN hδ) (hasGauge_boundary M)
    exact ⟨Φ, hΦ, fun γ => hΦeq γ.1 γ.2, hΦ0⟩
  | false =>
    obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := Boundary.exists_boundaryMap_right hc he hν (northSouth M) R o
      hproper hF hF (hasCentre_boundary hN hδ) (hasGauge_boundary M)
    exact ⟨Φ, hΦ, fun γ => hΦeq γ.1 γ.2, hΦ0⟩

end Group

end Model

/-! ### The Cayley plane -/

universe u v

variable [MeasurableSpace Cayley.Octo.Tangent] [BorelSpace Cayley.Octo.Tangent]

/-- **Lemma 1 for the Cayley hyperbolic plane.** -/
theorem planeBoundaryStatement : PlaneBoundaryStatement.{u, v} := by
  intro Γ _ _ hΓ Ω _ _ _ m hc he i
  exact Model.exists_boundaryMap_model (M := cayleyModel) hΓ.dist_eq
    (by rw [Cayley.Octo.finrank_tangent]; norm_num) trace_cayleyLines hΓ.uniform hc he i

end GroupApproximation.Taut.Plane
