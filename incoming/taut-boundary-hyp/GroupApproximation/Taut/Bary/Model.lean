import GroupApproximation.Taut.Bary.Chart
import GroupApproximation.Taut.Bary.Orth
import GroupApproximation.Taut.Det.Jacobian
import GroupApproximation.Taut.Det.Lines
import GroupApproximation.Taut.Frame.Chart
import GroupApproximation.Taut.Model.Visual

set_option autoImplicit false

/-!
# Barycentres on hyperbolic space over the real numbers, the complex numbers or the quaternions

The explicit model `Hyp K n` satisfies the hypotheses of the general theorems: the lines are the
`K`-lines (`hypLines`), the motions are given by the group of the hyperbolic form (`hypMotion`), and
the measure seen from the centre is the surface measure of the sphere (`isVisual_hypMeasure`).

* `hypBar` is the barycentre of a measure on the boundary whose atoms are all smaller than 1/2. It
  is measurable, and the group carries barycentres to barycentres (`hypBar_smul`).
* `exists_barycentre` gives the barycentre in the chart, for the deformation.
-/

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise

namespace GroupApproximation.Taut.Bary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-! ### Lines and Busemann functions -/

variable (K n) in
/-- The orthogonal projections onto the `K`-lines. -/
noncomputable def hypLines : Lines (V K n) where
  proj ξ := lineProj (ξ : V K n)
  continuous_proj := by
    have h1 : Continuous fun ξ : V K n => (rmulB ξ : K →L[ℝ] V K n) ∘L hdotL ξ :=
      rmulB.continuous.clm_comp hdotL.continuous
    have h2 : (fun ξ : Boundary (V K n) => lineProj (ξ : V K n)) =
        fun ξ : Boundary (V K n) => (rmulB (ξ : V K n) : K →L[ℝ] V K n) ∘L hdotL (ξ : V K n) := by
      funext ξ
      ext v : 1
      rw [lineProj_apply]
      rfl
    rw [h2]
    exact h1.comp continuous_subtype_val
  symm ξ v w := by
    rw [inner_lineProj, real_inner_comm, ← inner_lineProj, real_inner_comm]
  idem ξ v := by
    rw [lineProj_apply, lineProj_apply, hdot_rmul_right, hdot_self, norm_bd, one_pow, one_smul,
      one_mul]
  self ξ := by
    rw [lineProj_apply, hdot_self, norm_bd, one_pow, one_smul, rmul_one]

/-- The two formulas for the Busemann function agree. -/
theorem busemann_hypLines (ξ : Boundary (V K n)) (y : V K n) :
    (hypLines K n).busemann ξ y = buseV (ξ : V K n) y := by
  have h1 : (ξ : V K n) - lineProj (ξ : V K n) y =
      rmul (ξ : V K n) (1 - hdot (ξ : V K n) y) := by
    rw [lineProj_apply]
    ext i
    simp only [PiLp.sub_apply, rmul_apply, mul_sub, mul_one]
  have h2 : (hypLines K n).proj ξ y = lineProj (ξ : V K n) y := rfl
  rw [Lines.busemann, buseV, h2, h1, norm_rmul, norm_bd, one_mul]

/-! ### Motions -/

variable (K n) in
/-- The boundary of the model is the unit sphere. -/
def bdHomeo : Bdry K n ≃ₜ Boundary (V K n) := Homeomorph.refl (sphere (0 : V K n) 1)

/-- The motion given by an element of the group. -/
noncomputable def hypMotion (g : hypGroup K n) : (hypLines K n).Motion where
  toFun := frac g
  invFun := frac g⁻¹
  bd := (bdHomeo K n).symm.trans ((Homeomorph.smul g).trans (bdHomeo K n))
  mapsTo _ hx := mem_ball_zero_iff.2 (norm_frac_lt g (mem_ball_zero_iff.1 hx))
  mapsTo_inv _ hx := mem_ball_zero_iff.2 (norm_frac_lt g⁻¹ (mem_ball_zero_iff.1 hx))
  left_inv x hx := by
    have h := frac_mul g⁻¹ g (mem_ball_zero_iff.1 hx).le
    rw [inv_mul_cancel, frac_one] at h
    exact h.symm
  right_inv x hx := by
    have h := frac_mul g g⁻¹ (mem_ball_zero_iff.1 hx).le
    rw [mul_inv_cancel, frac_one] at h
    exact h.symm
  smooth _ hx :=
    (contDiffAt_frac g (den_ne_zero g (mem_ball_zero_iff.1 hx).le)).contDiffWithinAt
  smooth_inv _ hx :=
    (contDiffAt_frac g⁻¹ (den_ne_zero g⁻¹ (mem_ball_zero_iff.1 hx).le)).contDiffWithinAt
  busemann_sub ξ x hx y hy := by
    have h1 := buse_smul g ((bdHomeo K n).symm ξ) (Hyp.mk x (mem_ball_zero_iff.1 hx))
    have h2 := buse_smul g ((bdHomeo K n).symm ξ) (Hyp.mk y (mem_ball_zero_iff.1 hy))
    rw [busemann_hypLines, busemann_hypLines, busemann_hypLines, busemann_hypLines]
    change buse (g • (bdHomeo K n).symm ξ) (g • Hyp.mk y (mem_ball_zero_iff.1 hy)) -
        buse (g • (bdHomeo K n).symm ξ) (g • Hyp.mk x (mem_ball_zero_iff.1 hx)) =
      buse ((bdHomeo K n).symm ξ) (Hyp.mk y (mem_ball_zero_iff.1 hy)) -
        buse ((bdHomeo K n).symm ξ) (Hyp.mk x (mem_ball_zero_iff.1 hx))
    linarith

theorem hypMotion_apply (g : hypGroup K n) (x : Hyp K n) :
    (hypMotion g).toFun x = ((g • x : Hyp K n) : V K n) := rfl

theorem hypMotion_bd (g : hypGroup K n) (ξ : Bdry K n) :
    (hypMotion g).bd (bdHomeo K n ξ) = bdHomeo K n (g • ξ) := rfl

variable (K n) in
theorem homogeneous_hypLines : (hypLines K n).Homogeneous := fun y hy =>
  ⟨hypMotion (boost (Hyp.mk y (mem_ball_zero_iff.1 hy)))⁻¹,
    congrArg Hyp.val (boost_inv_smul (Hyp.mk y (mem_ball_zero_iff.1 hy)))⟩

/-! ### The measure on the boundary -/

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The surface measure of the sphere is invariant under linear isometries. -/
theorem toSphere_map (A : E ≃ₗᵢ[ℝ] E) (e : Boundary E ≃ₜ Boundary E)
    (he : ∀ ξ, (e ξ : E) = A ξ) :
    (volume : Measure E).toSphere.map e = (volume : Measure E).toSphere := by
  ext s hs
  have h1 : Ioo (0 : ℝ) 1 • ((↑) '' (e ⁻¹' s) : Set E) =
      A ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, -, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact ⟨r, hr, e ξ, ⟨e ξ, hξ, rfl⟩, by rw [he, map_smul]⟩
    · rintro ⟨r, hr, -, ⟨η, hη, rfl⟩, hx⟩
      refine ⟨r, hr, e.symm η, ⟨e.symm η, ?_, rfl⟩, A.injective ?_⟩
      · rw [e.apply_symm_apply]
        exact hη
      · rw [map_smul, ← he, e.apply_symm_apply, hx]
  rw [Measure.map_apply e.measurable hs, Measure.toSphere_apply' _ (e.measurable hs),
    Measure.toSphere_apply' _ hs, h1,
    A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]

end Isometry

variable [MeasurableSpace K] [BorelSpace K]

variable (K n) in
/-- The boundary of the model and the unit sphere, as measurable spaces. -/
def bdEquiv : Bdry K n ≃ᵐ Boundary (V K n) := (bdHomeo K n).toMeasurableEquiv

variable (K n) in
/-- The measure on the unit sphere seen from the centre. -/
noncomputable def hypMeasure : Measure (Boundary (V K n)) := (visual0 K n).map (bdEquiv K n)

theorem hypMeasure_eq : hypMeasure K n =
    (sph (V K n) univ)⁻¹ • (sph (V K n) : Measure (Boundary (V K n))) := by
  have h1 : (bdEquiv K n : Bdry K n → Boundary (V K n)) ∘ Bdry.ofSphere = id := rfl
  rw [hypMeasure, visual0, Measure.map_smul,
    Measure.map_map (bdEquiv K n).measurable Bdry.continuous_ofSphere.measurable, h1,
    Measure.map_id]

/-- The measure seen from a point, on the unit sphere. -/
theorem map_visual_bdEquiv (y : Hyp K n) :
    (visual y).map (bdEquiv K n) =
      (hypLines K n).visual (hypMeasure K n) (entropy K n) (y : V K n) := by
  have hy : (y : V K n) ∈ ball (0 : V K n) 1 := mem_ball_zero_iff.2 y.norm_lt
  have h1 : Measurable fun ξ : Boundary (V K n) =>
      ENNReal.ofReal (Real.exp (-(entropy K n : ℝ) * (hypLines K n).busemann ξ y)) :=
    ((hypLines K n).continuous_exp_busemann (entropy K n) hy).measurable.ennreal_ofReal
  rw [Lines.visual, hypMeasure, withDensity_map_eq (bdEquiv K n).measurable h1, visual]
  congr 2
  funext b
  rw [busemann_hypLines, neg_mul]
  rfl

/-- The measure on the sphere has the properties that the theorems about natural maps use. -/
theorem isVisual_hypMeasure (hN : 4 ≤ n * Module.finrank ℝ K) :
    (hypLines K n).IsVisual (hypMeasure K n) (entropy K n) := by
  have hN2 : 2 ≤ n * Module.finrank ℝ K := by omega
  haveI := isProbabilityMeasure_visual0 (K := K) hN2
  haveI : IsProbabilityMeasure (hypMeasure K n) :=
    Measure.isProbabilityMeasure_map (bdEquiv K n).measurable.aemeasurable
  refine Lines.isVisual_of_isometry (fun ξ => ?_) ?_ (fun A e he => ?_) (fun y hy => ?_)
    fun v => ?_
  · haveI := noAtoms_visual (K := K) hN2 (0 : Hyp K n)
    rw [hypMeasure, (bdEquiv K n).map_apply, IsModel.preimage_singleton, ← visual_zero]
    exact measure_singleton _
  · have h1 : 0 < entropy K n := by
      rw [entropy]
      omega
    exact Nat.cast_pos.2 h1
  · rw [hypMeasure_eq, Measure.map_smul]
    exact congrArg _ (toSphere_map A e he)
  · set y' : Hyp K n := Hyp.mk y (mem_ball_zero_iff.1 hy) with hy'
    refine ⟨hypMotion (boost y'), congrArg Hyp.val (boost_smul_zero y'), ?_⟩
    have h1 : ((hypMotion (boost y')).bd : Boundary (V K n) → Boundary (V K n)) ∘ bdEquiv K n =
        bdEquiv K n ∘ fun ξ => boost y' • ξ := rfl
    have h2 := map_visual_bdEquiv y'
    rw [← boost_smul_zero y', ← map_smul_visual0 hN2, Measure.map_map (bdEquiv K n).measurable
      (continuous_const_smul (boost y')).measurable, ← h1, boost_smul_zero] at h2
    rw [hypMeasure, Measure.map_map (hypMotion (boost y')).bd.measurable
      (bdEquiv K n).measurable]
    exact h2
  · rw [hypMeasure, integral_map_equiv]
    exact integral_inner_sq_visual0 hN2 v

/-! ### The barycentre -/

/-- The barycentre of a measure on the boundary. -/
noncomputable def hypBar (μ : Measure (Bdry K n)) : Hyp K n :=
  chart (IsModel.cbar (hypLines K n) (bdEquiv K n) μ)

variable (K n) in
theorem measurable_hypBar : Measurable (hypBar : Measure (Bdry K n) → Hyp K n) :=
  chart.continuous.measurable.comp
    (IsModel.measurable_cbar (homogeneous_hypLines K n) (bdEquiv K n))

omit [StarRing K] [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] in
theorem symm_chart (x : Hyp K n) : chart.symm x = ofBall (x : V K n) := by
  rw [Homeomorph.symm_apply_eq]
  exact Hyp.ext (toBall_ofBall (mem_ball_zero_iff.2 x.norm_lt)).symm

theorem smallAtoms_of_lt {μ : Measure (Bdry K n)} [IsProbabilityMeasure μ]
    (hμ : ∀ ξ, μ {ξ} < 2⁻¹) : SmallAtoms (μ.map (bdEquiv K n)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (bdEquiv K n).measurable.aemeasurable
  refine ⟨IsProbabilityMeasure.ne_zero _, fun ξ => ?_⟩
  rw [(bdEquiv K n).map_apply, IsModel.preimage_singleton, measure_univ, one_div]
  exact hμ _

/-- The group carries barycentres in the chart to barycentres. -/
theorem cbar_smul (g : hypGroup K n) {μ : Measure (Bdry K n)} [IsProbabilityMeasure μ]
    (hμ : SmallAtoms (μ.map (bdEquiv K n))) :
    IsModel.cbar (hypLines K n) (bdEquiv K n) (μ.map fun ξ => g • ξ) =
      chart.symm (g • chart (IsModel.cbar (hypLines K n) (bdEquiv K n) μ)) := by
  rw [IsModel.cbar_map (homogeneous_hypLines K n) (bdEquiv K n)
    (continuous_const_smul g).measurable (hypMotion g) (fun _ => rfl) hμ, symm_chart]
  rfl

/-- The group carries barycentres to barycentres, for all probability measures whose atoms are
smaller than 1/2. -/
theorem hypBar_smul (g : hypGroup K n) (μ : Measure (Bdry K n)) [IsProbabilityMeasure μ]
    (hμ : ∀ ξ, μ {ξ} < 2⁻¹) : hypBar (μ.map fun ξ => g • ξ) = g • hypBar μ := by
  rw [hypBar, cbar_smul g (smallAtoms_of_lt hμ), Homeomorph.apply_symm_apply]
  rfl

/-- The space of the deformation, if it is hyperbolic space read in the chart, is a model in the
sense of `IsModel`. -/
theorem isModel_hyp {𝓗 : Deform.Space (V K n) (Bdry K n)}
    (hL : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y) (hβ : ∀ b y, 𝓗.β b y = buse b (chart y))
    (hν : ∀ y, 𝓗.ν y = visual (chart y)) (hh : 𝓗.h = entropy K n) :
    IsModel (hypLines K n) (hypMeasure K n) (entropy K n) (bdEquiv K n)
      (fun y => hypMotion (boost (chart y))⁻¹) 𝓗 where
  h_eq := hh
  k_zero y := congrArg Hyp.val (boost_inv_smul (chart y))
  L_eq y := hL y
  β_eq b y := by
    rw [hβ, busemann_hypLines]
    rfl
  ν_eq y := by
    rw [hν]
    exact map_visual_bdEquiv (chart y)

/-- The barycentre in the chart, with all that the deformation uses of it. -/
theorem exists_barycentre (hn : 2 ≤ n) (hN : 4 ≤ n * Module.finrank ℝ K)
    {𝓗 : Deform.Space (V K n) (Bdry K n)}
    (hL : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y) (hβ : ∀ b y, 𝓗.β b y = buse b (chart y))
    (hν : ∀ y, 𝓗.ν y = visual (chart y)) (hh : 𝓗.h = entropy K n) :
    ∃ 𝓑 : Deform.Barycentre 𝓗, ∀ (g : hypGroup K n) (μ : Measure (Bdry K n))
      [IsProbabilityMeasure μ] [NullSingletonClass μ],
      𝓑.bar (μ.map fun b => g • b) = chart.symm (g • chart (𝓑.bar μ)) := by
  have hfin : Module.finrank ℝ (V K n) = n * Module.finrank ℝ K := finrank_V
  have hδ : 1 ≤ Module.finrank ℝ K := Module.finrank_pos
  have hcard : Fintype.card (Fin (Module.finrank ℝ (V K n))) = n * Module.finrank ℝ K := by
    rw [Fintype.card_fin, hfin]
  have hle : Module.finrank ℝ K + 2 ≤ n * Module.finrank ℝ K := by
    rcases Nat.lt_or_ge (Module.finrank ℝ K) 2 with h | h
    · omega
    · nlinarith
  set b := stdOrthonormalBasis ℝ (V K n) with hb
  obtain ⟨T, hT, hT'⟩ := Det.exists_lineMap b
  have hlin : (hypLines K n).IsLinear (Module.finrank ℝ K : ℝ) b T :=
    { bistochastic := hT
      one_le := by exact_mod_cast hδ
      add_two_le := by
        rw [hcard]
        exact_mod_cast hle
      map_rankOne := fun ξ => hT' (ξ : V K n) _ fun v => lineProj_apply (ξ : V K n) v }
  have hent : (entropy K n : ℝ) =
      (Fintype.card (Fin (Module.finrank ℝ (V K n))) : ℝ) + Module.finrank ℝ K - 2 := by
    rw [hcard, entropy, Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨IsModel.barycentre Det.jacobianBound (homogeneous_hypLines K n) (isVisual_hypMeasure hN)
    (isModel_hyp hL hβ hν hh) hlin hent fun ξ => trace_lineProj (norm_bd ξ), fun g μ _ _ => ?_⟩
  exact cbar_smul g (IsModel.smallAtoms_map (bdEquiv K n) μ)

end GroupApproximation.Taut.Bary
