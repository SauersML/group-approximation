/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Deform.Measurable
public import HyperbolicLatticeCouplings.Taut.Frame.Chart
public import HyperbolicLatticeCouplings.Taut.Minors.LemmaTwo
public import HyperbolicLatticeCouplings.Taut.Model.Volume
public import HyperbolicLatticeCouplings.Taut.Simplex.Estimate
public import HyperbolicLatticeCouplings.Taut.Simplex.Model
public import HyperbolicLatticeCouplings.Taut.Simplex.Return

/-!
# An equivariant map with integrable minors for an integrable coupling

Let `Γ` be a torsion-free cocompact lattice of a hyperbolic space and `Ω` an integrable coupling of
`Γ` with itself. The points `ζ γ = b⁻¹ o`, where `b` takes `γ⁻¹ ω` back to the fundamental domain,
form an equivariant family, and the distances between them are integrable functions of `ω`. So their
centre of mass is an equivariant family of smooth maps of the space whose minors of every order
are integrable (`exists_integrable_family`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

open Deform WordMetric

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ} {Γ : Subgroup (hypGroup K n)} {N : ℕ}

/-! ### Measurability of the centre of mass -/

/-- A map that is continuous on `s` stays measurable after a measurable map into `s`. -/
theorem measurable_comp_of_continuousOn {Ω E F : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {f : E → F} {s : Set E} (hf : ContinuousOn f s) {g : Ω → E}
    (hg : Measurable g) (hgs : ∀ ω, g ω ∈ s) : Measurable fun ω => f (g ω) := by
  refine measurable_of_isOpen fun t ht => ?_
  obtain ⟨u, hu, h⟩ := continuousOn_iff'.1 hf t ht
  have h1 : (fun ω => f (g ω)) ⁻¹' t = g ⁻¹' u := by
    ext ω
    have h2 : g ω ∈ f ⁻¹' t ∩ s ↔ g ω ∈ u ∩ s := by rw [h]
    exact ⟨fun h3 => (h2.1 ⟨h3, hgs ω⟩).1, fun h3 => (h2.2 ⟨h3, hgs ω⟩).1⟩
  rw [h1]
  exact hg hu.measurableSet

/-- The centre of mass depends measurably on the points and the weights. -/
theorem measurable_centre {E F G Δ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Group G] [Group Δ] [Countable Δ] [MeasurableSpace Ω]
    {P : Pairing E F} {A : Motions P G} {j : Δ →* G} (c : CentreMap A j N) {ζ : Ω → Δ → E}
    {y : Ω → E} (hζ : ∀ γ, Measurable fun ω => ζ ω γ) (hy : Measurable y)
    (hζb : ∀ ω γ, ζ ω γ ∈ ball (0 : E) 1) (hyb : ∀ ω, y ω ∈ ball (0 : E) 1) :
    Measurable fun ω => c.S (ζ ω) (y ω) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : SecondCountableTopology E := inferInstance
  have h1 : Measurable fun ω => (ζ ω, y ω) := (measurable_pi_iff.2 hζ).prodMk hy
  have h2 := measurable_comp_of_continuousOn c.continuous h1
    fun ω => mk_mem_prod (hζb ω) (hyb ω)
  exact h2

/-! ### The centre of mass in the chart -/

omit [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K] in
theorem val_mem_ball (x : Hyp K n) : (x : V K n) ∈ ball (0 : V K n) 1 :=
  mem_ball_zero_iff.2 x.norm_lt

/-- The centre of mass of points of hyperbolic space. -/
noncomputable def hypS (c : CentreMap (hypMotions K n) Γ.subtype N) (ζ : Γ → Hyp K n)
    (y : Hyp K n) : Hyp K n :=
  Hyp.mk (c.S (fun γ => ζ γ) y)
    (mem_ball_zero_iff.1 (c.mapsTo _ (fun γ => val_mem_ball (ζ γ)) (val_mem_ball y)))

/-- The same map, read in the chart. -/
noncomputable def chartS (c : CentreMap (hypMotions K n) Γ.subtype N) (ζ : Γ → Hyp K n)
    (y : V K n) : V K n :=
  chart.symm (hypS c ζ (chart y))

variable (c : CentreMap (hypMotions K n) Γ.subtype N)

theorem chart_chartS (ζ : Γ → Hyp K n) (y : V K n) : chart (chartS c ζ y) = hypS c ζ (chart y) :=
  chart.apply_symm_apply _

omit [StarRing K] [IsHypScalar K] in
/-- The inverse of the chart. -/
theorem symm_chart_eq (x : Hyp K n) : chart.symm x = ch (x : V K n) • (x : V K n) := by
  obtain ⟨y, rfl⟩ := chart.surjective x
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : 1 - ‖(chart y : V K n)‖ ^ 2 = (1 + ‖y‖ ^ 2)⁻¹ := by
    rw [val_chart, norm_smul, mul_pow, norm_inv, inv_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0.le]
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ h0.ne'
  have h2 : ch (chart y : V K n) = √(1 + ‖y‖ ^ 2) := by
    rw [ch, h1, Real.sqrt_inv, inv_inv]
  rw [Homeomorph.symm_apply_apply, h2, val_chart, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]

theorem contDiff_chartS (ζ : Γ → Hyp K n) : ContDiff ℝ 1 (chartS c ζ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hζ : ∀ γ, ((ζ γ : Hyp K n) : V K n) ∈ ball (0 : V K n) 1 := fun γ => val_mem_ball (ζ γ)
  have h1 : ContDiffAt ℝ 1 (fun z : V K n => (chart z : V K n)) y :=
    contDiff_val_chart.contDiffAt
  have h2 : ContDiffAt ℝ 1 (c.S fun γ => ζ γ) (chart y : V K n) :=
    ((c.smooth _ hζ).contDiffAt (isOpen_ball.mem_nhds (val_mem_ball _))).of_le
      (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have h3 : ContDiffAt ℝ 1 (fun z : V K n => c.S (fun γ => ζ γ) (chart z : V K n)) y :=
    h2.comp y h1
  have h4 : 0 < 1 - ‖c.S (fun γ => ζ γ) (chart y : V K n)‖ ^ 2 :=
    one_sub_norm_sq_pos (mem_ball_zero_iff.1 (c.mapsTo _ hζ (val_mem_ball _)))
  have h5 : ContDiffAt ℝ 1 (fun z : V K n => ch (c.S (fun γ => ζ γ) (chart z : V K n))) y :=
    ((contDiffAt_const.sub (h3.norm_sq ℝ)).sqrt h4.ne').inv (Real.sqrt_pos.2 h4).ne'
  have h6 : chartS c ζ = fun z : V K n =>
      ch (c.S (fun γ => ζ γ) (chart z : V K n)) • c.S (fun γ => ζ γ) (chart z : V K n) :=
    funext fun z => symm_chart_eq (hypS c ζ (chart z))
  rw [h6]
  exact h5.smul h3

theorem hypS_smul (ζ : Γ → Hyp K n) (g h : Γ) (y : Hyp K n) :
    hypS c (fun γ => h • ζ (g⁻¹ * γ)) (g • y) = h • hypS c ζ y :=
  Hyp.ext (c.equivariant _ (fun γ => val_mem_ball (ζ γ)) g (h : hypGroup K n) _ (val_mem_ball y))

open scoped ChartAction in
theorem chartS_smul (ζ : Γ → Hyp K n) (g h : Γ) (y : V K n) :
    chartS c (fun γ => h • ζ (g⁻¹ * γ)) (g • y) = h • chartS c ζ y := by
  have h1 : chart (g • y) = g • chart y := chart_smul (g : hypGroup K n) y
  apply chart.injective
  have h2 : chart (h • chartS c ζ y) = h • chart (chartS c ζ y) :=
    chart_smul (h : hypGroup K n) _
  rw [h2, chart_chartS, chart_chartS, h1, hypS_smul]

theorem measurable_chartS [MeasurableSpace K] [BorelSpace K] [Countable Γ] {Ω : Type*}
    [MeasurableSpace Ω] {ζ : Ω → Γ → Hyp K n} (hζ : ∀ γ, Measurable fun ω => ζ ω γ) :
    Measurable fun p : Ω × V K n => chartS c (ζ p.1) p.2 := by
  have h1 : ∀ γ, Measurable fun p : Ω × V K n => (ζ p.1 γ : V K n) := fun γ =>
    Hyp.continuous_val.measurable.comp ((hζ γ).comp measurable_fst)
  have h2 : Measurable fun p : Ω × V K n => (chart p.2 : V K n) :=
    (Hyp.continuous_val.comp chart.continuous).measurable.comp measurable_snd
  have h3 : Measurable fun p : Ω × V K n => c.S (fun γ => ζ p.1 γ) (chart p.2 : V K n) :=
    measurable_centre c (ζ := fun (p : Ω × V K n) γ => (ζ p.1 γ : V K n)) h1 h2
      (fun _ _ => val_mem_ball _) fun _ => val_mem_ball _
  have h4 : Measurable fun p : Ω × V K n => hypS c (ζ p.1) (chart p.2) :=
    Hyp.isOpenEmbedding_val.measurableEmbedding.measurable_comp_iff.1 h3
  exact chart.symm.continuous.measurable.comp h4

/-! ### The derivative in the frames -/

theorem differentiable_boost_chart (y : V K n) (g : hypGroup K n) :
    DifferentiableAt ℝ (fun z : V K n => frac g (chart z : V K n)) y :=
  DifferentiableAt.comp (g := frac g) y (differentiableAt_frac g (chart y).norm_lt.le)
    ((contDiff_val_chart (k := 1)).differentiable one_ne_zero y)

open scoped ContDiff in
/-- In the chart the derivative in the frames is the derivative after two motions. -/
theorem frameDeriv_chartS {L : V K n → V K n ≃L[ℝ] V K n}
    (hL : ∀ y, (L y : V K n →L[ℝ] V K n) = frame y) (ζ : Γ → Hyp K n) (y : V K n) :
    frameDeriv L (chartS c ζ) y = centredDeriv (hypMotions K n) (c.S fun γ => ζ γ)
      (boost (chart y))⁻¹ (boost (hypS c ζ (chart y)))⁻¹ := by
  set g := (boost (chart y))⁻¹ with hg
  set k := (boost (hypS c ζ (chart y)))⁻¹ with hk
  have hζ : ∀ γ, ((ζ γ : Hyp K n) : V K n) ∈ ball (0 : V K n) 1 := fun γ => val_mem_ball (ζ γ)
  set T := (hypMotions K n).act k ∘ (c.S fun γ => ζ γ) ∘ (hypMotions K n).act g⁻¹ with hT
  have h0 : frac g (chart y : V K n) = 0 := congrArg Hyp.val (boost_inv_smul (chart y))
  -- the two frames
  have hL1 : (L (chartS c ζ y) : V K n →L[ℝ] V K n) =
      fderiv ℝ (fun z : V K n => frac k (chart z : V K n)) (chartS c ζ y) := by
    rw [hL, frame, chart_chartS]
    rfl
  have hL2 : (L y : V K n →L[ℝ] V K n) =
      fderiv ℝ (fun z : V K n => frac g (chart z : V K n)) y := by
    rw [hL, frame]
    rfl
  -- the map after the two motions
  have hTd : DifferentiableAt ℝ T (frac g (chart y : V K n)) := by
    rw [h0]
    have hb : (hypMotions K n).act g⁻¹ 0 ∈ ball (0 : V K n) 1 :=
      (hypMotions K n).act_mem _ zero_mem_ball'
    have h1 : ContDiffAt ℝ ∞ ((hypMotions K n).act g⁻¹) 0 :=
      (hypMotions K n).contDiffAt_act _ zero_mem_ball'
    have h2 : ContDiffAt ℝ ∞ (c.S fun γ => ζ γ) ((hypMotions K n).act g⁻¹ 0) :=
      (c.smooth _ hζ).contDiffAt (isOpen_ball.mem_nhds hb)
    have h3 : ContDiffAt ℝ ∞ ((hypMotions K n).act k)
        (((c.S fun γ => ζ γ) ∘ (hypMotions K n).act g⁻¹) 0) :=
      (hypMotions K n).contDiffAt_act k (c.mapsTo _ hζ hb)
    exact (h3.comp (0 : V K n) (h2.comp (0 : V K n) h1)).differentiableAt (by simp)
  have hcomp : (fun z : V K n => frac k (chart z : V K n)) ∘ chartS c ζ =
      T ∘ fun z : V K n => frac g (chart z : V K n) := by
    funext z
    have h1 : (hypMotions K n).act g⁻¹ (frac g (chart z : V K n)) = chart z :=
      (hypMotions K n).act_inv_act g (val_mem_ball _)
    rw [Function.comp_apply, Function.comp_apply, hT, Function.comp_apply, Function.comp_apply, h1,
      chart_chartS]
    rfl
  have h1 : (L (chartS c ζ y) : V K n →L[ℝ] V K n).comp (fderiv ℝ (chartS c ζ) y) =
      (fderiv ℝ T 0).comp (L y : V K n →L[ℝ] V K n) := by
    rw [hL1, hL2, ← fderiv_comp y (differentiable_boost_chart _ k)
      ((contDiff_chartS c ζ).differentiable one_ne_zero y), hcomp,
      fderiv_comp y hTd (differentiable_boost_chart y g), h0]
  rw [frameDeriv, h1, ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id, centredDeriv]

/-! ### The volume of a fundamental domain -/

theorem vol_ne_top_of_isCompact {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace B] [FiniteDimensional ℝ E] [BorelSpace E]
    (𝓗 : Space E B) {D : Set E} (hD : IsCompact (closure D)) : 𝓗.vol D ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono subset_closure)
  have h1 : Continuous fun y => ((𝓗.L y : Lin E).det).toNNReal :=
    continuous_real_toNNReal.comp (ContinuousLinearMap.continuous_det.comp 𝓗.L_cont)
  have h2 := setLIntegral_lt_top_of_isCompact (μ := volume) hD.measure_lt_top.ne hD h1
  rw [Space.vol, withDensity_apply _ isClosed_closure.measurableSet]
  exact h2.ne

/-! ### The family of points -/

section Family

variable {Ω : Type*} [MulAction (Γ × Γ) Ω]

/-- The points `b⁻¹ o`, where `b` takes `γ⁻¹ ω` back to `X`. -/
noncomputable def family (i : Bool) (X : Set Ω) (ω : Ω) (γ : Γ) : Hyp K n :=
  (ret (Γ := Γ) i X (onSides i γ⁻¹ 1 • ω))⁻¹ • (0 : Hyp K n)

/-- The distances of the points are bounded by word lengths. -/
theorem exists_logCosh_family_le {S : Finset Γ} (hS : IsSymmetricGeneratingSet (S : Set Γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Bool) (X : Set Ω) (ω : Ω) (γ γ' : Γ),
      (hypPairing K n).logCosh (family (K := K) i X ω γ : V K n) (family (K := K) i X ω γ') ≤
        C * (wordNorm (S : Set Γ) (ret i X (onSides i γ⁻¹ 1 • ω)) +
          wordNorm (S : Set Γ) (ret i X (onSides i γ'⁻¹ 1 • ω))) := by
  haveI : IsIsometricSMul Γ (Hyp K n) := ⟨fun g => isometry_smul (Hyp K n) (g : hypGroup K n)⟩
  obtain ⟨C, hC, h⟩ := exists_dist_smul_le hS (0 : Hyp K n)
  refine ⟨C, hC, fun i X ω γ γ' => (logCosh_le_dist _ _).trans ?_⟩
  have h1 := h (ret (Γ := Γ) i X (onSides i γ⁻¹ 1 • ω))⁻¹
  have h2 := h (ret (Γ := Γ) i X (onSides i γ'⁻¹ 1 • ω))⁻¹
  rw [wordNorm_inv hS] at h1 h2
  rw [mul_add]
  exact (dist_triangle_right _ _ (0 : Hyp K n)).trans (add_le_add h1 h2)

variable [MeasurableSpace Ω] {m : Measure Ω} {i : Bool} {X : Set Ω}

theorem measurable_family [Countable Γ] (hc : IsCoupling Γ Γ m) (hX : MeasurableSet X) (γ : Γ) :
    Measurable fun ω => family (K := K) i X ω γ := by
  letI : MeasurableSpace Γ := ⊤
  have h1 : Measurable fun b : Γ => b⁻¹ • (0 : Hyp K n) := measurable_from_top
  have h2 : Measurable (ret (Γ := Γ) i X) := measurable_ret hc.measurable_smul hX
  have h3 : Measurable fun ω : Ω => onSides i γ⁻¹ 1 • ω := hc.measurable_smul _
  exact h1.comp (h2.comp h3)

theorem ae_family_smul [Countable Γ] (hc : IsCoupling Γ Γ m) (hX : IsSideDomain (Γ := Γ) m i X)
    (γ : Γ × Γ) : ∀ᵐ ω ∂m, family (K := K) i X (γ • ω) =
      fun δ => side (!i) γ • family (K := K) i X ω ((side i γ)⁻¹ * δ) := by
  filter_upwards [ae_ret_smul hc hX γ] with ω hω
  funext δ
  change (ret (Γ := Γ) i X (onSides i δ⁻¹ 1 • γ • ω))⁻¹ • (0 : Hyp K n) = side (!i) γ •
    (ret (Γ := Γ) i X (onSides i ((side i γ)⁻¹ * δ)⁻¹ 1 • ω))⁻¹ • (0 : Hyp K n)
  rw [hω δ, mul_inv_rev, inv_inv, mul_smul]

end Family

open scoped ChartAction in
/-- **Lemma 5.** For each side `i` of an integrable coupling of a torsion-free cocompact lattice
with itself, and each measurable `D` with compact closure, there are a fundamental domain `X` in `Ω`
and a measurable family of continuously differentiable maps `S ω` of hyperbolic space, equivariant
from side `i` to the other side, whose minors of every order are integrable over `X × D`. Here the
space is read in the chart, with any `Space` whose frame is `frame`. -/
theorem exists_integrable_family [MeasurableSpace K] [BorelSpace K]
    (𝓗 : Space (V K n) (Bdry K n)) (hL : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y)
    (hΓ : IsUniformLattice Γ) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    {m : Measure Ω} (hc : IsCoupling Γ Γ m) (hint : IsIntegrable Γ Γ m) (i : Bool)
    {D : Set (V K n)} (hDm : MeasurableSet D) (hDc : IsCompact (closure D)) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → V K n → V K n,
      (Measurable fun p : Ω × V K n => S p.1 p.2) ∧ (∀ ω, ContDiff ℝ 1 (S ω)) ∧
      Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ j ≤ Module.finrank ℝ (V K n),
        Integrable (fun p : Ω × V K n => minorNorm j (frameDeriv 𝓗.L (S p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
  obtain ⟨S₀, X, hS₀, hX, hfin⟩ := exists_domain hint i
  haveI : Countable Γ := countable_of_generating hS₀
  haveI : SigmaFinite m := hc.sigmaFinite
  obtain ⟨c⟩ := nonempty_centreMap (lemmaTwoForDerivatives (V K n) (V K n))
    (isCocompactLattice_of_isUniformLattice hΓ) (Module.finrank ℝ (V K n))
  have hmeas : Measurable fun p : Ω × V K n => chartS c (family i X p.1) p.2 :=
    measurable_chartS c fun γ => measurable_family hc hX.measurableSet γ
  have hsmooth : ∀ ω, ContDiff ℝ 1 (chartS c (family i X ω)) := fun ω => contDiff_chartS c _
  refine ⟨X, hX, fun ω => chartS c (family i X ω), hmeas, hsmooth, ?_, fun j hj => ?_⟩
  · intro γ
    filter_upwards [ae_family_smul (K := K) hc hX γ] with ω hω y
    rw [hω]
    exact chartS_smul c _ _ _ y
  -- the points of `D` stay away from the boundary of the ball
  obtain ⟨r, hr, hDr⟩ : ∃ r < 1, ∀ y ∈ D, ‖(chart y : V K n)‖ ≤ r := by
    rcases (closure D).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun y hy => absurd (subset_closure hy) (h ▸ notMem_empty y)⟩
    · obtain ⟨y₀, -, hy₀⟩ := hDc.exists_isMaxOn h
        (f := fun y : V K n => ‖(chart y : V K n)‖)
        (Hyp.continuous_val.comp chart.continuous).norm.continuousOn
      exact ⟨_, (chart y₀).norm_lt, fun y hy =>
        isMaxOn_iff.1 hy₀ y (subset_closure hy)⟩
  obtain ⟨E, C, hC, hE⟩ := c.minors r hr
  obtain ⟨C₁, hC₁, hw⟩ := exists_logCosh_family_le (K := K) (Ω := Ω) hS₀
  -- the function of `ω` that bounds the minors
  set w : Γ → Ω → ℝ := fun γ ω =>
    (wordNorm (S₀ : Set Γ) (ret i X (onSides i γ⁻¹ 1 • ω)) : ℝ) with hwdef
  set B : Ω → ℝ := fun ω => 1 + C * (1 + ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ ω + w γ' ω)) with hB
  haveI : IsFiniteMeasure (m.restrict X) := isFiniteMeasure_restrict.2 hX.measure_ne_top
  haveI : IsFiniteMeasure (𝓗.vol.restrict D) :=
    isFiniteMeasure_restrict.2 (vol_ne_top_of_isCompact 𝓗 hDc)
  haveI : SFinite 𝓗.vol := by
    rw [Space.vol]
    infer_instance
  have hwi : ∀ γ, Integrable (w γ) (m.restrict X) := fun γ => integrable_ret hc hX (hfin γ⁻¹)
  have hs : Integrable (fun ω => ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ ω + w γ' ω)) (m.restrict X) :=
    integrable_finsetSum E fun γ _ => integrable_finsetSum E fun γ' _ =>
      ((hwi γ).add (hwi γ')).const_mul C₁
  have hBi : Integrable B (m.restrict X) :=
    (integrable_const (1 : ℝ)).add (((integrable_const (1 : ℝ)).add hs).const_mul C)
  have hBi' : Integrable (fun p : Ω × V K n => B p.1) ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
    rw [← Measure.prod_restrict]
    exact hBi.comp_fst _
  have hw0 : ∀ γ ω, 0 ≤ w γ ω := fun γ ω => Nat.cast_nonneg _
  refine hBi'.mono' ?_ ?_
  · exact ((continuous_minorNorm j).measurable.comp (measurable_frameDeriv 𝓗.L_cont hmeas
      fun ω => (hsmooth ω).differentiable one_ne_zero)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (hX.measurableSet.prod hDm)] with p hp
    rw [Real.norm_of_nonneg (minorNorm_nonneg _ _)]
    have hsum : 0 ≤ ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ p.1 + w γ' p.1) := Finset.sum_nonneg fun γ _ =>
      Finset.sum_nonneg fun γ' _ => mul_nonneg hC₁ (add_nonneg (hw0 γ _) (hw0 γ' _))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [minorNorm_zero_left]
      exact le_add_of_nonneg_right (mul_nonneg hC (by linarith))
    · rw [frameDeriv_chartS c hL]
      have h1 := hE (fun γ => (family (K := K) i X p.1 γ : V K n)) (fun γ => val_mem_ball _)
        (chart p.2 : V K n) (hDr _ hp.2) (boost (chart p.2))⁻¹
        (boost (hypS c (family i X p.1) (chart p.2)))⁻¹
        (congrArg Hyp.val (boost_inv_smul (chart p.2)))
        (congrArg Hyp.val (boost_inv_smul (hypS c (family i X p.1) (chart p.2)))) j hj0 hj
      refine h1.trans ?_
      have h2 : ∑ γ ∈ E, ∑ γ' ∈ E, (hypPairing K n).logCosh
          (family (K := K) i X p.1 γ : V K n) (family (K := K) i X p.1 γ') ≤
          ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ p.1 + w γ' p.1) :=
        Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun γ' _ => hw i X p.1 γ γ'
      have h3 := mul_le_mul_of_nonneg_left h2 hC
      simp only [hB]
      linarith

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
