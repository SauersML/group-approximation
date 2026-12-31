/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Density.Stokes
public import RankOneMERigidity.Density.Unfold
public import RankOneMERigidity.Taut.Deform.Theorem

/-!
# A nonzero degree from dense pullbacks

`degree_ne_zero`: let `F ω` be an equivariant family of `C¹` maps with bounded Jacobians and bounded
minors of the middle order, with degree `d`. Suppose that two closed middle degree forms `a`, `b`
with `∫ a ∧ b ≠ 0` are limits in `L²` of sums of pullbacks `f(ω) F_ω^* c` and of exact forms with
compact support (`Approx`). Then `d ≠ 0`.

If `d = 0` then, unfolding the sum over the group, the pullbacks pair to zero with each other. Exact
forms pair to zero with closed forms. So `a` and `b` pair to zero.

No von Neumann algebra, Hodge theory or cohomology is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Filter Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace RankOneMERigidity.Lib.Forms

open Lib.Taut.Deform Lib.Taut

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : Type*} [MeasurableSpace B] {k : ℕ}

/-- The components of a form in the orthonormal frames. Its norm is the hyperbolic norm. -/
noncomputable def normz (𝓗 : Space V B) (c : V → Form V k) (y : V) : Form V k :=
  (c y).compContinuousLinearMap ((𝓗.L y).symm : V →L[ℝ] V)

/-- The pullback of a form by a map. -/
noncomputable def pull (F : V → V) (c : V → Form V k) (y : V) : Form V k :=
  (c (F y)).compContinuousLinearMap (fderiv ℝ F y)

theorem continuous_compForm : Continuous fun p : Form V k × (V →L[ℝ] V) =>
    p.1.compContinuousLinearMap p.2 :=
  (contDiff_compForm (E := V) (k := k) (n := 0)).continuous

theorem continuous_normz (𝓗 : Space V B) {c : V → Form V k} (hc : Continuous c) :
    Continuous (normz 𝓗 c) :=
  continuous_compForm.comp (hc.prodMk (continuous_symm 𝓗.L_cont))

theorem normz_pull (𝓗 : Space V B) (F : V → V) (c : V → Form V k) (y : V) :
    normz 𝓗 (pull F c) y =
      (normz 𝓗 c (F y)).compContinuousLinearMap (frameDeriv 𝓗.L F y) := by
  ext v
  change c (F y) (fun i => fderiv ℝ F y ((𝓗.L y).symm (v i))) =
    c (F y) (fun i => (𝓗.L (F y)).symm (𝓗.L (F y) (fderiv ℝ F y ((𝓗.L y).symm (v i)))))
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- A complex valued form, pulled back, is bounded by twice the norm of the minors. -/
theorem norm_comp_le (A : V →L[ℝ] V) (w₀ : Form V k) :
    ‖w₀.compContinuousLinearMap A‖ ≤ 2 * minorNorm k A * ‖w₀‖ := by
  have hm : 0 ≤ minorNorm k A := by
    unfold minorNorm
    exact norm_nonneg _
  have h : ∀ φ : ℂ →L[ℝ] ℝ, (∀ z : ℂ, ‖(φ z : ℝ)‖ ≤ ‖z‖) → ∀ x : Fin k → V,
      ‖(φ (w₀ fun i => A (x i)) : ℝ)‖ ≤ minorNorm k A * ‖w₀‖ * ∏ i, ‖x i‖ := by
    intro φ hφ x
    have h1 : ‖φ.compContinuousAlternatingMap w₀‖ ≤ ‖w₀‖ := by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      exact (hφ _).trans (w₀.le_opNorm y)
    have h2 := (norm_pullback_le k A (φ.compContinuousAlternatingMap w₀)).trans
      (mul_le_mul_of_nonneg_left h1 hm)
    exact ((φ.compContinuousAlternatingMap w₀).compContinuousLinearMap A).le_of_opNorm_le h2 x
  have h0 : 0 ≤ 2 * minorNorm k A * ‖w₀‖ :=
    mul_nonneg (mul_nonneg zero_le_two hm) (norm_nonneg _)
  refine ContinuousAlternatingMap.opNorm_le_bound _ h0 fun x => ?_
  have h1 := h Complex.reCLM (fun z => by
    rw [Complex.reCLM_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm z) x
  have h2 := h Complex.imCLM (fun z => by
    rw [Complex.imCLM_apply, Real.norm_eq_abs]; exact Complex.abs_im_le_norm z) x
  rw [Real.norm_eq_abs] at h1 h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- The admissible forms to pull back: smooth, closed, with bounded Poincaré series. -/
structure TestForm (𝓗 : Space V B) (Γ : Type*) [Group Γ] [MulAction Γ V]
    (c : V → Form V k) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c
  closed : ∀ y, extDeriv c y = 0
  bounded : ∃ C : ℝ≥0, ∀ z, ∑' g : Γ, ‖normz 𝓗 c (g • z)‖ₑ ^ 2 ≤ C

variable (𝓗 : Space V B) {Γ : Type*} [Group Γ] [MulAction Γ V] {Ω : Type*}
  [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] {m : ℕ}

/-- `a` is a limit of sums of pullbacks and exact forms, in `L²` over `Ω × V` with the measure
`ρ`. The coefficients are invariant under the factor that acts trivially on the target. -/
def Approx (i : Bool) (F : Ω → V → V) (ρ : Measure (Ω × V)) (a : V → Form V (m + 1)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ (r : ℕ) (f : Fin r → Ω → ℝ) (c : Fin r → V → Form V (m + 1))
    (η : Ω → V → Form V m),
    (∀ t, Measurable (f t)) ∧ (∀ t, ∃ C : ℝ, ∀ w₀, |f t w₀| ≤ C) ∧
    (∀ t, ∀ γ : Γ × Γ, side (!i) γ = 1 → ∀ w₀, f t (γ • w₀) = f t w₀) ∧
    (∀ t, TestForm 𝓗 Γ (c t)) ∧
    (∀ w₀, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η w₀)) ∧ (∀ w₀, HasCompactSupport (η w₀)) ∧
    AEStronglyMeasurable (fun p : Ω × V => normz 𝓗 (extDeriv (η p.1)) p.2) ρ ∧
    eLpNorm (fun p : Ω × V => normz 𝓗 a p.2 -
      ∑ t, f t p.1 • normz 𝓗 (pull (F p.1) (c t)) p.2 -
      normz 𝓗 (extDeriv (η p.1)) p.2) 2 ρ < ε

/-- The factor of `Γ × Γ` on the side `i`. -/
def inSide : Bool → Γ →* Γ × Γ
  | true => MonoidHom.inl Γ Γ
  | false => MonoidHom.inr Γ Γ

theorem side_inSide (i : Bool) (g : Γ) : side i (inSide i g) = g := by cases i <;> rfl

theorem side_not_inSide (i : Bool) (g : Γ) : side (!i) (inSide i g) = 1 := by cases i <;> rfl

theorem side_inSide_not (i : Bool) (g : Γ) : side i (inSide (!i) g) = 1 := by cases i <;> rfl

theorem side_not_inSide_not (i : Bool) (g : Γ) : side (!i) (inSide (!i) g) = g := by
  cases i <;> rfl

theorem inSide_of_side (i : Bool) {γ : Γ × Γ} (h : side (!i) γ = 1) : γ = inSide i (side i γ) := by
  obtain ⟨a, b⟩ := γ
  cases i
  · change a = 1 at h
    rw [h]
    rfl
  · change b = 1 at h
    rw [h]
    rfl

theorem inSide_mul_comm (i : Bool) (g : Γ) (γ : Γ × Γ) :
    inSide (!i) g * γ = inSide i (side i γ) * inSide (!i) (g * side (!i) γ) := by
  obtain ⟨a, b⟩ := γ
  cases i
  · change (g, 1) * (a, b) = (1, b) * (g * a, 1)
    simp [Prod.ext_iff]
  · change (1, g) * (a, b) = (a, 1) * (1, g * b)
    simp [Prod.ext_iff]

/-- Almost every orbit of the factor on the side `i` meets `X` exactly once. -/
theorem existsUnique_inSide {μ : Measure Ω} {i : Bool} {X : Set Ω}
    (h : ∀ᵐ w₀ ∂μ, ∃! γ : Γ × Γ, side (!i) γ = 1 ∧ γ • w₀ ∈ X) :
    ∀ᵐ w₀ ∂μ, ∃! g : Γ, inSide i g • w₀ ∈ X := by
  filter_upwards [h] with w₀ hw₀
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := hw₀
  refine ⟨side i γ, ?_, fun g hg => ?_⟩
  · change inSide i (side i γ) • w₀ ∈ X
    rw [← inSide_of_side i h1]
    exact h2
  · have h4 := h3 (inSide i g) ⟨side_not_inSide i g, hg⟩
    rw [← h4, side_inSide]

/-- Precomposing with a motion does not change the Jacobian. -/
theorem det_comp_motion (𝓗 : Space V B) {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hsm : ∀ g : Γ, ContDiff ℝ 1 fun y : V => g • y)
    (hdet : ∀ (g : Γ) y, (frameDeriv 𝓗.L (fun y => g • y) y).det = 1) {G : V → V}
    (hG : ContDiff ℝ 1 G) (g : Γ) (y : V) :
    (frameDeriv 𝓗.L (fun z => G (g • z)) y).det = (frameDeriv 𝓗.L G (g • y)).det := by
  have h1 : frameDeriv 𝓗.L (fun z => G (g • z)) y =
      (frameDeriv 𝓗.L G (g • y)).comp (frameDeriv 𝓗.L (fun y => g • y) y) := by
    have h2 : fderiv ℝ (fun z => G (g • z)) y =
        (fderiv ℝ G (g • y)).comp (fderiv ℝ (fun y : V => g • y) y) :=
      fderiv_comp y (hG.differentiable one_ne_zero _) ((hsm g).differentiable one_ne_zero _)
    ext v
    simp only [frameDeriv, h2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [h1]
  change LinearMap.det ((frameDeriv 𝓗.L G (g • y) : V →ₗ[ℝ] V) ∘ₗ
    (frameDeriv 𝓗.L (fun y => g • y) y : V →ₗ[ℝ] V)) = _
  rw [LinearMap.det_comp]
  have h3 := hdet g y
  change LinearMap.det (frameDeriv 𝓗.L (fun y => g • y) y : V →ₗ[ℝ] V) = 1 at h3
  rw [h3, mul_one]
  try rfl

theorem integral_mul_norm_le_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ρ : Measure α} {x y : α → E} (hx : MemLp x 2 ρ) (hy : MemLp y 2 ρ) :
    ∫ p, ‖x p‖ * ‖y p‖ ∂ρ ≤ (eLpNorm x 2 ρ).toReal * (eLpNorm y 2 ρ).toReal := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ρ) (f := x) (g := y) Real.HolderConjugate.two_two
    (h2 ▸ hx) (h2 ▸ hy)
  have h3 : ∀ z : α → E, MemLp z 2 ρ →
      (eLpNorm z 2 ρ).toReal = (∫ p, ‖z p‖ ^ (2 : ℝ) ∂ρ) ^ (1 / (2 : ℝ)) := by
    intro z hz
    rw [hz.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), one_div]
    rfl
  rw [h3 x hx, h3 y hy]
  exact h

variable [Countable Γ] {μ : Measure Ω} [SFinite μ]

set_option maxHeartbeats 2000000 in
/-- **A nonzero degree from dense pullbacks.** -/
theorem degree_ne_zero (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ V)
    (hsm : ∀ g : Γ, ContDiff ℝ 1 fun y : V => g • y)
    (hdet : ∀ (g : Γ) y, (frameDeriv 𝓗.L (fun y => g • y) y).det = 1)
    (hv : ∀ g : Γ, MeasurePreserving (fun y : V => g • y) 𝓗.vol 𝓗.vol)
    (hms : ∀ γ : Γ × Γ, MeasurePreserving (fun w₀ : Ω => γ • w₀) μ μ) (hμ : μ ≠ 0)
    {X : Bool → Set Ω} (hXm : ∀ i, MeasurableSet (X i)) (hXf : ∀ i, μ (X i) ≠ ∞)
    (hX : ∀ i, ∀ᵐ w₀ ∂μ, ∃! γ : Γ × Γ, side i γ = 1 ∧ γ • w₀ ∈ X i)
    {D : Set V} (hDm : MeasurableSet D) (hDf : 𝓗.vol D ≠ ∞) (hD : ∀ y : V, ∃! g : Γ, g • y ∈ D)
    (i : Bool) {F : Ω → V → V} (hFm : Measurable fun p : Ω × V => F p.1 p.2)
    (hFc : ∀ w₀, ContDiff ℝ 1 (F w₀)) (hFe : Equivariant (Γ := Γ) μ i (!i) F)
    (hJ : ∀ w₀ y, ‖(frameDeriv 𝓗.L (F w₀) y).det‖ ≤ 1) {Λ : ℝ}
    (hΛ : ∀ w₀ y, minorNorm (m + 1) (frameDeriv 𝓗.L (F w₀) y) ≤ Λ)
    {a b : V → Form V (m + 1)} (ha : Continuous a) (hb : Continuous b)
    (haL : MemLp (normz 𝓗 a) 2 𝓗.vol) (hbL : MemLp (normz 𝓗 b) 2 𝓗.vol)
    (hab : ∫ y, pair e (a y) (b y) ≠ 0)
    (hA : Approx (Γ := Γ) 𝓗 i F ((μ.restrict (X (!i))).prod 𝓗.vol) a)
    (hB : Approx (Γ := Γ) 𝓗 i F ((μ.restrict (X (!i))).prod 𝓗.vol) b)
    {d : ℤ} (hd : HasDegree ((μ.prod 𝓗.vol).restrict (X i ×ˢ D))
      ((μ.prod 𝓗.vol).restrict (X (!i) ×ˢ D)) (Invariant (Γ := Γ) μ (!i))
      (fun p => (frameDeriv 𝓗.L (F p.1) p.2).det) F d) : d ≠ 0 := by
  classical
  intro hd0
  haveI : Nonempty Γ := ⟨1⟩
  set ρ : Measure (Ω × V) := (μ.restrict (X (!i))).prod 𝓗.vol with hρ
  haveI : IsFiniteMeasure (μ.restrict (X (!i))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hXf _).lt_top⟩
  obtain ⟨CW, hCW0, hCW⟩ := norm_pair_le e
  have hsmul : ∀ g : Γ, Measurable fun y : V => g • y := fun g => (hsm g).continuous.measurable
  have hmsm : ∀ γ : Γ × Γ, Measurable fun w₀ : Ω => γ • w₀ := fun γ => (hms γ).measurable
  -- the Jacobian
  set J : Ω × V → ℝ := fun p => (frameDeriv 𝓗.L (F p.1) p.2).det with hJdef
  have hdF : Measurable fun p : Ω × V => frameDeriv 𝓗.L (F p.1) p.2 :=
    measurable_frameDeriv (Q := F) 𝓗.L_cont hFm fun w₀ => (hFc w₀).differentiable one_ne_zero
  have hJm : Measurable J := ContinuousLinearMap.continuous_det.measurable.comp hdF
  -- the determinant after composing with a motion
  have hcomp : ∀ (g : Γ) (G : V → V), Differentiable ℝ G → ∀ y,
      (frameDeriv 𝓗.L (fun y => g • G y) y).det = (frameDeriv 𝓗.L G y).det := by
    intro g G hG y
    have h1 : frameDeriv 𝓗.L (fun y => g • G y) y =
        (frameDeriv 𝓗.L (fun y => g • y) (G y)).comp (frameDeriv 𝓗.L G y) := by
      have h2 : fderiv ℝ (fun y => g • G y) y =
          (fderiv ℝ (fun y : V => g • y) (G y)).comp (fderiv ℝ G y) :=
        fderiv_comp y ((hsm g).differentiable one_ne_zero _) (hG y)
      ext v
      simp only [frameDeriv, h2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [h1]
    change LinearMap.det (((frameDeriv 𝓗.L (fun y => g • y) (G y)) : V →ₗ[ℝ] V) ∘ₗ
      (frameDeriv 𝓗.L G y : V →ₗ[ℝ] V)) = _
    rw [LinearMap.det_comp]
    have h3 := hdet g (G y)
    change LinearMap.det (frameDeriv 𝓗.L (fun y => g • y) (G y) : V →ₗ[ℝ] V) = 1 at h3
    rw [h3, one_mul]
    try rfl
  -- the pulled back terms
  set T : (Ω → ℝ) → (V → Form V (m + 1)) → Ω × V → Form V (m + 1) :=
    fun f c p => f p.1 • normz 𝓗 (pull (F p.1) c) p.2 with hT
  have Tm : ∀ (f : Ω → ℝ) (c : V → Form V (m + 1)), Measurable f → Continuous c →
      StronglyMeasurable (T f c) := by
    intro f c hf hc
    have h1 : StronglyMeasurable fun p : Ω × V => normz 𝓗 c (F p.1 p.2) :=
      (continuous_normz 𝓗 hc).stronglyMeasurable.comp_measurable hFm
    have h2 : StronglyMeasurable fun p : Ω × V => normz 𝓗 (pull (F p.1) c) p.2 := by
      simp only [normz_pull]
      exact continuous_compForm.comp_stronglyMeasurable (h1.prodMk hdF.stronglyMeasurable)
    exact ((hf.comp measurable_fst).stronglyMeasurable).smul h2
  -- the domains for the diagonal action of the factor on the side `i`
  letI actΩ : MulAction Γ Ω := MulAction.compHom Ω (inSide (Γ := Γ) i)
  haveI : MeasurableConstSMul Γ Ω := ⟨fun g => hmsm (inSide i g)⟩
  have hP : ∀ g : Γ, MeasurePreserving (fun p : Ω × V => g • p) (μ.prod 𝓗.vol) (μ.prod 𝓗.vol) :=
    fun g => (hms (inSide i g)).prod (hv g)
  haveI : MeasurableConstSMul Γ (Ω × V) := ⟨fun g => (hP g).measurable⟩
  haveI : SMulInvariantMeasure Γ (Ω × V) (μ.prod 𝓗.vol) :=
    ⟨fun g s hs => (hP g).measure_preimage hs.nullMeasurableSet⟩
  have hXi : ∀ᵐ w₀ ∂μ, ∃! g : Γ, inSide i g • w₀ ∈ X (!i) :=
    existsUnique_inSide (hX (!i))
  have S : IsFundamentalDomain Γ (X (!i) ×ˢ (Set.univ : Set V)) (μ.prod 𝓗.vol) := by
    refine isFundamentalDomain_of_existsUnique ((hXm _).prod MeasurableSet.univ) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hXi] with p hp
    refine (existsUnique_congr fun g => ?_).1 hp
    exact ⟨fun h => ⟨h, Set.mem_univ _⟩, fun h => h.1⟩
  have U : IsFundamentalDomain Γ ((Set.univ : Set Ω) ×ˢ D) (μ.prod 𝓗.vol) := by
    refine isFundamentalDomain_of_existsUnique (MeasurableSet.univ.prod hDm) (ae_of_all _ fun p => ?_)
    refine (existsUnique_congr fun g => ?_).1 (hD p.2)
    exact ⟨fun h => ⟨Set.mem_univ _, h⟩, fun h => h.2⟩
  have hρ1 : ρ = (μ.prod 𝓗.vol).restrict (X (!i) ×ˢ Set.univ) := by
    rw [hρ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρ2 : μ.prod (𝓗.vol.restrict D) = (μ.prod 𝓗.vol).restrict (Set.univ ×ˢ D) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  -- equivariance on the two factors
  have hFi : ∀ g : Γ, ∀ᵐ p ∂μ.prod 𝓗.vol, F (inSide i g • p.1) (g • p.2) = F p.1 p.2 := by
    intro g
    have h1 : ∀ᵐ x ∂μ, ∀ y, F (inSide i g • x) (g • y) = F x y := by
      filter_upwards [hFe (inSide i g)] with x h y
      have h2 := h y
      rwa [side_inSide, side_not_inSide, one_smul] at h2
    exact (Measure.quasiMeasurePreserving_fst.ae h1).mono fun p h => h p.2
  have hFj : ∀ g : Γ, ∀ᵐ w₀ ∂μ, ∀ y, F (inSide (!i) g • w₀) y = g • F w₀ y := by
    intro g
    filter_upwards [hFe (inSide (!i) g)] with w₀ h y
    have h1 := h y
    rwa [side_inSide_not, side_not_inSide_not, one_smul] at h1
  have hJj : ∀ g : Γ, ∀ᵐ w₀ ∂μ, ∀ y, J (inSide (!i) g • w₀, y) = J (w₀, y) := by
    intro g
    filter_upwards [hFj g] with w₀ h y
    have h1 : F (inSide (!i) g • w₀) = fun y => g • F w₀ y := funext h
    simp only [hJdef, h1]
    exact hcomp g (F w₀) ((hFc w₀).differentiable one_ne_zero) y
  have hJi : ∀ g : Γ, ∀ᵐ p ∂μ.prod 𝓗.vol, J (inSide i g • p.1, g • p.2) = J p := by
    intro g
    refine Measure.quasiMeasurePreserving_fst.ae (hFe (inSide i g)) |>.mono fun p h => ?_
    have h1 : (fun z => F (inSide i g • p.1) (g • z)) = F p.1 := by
      funext z
      have h2 := h z
      rwa [side_inSide, side_not_inSide, one_smul] at h2
    refine (det_comp_motion 𝓗 hsm hdet (hFc (inSide i g • p.1)) g p.2).symm.trans ?_
    rw [h1]
  -- the pulled back terms are in `L²`, and they pair to zero with each other
  have half : ∀ (c : V → Form V (m + 1)), TestForm 𝓗 Γ c →
      ∫⁻ p, ‖normz 𝓗 c (F p.1 p.2)‖ₑ ^ 2 ∂ρ ≠ ∞ := by
    intro c hc
    obtain ⟨C, hC⟩ := hc.bounded
    set h : Ω × V → ℝ≥0∞ := fun p => ‖normz 𝓗 c (F p.1 p.2)‖ₑ ^ 2 with hh
    have hm : Measurable h := (((continuous_normz 𝓗 hc.smooth.continuous).stronglyMeasurable
      |>.comp_measurable hFm).enorm).pow_const 2
    have h1 : ∫⁻ p, h p ∂ρ = ∫⁻ p, h p ∂μ.prod (𝓗.vol.restrict D) := by
      rw [hρ1, hρ2]
      refine setLIntegral_eq_of_ae_invariant (G := Γ) S U fun g => ?_
      filter_upwards [hFi g] with p hp
      change ‖normz 𝓗 c (F (inSide i g • p.1) (g • p.2))‖ₑ ^ 2 = _
      rw [hp]
    letI actΩ' : MulAction Γ Ω := MulAction.compHom Ω (inSide (Γ := Γ) (!i))
    haveI : MeasurableConstSMul Γ Ω := ⟨fun g => hmsm (inSide (!i) g)⟩
    haveI : SMulInvariantMeasure Γ Ω μ :=
      ⟨fun g s hs => (hms (inSide (!i) g)).measure_preimage hs.nullMeasurableSet⟩
    have W : IsFundamentalDomain Γ (X i) μ := by
      refine isFundamentalDomain_of_existsUnique (hXm _) (existsUnique_inSide (i := !i) ?_)
      simpa only [Bool.not_not] using hX i
    have h2 : ∫⁻ p, h p ∂μ.prod (𝓗.vol.restrict D) =
        ∑' g : Γ, ∫⁻ w₀ in X i, ∫⁻ y in D, h (inSide (!i) g • w₀, y) ∂𝓗.vol ∂μ := by
      rw [lintegral_prod _ hm.aemeasurable, W.lintegral_eq_tsum']
      exact (Equiv.inv Γ).tsum_eq fun g => ∫⁻ x in X i, ∫⁻ y in D,
        h (inSide (!i) g • x, y) ∂𝓗.vol ∂μ
    have h3 : ∀ g : Γ, ∫⁻ w₀ in X i, ∫⁻ y in D, h (inSide (!i) g • w₀, y) ∂𝓗.vol ∂μ =
        ∫⁻ p in X i ×ˢ D, ‖normz 𝓗 c (g • F p.1 p.2)‖ₑ ^ 2 ∂μ.prod 𝓗.vol := by
      intro g
      have hm' : Measurable fun p : Ω × V => ‖normz 𝓗 c (g • F p.1 p.2)‖ₑ ^ 2 :=
        (((continuous_normz 𝓗 hc.smooth.continuous).stronglyMeasurable
          |>.comp_measurable ((hsmul g).comp hFm)).enorm).pow_const 2
      rw [← Measure.prod_restrict, lintegral_prod _ hm'.aemeasurable]
      refine lintegral_congr_ae (ae_restrict_of_ae ((hFj g).mono fun w₀ hw₀ => ?_))
      refine lintegral_congr fun y => ?_
      simp only [hh, hw₀ y]
    have hm' : ∀ g : Γ, Measurable fun p : Ω × V => ‖normz 𝓗 c (g • F p.1 p.2)‖ₑ ^ 2 :=
      fun g => (((continuous_normz 𝓗 hc.smooth.continuous).stronglyMeasurable
        |>.comp_measurable ((hsmul g).comp hFm)).enorm).pow_const 2
    rw [h1, h2, tsum_congr h3, ← lintegral_tsum fun g => (hm' g).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p => hC (F p.1 p.2))
    rw [setLIntegral_const, Measure.prod_prod]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (hXf i) hDf)
  have TL : ∀ (f : Ω → ℝ) (c : V → Form V (m + 1)), Measurable f → (∃ C, ∀ w₀, |f w₀| ≤ C) →
      TestForm 𝓗 Γ c → MemLp (T f c) 2 ρ := by
    intro f c hf ⟨C, hC⟩ hc
    have h1 : MemLp (fun p : Ω × V => normz 𝓗 c (F p.1 p.2)) 2 ρ := by
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        ((continuous_normz 𝓗 hc.smooth.continuous).stronglyMeasurable
          |>.comp_measurable hFm).aestronglyMeasurable]
      have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simp only [h2, ENNReal.rpow_natCast]
      exact (half c hc).lt_top
    refine h1.of_le_mul (c := C * (2 * Λ)) (Tm f c hf hc.smooth.continuous).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC p.1)
    have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ p.1 p.2)
    simp only [hT, normz_pull, norm_smul, Real.norm_eq_abs]
    rw [mul_assoc]
    refine mul_le_mul (hC p.1) ((norm_comp_le _ _).trans ?_) (norm_nonneg _) hC0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ p.1 p.2) zero_le_two)
      (norm_nonneg _)
  -- integrability of pairings
  have PI : ∀ x y : Ω × V → Form V (m + 1), MemLp x 2 ρ → MemLp y 2 ρ →
      Integrable (fun p => pair e (x p) (y p)) ρ := by
    intro x y hx hy
    have hc : Continuous fun p : Form V (m + 1) × Form V (m + 1) => pair e p.1 p.2 := by
      unfold pair
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (((ContinuousAlternatingMap.apply ℝ V ℂ _).continuous.comp continuous_fst).mul
          ((ContinuousAlternatingMap.apply ℝ V ℂ _).continuous.comp continuous_snd))
    refine Integrable.mono' ((hx.norm.integrable_mul hy.norm).const_mul CW)
      (hc.comp_aestronglyMeasurable₂ hx.aestronglyMeasurable hy.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    exact hCW _ _
  have TT : ∀ (f f' : Ω → ℝ) (c c' : V → Form V (m + 1)), Measurable f → Measurable f' →
      (∃ C, ∀ w₀, |f w₀| ≤ C) → (∃ C, ∀ w₀, |f' w₀| ≤ C) →
      (∀ γ : Γ × Γ, side (!i) γ = 1 → ∀ w₀, f (γ • w₀) = f w₀) →
      (∀ γ : Γ × Γ, side (!i) γ = 1 → ∀ w₀, f' (γ • w₀) = f' w₀) →
      TestForm 𝓗 Γ c → TestForm 𝓗 Γ c' → ∫ p, pair e (T f c p) (T f' c' p) ∂ρ = 0 := by
    intro f f' c c' hf hf' hfb hfb' hfi hfi' hc hc'
    set w : V → ℂ := fun z => pair e (normz 𝓗 c z) (normz 𝓗 c' z) with hw
    have hwc : Continuous w := by
      have h1 := continuous_normz 𝓗 hc.smooth.continuous
      have h2 := continuous_normz 𝓗 hc'.smooth.continuous
      simp only [hw, pair]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (((ContinuousAlternatingMap.apply ℝ V ℂ _).continuous.comp h1).mul
          ((ContinuousAlternatingMap.apply ℝ V ℂ _).continuous.comp h2))
    set Φ : Ω × V → ℂ := fun p => pair e (T f c p) (T f' c' p) with hΦ
    have hΦe : ∀ p, Φ p = (f p.1 : ℂ) * (f' p.1 : ℂ) * ((J p : ℂ) * w (F p.1 p.2)) := by
      intro p
      have h1 : ∀ (s t : ℝ) (A B : Form V (m + 1)),
          pair e (s • A) (t • B) = (s : ℂ) * (t : ℂ) * pair e A B := by
        intro s t A B
        unfold pair
        rw [mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        simp only [ContinuousAlternatingMap.smul_apply, Complex.real_smul]
        ring
      simp only [hΦ, hT, h1, normz_pull, pair_comp]
      rfl
    have hΦI : Integrable Φ ρ := PI _ _ (TL f c hf hfb hc) (TL f' c' hf' hfb' hc')
    have hΦi : ∀ g : Γ, ∀ᵐ p ∂μ.prod 𝓗.vol, Φ (g • p) = Φ p := by
      intro g
      filter_upwards [hFi g, hJi g] with p h1 h2
      change Φ (inSide i g • p.1, g • p.2) = Φ p
      rw [hΦe, hΦe, h2]
      dsimp only
      rw [h1, hfi _ (side_not_inSide i g), hfi' _ (side_not_inSide i g)]
    have h1 := setIntegral_eq_of_ae_invariant (G := Γ) S U hΦi
    have hI' : IntegrableOn Φ (X (!i) ×ˢ Set.univ) (μ.prod 𝓗.vol) := by
      rw [IntegrableOn, ← hρ1]
      exact hΦI
    have hΦD : Integrable Φ (μ.prod (𝓗.vol.restrict D)) := by
      have h2 := h1.2 hI'
      rwa [IntegrableOn, ← hρ2] at h2
    rw [← hρ1, ← hρ2] at h1
    change ∫ p, Φ p ∂ρ = 0
    rw [h1.1]
    letI actP : MulAction Γ (Ω × V) :=
      { smul := fun g p => (inSide (!i) g • p.1, p.2)
        one_smul := fun p => by
          change (inSide (!i) (1 : Γ) • p.1, p.2) = p
          rw [map_one, one_smul]
        mul_smul := fun g g' p => by
          change (inSide (!i) (g * g') • p.1, p.2) =
            (inSide (!i) g • inSide (!i) g' • p.1, p.2)
          rw [map_mul, mul_smul] }
    have hQ : ∀ g : Γ, MeasurePreserving (fun p : Ω × V => g • p)
        (μ.prod (𝓗.vol.restrict D)) (μ.prod (𝓗.vol.restrict D)) := fun g =>
      (hms (inSide (!i) g)).prod (MeasurePreserving.id (𝓗.vol.restrict D))
    haveI : MeasurableConstSMul Γ (Ω × V) := ⟨fun g => (hQ g).measurable⟩
    haveI : SMulInvariantMeasure Γ (Ω × V) (μ.prod (𝓗.vol.restrict D)) :=
      ⟨fun g s hs => (hQ g).measure_preimage hs.nullMeasurableSet⟩
    have W : IsFundamentalDomain Γ (X i ×ˢ (Set.univ : Set V)) (μ.prod (𝓗.vol.restrict D)) := by
      refine isFundamentalDomain_of_existsUnique ((hXm _).prod MeasurableSet.univ) ?_
      have h2 : ∀ᵐ w₀ ∂μ, ∃! g : Γ, inSide (!i) g • w₀ ∈ X i := by
        refine existsUnique_inSide (i := !i) ?_
        simpa only [Bool.not_not] using hX i
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2] with p hp
      refine (existsUnique_congr fun g => ?_).1 hp
      exact ⟨fun h => ⟨h, Set.mem_univ _⟩, fun h => h.1⟩
    set ν₁ : Measure (Ω × V) := (μ.prod 𝓗.vol).restrict (X i ×ˢ D) with hν₁
    have hν : (μ.prod (𝓗.vol.restrict D)).restrict (X i ×ˢ Set.univ) = ν₁ := by
      rw [hν₁, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
    haveI : IsFiniteMeasure ν₁ := ⟨by
      rw [hν₁, Measure.restrict_apply_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top (hXf i).lt_top hDf.lt_top⟩
    set t : Γ → Ω × V → ℂ := fun g p => (f (inSide (!i) g • p.1) : ℂ) *
      (f' (inSide (!i) g • p.1) : ℂ) * ((J p : ℂ) * w (g • F p.1 p.2)) with ht
    have h3 : ∫ p, Φ p ∂μ.prod (𝓗.vol.restrict D) = ∑' g : Γ, ∫ p, t g p ∂ν₁ := by
      rw [W.integral_eq_tsum' Φ hΦD]
      refine ((Equiv.inv Γ).tsum_eq fun g => ∫ p, Φ (g • p)
        ∂(μ.prod (𝓗.vol.restrict D)).restrict (X i ×ˢ Set.univ)).trans ?_
      refine tsum_congr fun g => ?_
      rw [hν]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      refine Measure.quasiMeasurePreserving_fst.ae ((hFj g).and (hJj g)) |>.mono fun p h => ?_
      change Φ (inSide (!i) g • p.1, p.2) = t g p
      rw [hΦe, h.2 p.2]
      dsimp only [ht]
      rw [h.1 p.2]
    -- the sum of the series is a function to which the degree applies
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cf', hCf'⟩ := hfb'
    obtain ⟨C, hC⟩ := hc.bounded
    obtain ⟨C', hC'⟩ := hc'.bounded
    set K : ℝ≥0∞ := ENNReal.ofReal (Cf * Cf') * (ENNReal.ofReal CW * (C + C')) with hK
    have hKt : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩))
    have hwb : ∀ z, ‖w z‖ₑ ≤ ENNReal.ofReal CW *
        (‖normz 𝓗 c z‖ₑ ^ 2 + ‖normz 𝓗 c' z‖ₑ ^ 2) := by
      intro z
      have h1 : ‖w z‖ ≤ CW * (‖normz 𝓗 c z‖ ^ 2 + ‖normz 𝓗 c' z‖ ^ 2) := by
        refine (hCW _ _).trans (mul_le_mul_of_nonneg_left ?_ hCW0)
        nlinarith [two_mul_le_add_sq ‖normz 𝓗 c z‖ ‖normz 𝓗 c' z‖,
          norm_nonneg (normz 𝓗 c z), norm_nonneg (normz 𝓗 c' z)]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hCW0]
      exact ENNReal.ofReal_le_ofReal h1
    set q₀ : Γ → Ω × V → ℂ := fun g p => (f (inSide (!i) g • p.1) : ℂ) *
      (f' (inSide (!i) g • p.1) : ℂ) * w (g • p.2) with hq₀
    have hsum : ∀ p, ∑' g, ‖q₀ g p‖ₑ ≤ K := by
      intro p
      have h1 : ∀ g, ‖q₀ g p‖ₑ ≤ ENNReal.ofReal (Cf * Cf') * (ENNReal.ofReal CW *
          (‖normz 𝓗 c (g • p.2)‖ₑ ^ 2 + ‖normz 𝓗 c' (g • p.2)‖ₑ ^ 2)) := by
        intro g
        simp only [hq₀, enorm_mul]
        refine mul_le_mul' ?_ (hwb _)
        rw [← enorm_mul, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hCf _) (hCf' _) (abs_nonneg _) ((abs_nonneg _).trans (hCf p.1))
      refine (ENNReal.tsum_le_tsum h1).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_add]
      exact mul_le_mul_right (mul_le_mul_right (add_le_add (hC _) (hC' _)) _) _
    have q₀m : ∀ g, StronglyMeasurable (q₀ g) := by
      intro g
      have h1 : Measurable fun p : Ω × V => f (inSide (!i) g • p.1) :=
        hf.comp ((hmsm _).comp measurable_fst)
      have h2 : Measurable fun p : Ω × V => f' (inSide (!i) g • p.1) :=
        hf'.comp ((hmsm _).comp measurable_fst)
      exact (((Complex.measurable_ofReal.comp h1).mul (Complex.measurable_ofReal.comp h2)).mul
        (hwc.measurable.comp ((hsmul g).comp measurable_snd))).stronglyMeasurable
    have q₀s : ∀ p, Summable fun g => q₀ g p := fun p =>
      Summable.of_enorm (ne_top_of_le_ne_top hKt (hsum p))
    set q : Ω × V → ℂ := fun p => ∑' g, q₀ g p with hq
    have qm : Measurable q := by
      refine measurable_of_tendsto_metrizable' atTop (fun s => ?_)
        (tendsto_pi_nhds.2 fun p => (q₀s p).hasSum)
      exact Finset.measurable_sum s fun g _ => (q₀m g).measurable
    have qb : ∀ p, ‖q p‖ ≤ K.toReal := by
      intro p
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hKt ((enorm_tsum_le_tsum_enorm).trans (hsum p))
    have qi : ∀ γ : Γ × Γ, ∀ w₀ z, q (γ • w₀, side (!i) γ • z) = q (w₀, z) := by
      intro γ w₀ z
      refine Eq.trans (tsum_congr fun g => ?_)
        ((Equiv.mulRight (side (!i) γ)).tsum_eq fun g => q₀ g (w₀, z))
      have h1 : inSide (!i) g • γ • w₀ =
          inSide i (side i γ) • inSide (!i) (g * side (!i) γ) • w₀ := by
        rw [← mul_smul, ← mul_smul, inSide_mul_comm]
      simp only [hq₀, Equiv.coe_mulRight, h1, hfi _ (side_not_inSide i _),
        hfi' _ (side_not_inSide i _), mul_smul]
    have hqF : ∫ p, (J p : ℂ) * q (p.1, F p.1 p.2) ∂ν₁ = 0 := by
      have hr : ∀ φ : ℂ →L[ℝ] ℝ, ‖φ‖ ≤ 1 → ∫ p, J p * φ (q (p.1, F p.1 p.2)) ∂ν₁ = 0 := by
        intro φ hφ
        have h1 := hd (fun p => φ (q p)) (φ.continuous.measurable.comp qm)
          ⟨K.toReal, fun p => by
            rw [← Real.norm_eq_abs]
            refine (φ.le_opNorm _).trans ?_
            exact (mul_le_mul hφ (qb p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
          (fun γ => ae_of_all _ fun w₀ y => by
            change φ (q (γ • w₀, side (!i) γ • y)) = φ (q (w₀, y))
            rw [qi])
        rw [hd0, Int.cast_zero, zero_mul] at h1
        exact h1
      have hI : Integrable (fun p => (J p : ℂ) * q (p.1, F p.1 p.2)) ν₁ := by
        refine Integrable.of_bound ((Complex.measurable_ofReal.comp hJm).mul
          (qm.comp (measurable_fst.prodMk hFm))).aestronglyMeasurable (1 * K.toReal)
          (ae_of_all _ fun p => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hJ _ _) (qb _) (norm_nonneg _) zero_le_one
      refine Complex.ext ?_ ?_
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI, Complex.zero_re]
        simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul] using
          hr Complex.reCLM Complex.reCLM_norm.le
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hI, Complex.zero_im]
        simpa only [Complex.imCLM_apply, Complex.im_ofReal_mul] using
          hr Complex.imCLM Complex.imCLM_norm.le
    have htq : ∀ g p, t g p = (J p : ℂ) * q₀ g (p.1, F p.1 p.2) := by
      intro g p
      simp only [ht, hq₀]
      ring
    have tm : ∀ g, AEStronglyMeasurable (t g) ν₁ := by
      intro g
      have h1 : t g = fun p => (J p : ℂ) * q₀ g (p.1, F p.1 p.2) := funext (htq g)
      rw [h1]
      exact ((Complex.measurable_ofReal.comp hJm).mul
        ((q₀m g).measurable.comp (measurable_fst.prodMk hFm))).aestronglyMeasurable
    have tsum_fin : ∑' g, ∫⁻ p, ‖t g p‖ₑ ∂ν₁ ≠ ∞ := by
      rw [← lintegral_tsum fun g => (tm g).enorm]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => K) fun p => ?_)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top hKt (measure_ne_top _ _)
      · refine le_trans (ENNReal.tsum_le_tsum fun g => ?_) (hsum (p.1, F p.1 p.2))
        rw [htq, enorm_mul]
        refine mul_le_of_le_one_left (zero_le _) ?_
        rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real]
        exact hJ _ _
    rw [h3, ← integral_tsum tm tsum_fin, ← hqF]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [htq, hq, tsum_mul_left]
  -- exact forms pair to zero with closed forms
  have hpn : ∀ (x y : V → Form V (m + 1)), ∫ z, pair e (normz 𝓗 x z) (normz 𝓗 y z) ∂𝓗.vol =
      ∫ z, pair e (x z) (y z) := by
    intro x y
    have hdc : Continuous fun z => (𝓗.L z : V →L[ℝ] V).det :=
      ContinuousLinearMap.continuous_det.comp 𝓗.L_cont
    unfold Space.vol
    rw [integral_withDensity_eq_integral_toReal_smul hdc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h1 := pair_comp e (normz 𝓗 x z) (normz 𝓗 y z) (𝓗.L z : V →L[ℝ] V)
    have h2 : ∀ u : V → Form V (m + 1),
        (normz 𝓗 u z).compContinuousLinearMap (𝓗.L z : V →L[ℝ] V) = u z := by
      intro u
      ext v
      change u z (fun i => (𝓗.L z).symm (𝓗.L z (v i))) = u z v
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [h2, h2] at h1
    dsimp only
    rw [ENNReal.toReal_ofReal (𝓗.L_det z).le, Complex.real_smul, h1]
    try rfl
  -- approximants
  have approx : ∀ a : V → Form V (m + 1), Continuous a → MemLp (normz 𝓗 a) 2 𝓗.vol →
      Approx (Γ := Γ) 𝓗 i F ρ a → MemLp (fun p : Ω × V => normz 𝓗 a p.2) 2 ρ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → ∃ (r : ℕ) (f : Fin r → Ω → ℝ)
        (c : Fin r → V → Form V (m + 1)) (η : Ω → V → Form V m),
        ((∀ t, Measurable (f t)) ∧ (∀ t, ∃ C : ℝ, ∀ w₀, |f t w₀| ≤ C) ∧
          (∀ t, ∀ γ : Γ × Γ, side (!i) γ = 1 → ∀ w₀, f t (γ • w₀) = f t w₀) ∧
          (∀ t, TestForm 𝓗 Γ (c t)) ∧
          (∀ w₀, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η w₀)) ∧ (∀ w₀, HasCompactSupport (η w₀))) ∧
        MemLp (fun p => ∑ t, T (f t) (c t) p) 2 ρ ∧
        MemLp (fun p : Ω × V => normz 𝓗 (extDeriv (η p.1)) p.2) 2 ρ ∧
        eLpNorm (fun p => normz 𝓗 a p.2 -
          (∑ t, T (f t) (c t) p + normz 𝓗 (extDeriv (η p.1)) p.2)) 2 ρ < ε := by
    intro a hac haL hA
    have h0 : MemLp (fun p : Ω × V => normz 𝓗 a p.2) 2 ρ :=
      haL.comp_snd (μ.restrict (X (!i)))
    refine ⟨h0, fun ε hε hεt => ?_⟩
    obtain ⟨r, f, c, η, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hA ε hε
    have hS : MemLp (fun p => ∑ t, T (f t) (c t) p) 2 ρ :=
      memLp_finsetSum (μ := ρ) (p := 2) Finset.univ (f := fun t => T (f t) (c t))
        fun t _ => TL (f t) (c t) (h1 t) (h2 t) (h4 t)
    have h9 : eLpNorm (fun p => normz 𝓗 a p.2 -
        (∑ t, T (f t) (c t) p + normz 𝓗 (extDeriv (η p.1)) p.2)) 2 ρ < ε := by
      simp only [← sub_sub]
      exact h8
    have hR : MemLp (fun p => normz 𝓗 a p.2 -
        (∑ t, T (f t) (c t) p + normz 𝓗 (extDeriv (η p.1)) p.2)) 2 ρ :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h9.trans hεt.lt_top)
    have hE : MemLp (fun p : Ω × V => normz 𝓗 (extDeriv (η p.1)) p.2) 2 ρ := by
      refine ((h0.sub hS).sub hR).ae_eq (ae_of_all _ fun p => ?_)
      simp only [Pi.sub_apply]
      abel
    exact ⟨r, f, c, η, ⟨h1, h2, h3, h4, h5, h6⟩, hS, hE, h9⟩
  obtain ⟨ha0, haA⟩ := approx a ha haL hA
  obtain ⟨hb0, hbA⟩ := approx b hb hbL hB
  set u : Ω × V → Form V (m + 1) := fun p => normz 𝓗 a p.2 with hu
  set v : Ω × V → Form V (m + 1) := fun p => normz 𝓗 b p.2 with hv'
  set P : (Ω × V → Form V (m + 1)) → (Ω × V → Form V (m + 1)) → ℂ :=
    fun x y => ∫ p, pair e (x p) (y p) ∂ρ with hPdef
  have padd : ∀ x y z, MemLp x 2 ρ → MemLp y 2 ρ → MemLp z 2 ρ →
      P (fun p => x p + y p) z = P x z + P y z ∧ P z (fun p => x p + y p) = P z x + P z y := by
    intro x y z hx hy hz
    have h1 : ∀ A B C : Form V (m + 1), pair e (A + B) C = pair e A C + pair e B C ∧
        pair e C (A + B) = pair e C A + pair e C B := by
      intro A B C
      constructor <;>
      · unfold pair
        rw [← sum_add_distrib]
        refine sum_congr rfl fun σ _ => ?_
        simp only [ContinuousAlternatingMap.add_apply]
        ring
    constructor
    · simp only [hPdef, fun p => (h1 (x p) (y p) (z p)).1]
      exact integral_add (PI _ _ hx hz) (PI _ _ hy hz)
    · simp only [hPdef, fun p => (h1 (x p) (y p) (z p)).2]
      exact integral_add (PI _ _ hz hx) (PI _ _ hz hy)
  -- the approximants pair to zero
  have zero : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → ∃ x y : Ω × V → Form V (m + 1),
      MemLp x 2 ρ ∧ MemLp y 2 ρ ∧ eLpNorm (fun p => u p - x p) 2 ρ < ε ∧
      eLpNorm (fun p => v p - y p) 2 ρ < ε ∧ P x y = 0 := by
    intro ε hε hεt
    obtain ⟨r, f, c, η, ⟨h1, h2, h3, h4, h5, h6⟩, hS, hE, h9⟩ := haA ε hε hεt
    obtain ⟨r', f', c', η', ⟨h1', h2', h3', h4', h5', h6'⟩, hS', hE', h9'⟩ := hbA ε hε hεt
    set E : Ω × V → Form V (m + 1) := fun p => normz 𝓗 (extDeriv (η p.1)) p.2 with hEd
    set E' : Ω × V → Form V (m + 1) := fun p => normz 𝓗 (extDeriv (η' p.1)) p.2 with hEd'
    refine ⟨fun p => ∑ t, T (f t) (c t) p + E p, fun p => ∑ t, T (f' t) (c' t) p + E' p,
      hS.add hE, hS'.add hE', h9, h9', ?_⟩
    have tl : ∀ t, MemLp (T (f t) (c t)) 2 ρ := fun t => TL _ _ (h1 t) (h2 t) (h4 t)
    have tl' : ∀ t, MemLp (T (f' t) (c' t)) 2 ρ := fun t => TL _ _ (h1' t) (h2' t) (h4' t)
    -- exact against pulled back, and against exact
    have hsm1 : ∀ (η : Ω → V → Form V m) w₀, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η w₀) →
        ContDiff ℝ 1 (extDeriv (η w₀)) := by
      intro η w₀ h
      have h1 : ContDiff ℝ 1 (fderiv ℝ (η w₀)) := h.fderiv_right (coe_le_infty 2)
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp h1
    have swap : ∀ x y : Ω × V → Form V (m + 1),
        P x y = ((Equiv.Perm.sign (swapHalves (m + 1)) : ℤ) : ℂ) * P y x := by
      intro x y
      simp only [hPdef]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => pair_swap e _ _)
    have fub : ∀ x y : Ω × V → Form V (m + 1), MemLp x 2 ρ → MemLp y 2 ρ →
        (∀ w₀, ∫ z, pair e (x (w₀, z)) (y (w₀, z)) ∂𝓗.vol = 0) → P x y = 0 := by
      intro x y hx hy h
      simp only [hPdef]
      rw [hρ, integral_prod _ (hρ ▸ PI x y hx hy)]
      simp only [h, integral_zero]
    have scal : ∀ (s : ℝ) (A B : Form V (m + 1)),
        pair e A (s • B) = (s : ℂ) * pair e A B := by
      intro s A B
      unfold pair
      rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      simp only [ContinuousAlternatingMap.smul_apply, Complex.real_smul]
      ring
    have ET : ∀ t, P E (T (f' t) (c' t)) = 0 := by
      intro t
      refine fub _ _ hE (tl' t) fun w₀ => ?_
      have h7 : ∀ z, pair e (E (w₀, z)) (T (f' t) (c' t) (w₀, z)) = (f' t w₀ : ℂ) *
          pair e (normz 𝓗 (extDeriv (η w₀)) z) (normz 𝓗 (pull (F w₀) (c' t)) z) :=
        fun z => scal _ _ _
      rw [integral_congr_ae (ae_of_all _ h7), integral_const_mul, hpn]
      have h8 := integral_pair_extDeriv_pullback e volume (h5 w₀) (h6 w₀) (h4' t).smooth
        (h4' t).closed (hFc w₀)
      exact mul_eq_zero_of_right _ h8
    have TE : ∀ t, P (T (f t) (c t)) E' = 0 := by
      intro t
      rw [swap]
      refine mul_eq_zero_of_right _ (fub _ _ hE' (tl t) fun w₀ => ?_)
      have h7 : ∀ z, pair e (E' (w₀, z)) (T (f t) (c t) (w₀, z)) = (f t w₀ : ℂ) *
          pair e (normz 𝓗 (extDeriv (η' w₀)) z) (normz 𝓗 (pull (F w₀) (c t)) z) :=
        fun z => scal _ _ _
      rw [integral_congr_ae (ae_of_all _ h7), integral_const_mul, hpn]
      have h8 := integral_pair_extDeriv_pullback e volume (h5' w₀) (h6' w₀) (h4 t).smooth
        (h4 t).closed (hFc w₀)
      exact mul_eq_zero_of_right _ h8
    have EE : P E E' = 0 := by
      refine fub _ _ hE hE' fun w₀ => ?_
      simp only [hEd, hEd']
      rw [hpn]
      refine integral_pair_extDeriv e volume ((h5 w₀).of_le (coe_le_infty 1)) (h6 w₀)
        (hsm1 η' w₀ (h5' w₀)) fun z => ?_
      rw [extDeriv_extDeriv (r := ((⊤ : ℕ∞) : WithTop ℕ∞)) (h5' w₀) (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact coe_le_infty 2)]
      rfl
    have TTs : ∀ s t, P (T (f s) (c s)) (T (f' t) (c' t)) = 0 := fun s t =>
      TT _ _ _ _ (h1 s) (h1' t) (h2 s) (h2' t) (h3 s) (h3' t) (h4 s) (h4' t)
    have left : ∀ y, MemLp y 2 ρ → (∀ s, P (T (f s) (c s)) y = 0) →
        P (fun p => ∑ s, T (f s) (c s) p) y = 0 := by
      intro y hy h
      simp only [hPdef, pair, ContinuousAlternatingMap.sum_apply] at h ⊢
      have h' : ∀ p, (∑ σ : Equiv.Perm (Fin ((m + 1) + (m + 1))), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∑ s, T (f s) (c s) p fun i => e (σ (Fin.castAdd (m + 1) i))) *
            y p fun i => e (σ (Fin.natAdd (m + 1) i)))) =
          ∑ s, pair e (T (f s) (c s) p) (y p) := by
        intro p
        unfold pair
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [sum_mul, mul_sum]
      rw [integral_congr_ae (ae_of_all _ h'), integral_finsetSum _ fun s _ => PI _ _ (tl s) hy]
      exact sum_eq_zero fun s _ => h s
    have PTE : P (fun p => ∑ s, T (f s) (c s) p) E' = 0 := left _ hE' TE
    have PTT : P (fun p => ∑ s, T (f s) (c s) p) (fun p => ∑ t, T (f' t) (c' t) p) = 0 := by
      refine left _ hS' fun s => ?_
      rw [swap]
      have h7 : P (fun p => ∑ t, T (f' t) (c' t) p) (T (f s) (c s)) = 0 := by
        have h8 : ∀ t, P (T (f' t) (c' t)) (T (f s) (c s)) = 0 := fun t => by
          rw [swap, TTs, mul_zero]
        simp only [hPdef, pair, ContinuousAlternatingMap.sum_apply] at h8 ⊢
        have h' : ∀ p, (∑ σ : Equiv.Perm (Fin ((m + 1) + (m + 1))),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∑ t, T (f' t) (c' t) p fun i => e (σ (Fin.castAdd (m + 1) i))) *
              T (f s) (c s) p fun i => e (σ (Fin.natAdd (m + 1) i)))) =
            ∑ t, pair e (T (f' t) (c' t) p) (T (f s) (c s) p) := by
          intro p
          unfold pair
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => ?_
          rw [sum_mul, mul_sum]
        rw [integral_congr_ae (ae_of_all _ h'),
          integral_finsetSum _ fun t _ => PI _ _ (tl' t) (tl s)]
        exact sum_eq_zero fun t _ => h8 t
      rw [h7, mul_zero]
    have PET : P E (fun p => ∑ t, T (f' t) (c' t) p) = 0 := by
      rw [swap]
      refine mul_eq_zero_of_right _ (left _ hE fun t => ?_)
      rw [swap, ET, mul_zero]
    rw [(padd _ _ _ hS hE (hS'.add hE')).1, (padd _ _ _ hS' hE' hS).2,
      (padd _ _ _ hS' hE' hE).2, PTT, PTE, PET, EE]
    simp
  -- so `u` and `v` pair to zero
  have est : ∀ x y : Ω × V → Form V (m + 1), MemLp x 2 ρ → MemLp y 2 ρ →
      ‖P x y‖ ≤ CW * ((eLpNorm x 2 ρ).toReal * (eLpNorm y 2 ρ).toReal) := by
    intro x y hx hy
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (PI x y hx hy).norm ((hx.norm.integrable_mul hy.norm).const_mul CW)
      fun p => hCW _ _).trans ?_
    change ∫ p, CW * (‖x p‖ * ‖y p‖) ∂ρ ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mul_norm_le_eLpNorm hx hy) hCW0
  have Puv : P u v = 0 := by
    set A := (eLpNorm u 2 ρ).toReal with hA'
    set C := (eLpNorm v 2 ρ).toReal with hC'
    have h1 : ∀ δ : ℝ, 0 < δ → ‖P u v‖ ≤ CW * (δ * C + (A + δ) * δ) := by
      intro δ hδ
      obtain ⟨x, y, hx, hy, h1, h2, h3⟩ :=
        zero (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top
      have dx : MemLp (fun p => u p - x p) 2 ρ := ha0.sub hx
      have dy : MemLp (fun p => v p - y p) 2 ρ := hb0.sub hy
      have e1 : (eLpNorm (fun p => u p - x p) 2 ρ).toReal ≤ δ :=
        ENNReal.toReal_le_of_le_ofReal hδ.le h1.le
      have e2 : (eLpNorm (fun p => v p - y p) 2 ρ).toReal ≤ δ :=
        ENNReal.toReal_le_of_le_ofReal hδ.le h2.le
      have e3 : (eLpNorm x 2 ρ).toReal ≤ A + δ := by
        have h4 : eLpNorm x 2 ρ ≤ eLpNorm u 2 ρ + eLpNorm (fun p => u p - x p) 2 ρ := by
          have h5 := eLpNorm_sub_le (μ := ρ) (p := 2) (f := u) (g := fun p => u p - x p) one_le_two
          have h6 : (u - fun p => u p - x p) = x := by
            funext p
            exact sub_sub_cancel _ _
          rwa [h6] at h5
        refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha0.eLpNorm_lt_top.ne, dx.eLpNorm_lt_top.ne⟩) h4).trans ?_
        rw [ENNReal.toReal_add ha0.eLpNorm_lt_top.ne dx.eLpNorm_lt_top.ne]
        exact add_le_add le_rfl e1
      have e4 : P u v = P (fun p => u p - x p) v + P x (fun p => v p - y p) := by
        have h4 := (padd _ _ v dx hx hb0).1
        have h5 := (padd _ _ x dy hy hx).2
        simp only [sub_add_cancel] at h4 h5
        rw [h3, add_zero] at h5
        rw [h4, h5]
      rw [e4, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (est _ _ dx hb0).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right e1 ENNReal.toReal_nonneg) hCW0)
      · exact (est _ _ hx dy).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul e3 e2 ENNReal.toReal_nonneg
            (add_nonneg ENNReal.toReal_nonneg hδ.le)) hCW0)
    have h2 : Tendsto (fun δ : ℝ => CW * (δ * C + (A + δ) * δ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun δ : ℝ => CW * (δ * C + (A + δ) * δ) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [zero_mul, add_zero, mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h3 : ‖P u v‖ ≤ 0 :=
      ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun δ hδ => h1 δ hδ)
    exact norm_le_zero_iff.1 h3
  -- but they do not
  have h1 : P u v = ((μ.restrict (X (!i))).real Set.univ : ℂ) * ∫ y, pair e (a y) (b y) := by
    simp only [hPdef, hρ, hu, hv']
    rw [integral_fun_snd (fun z => pair e (normz 𝓗 a z) (normz 𝓗 b z)), hpn, Complex.real_smul]
  have h2 : μ (X (!i)) ≠ 0 := by
    have W : IsFundamentalDomain Γ (X (!i)) μ := by
      haveI : SMulInvariantMeasure Γ Ω μ :=
        ⟨fun g s hs => (hms (inSide i g)).measure_preimage hs.nullMeasurableSet⟩
      exact isFundamentalDomain_of_existsUnique (hXm _) hXi
    haveI : SMulInvariantMeasure Γ Ω μ :=
      ⟨fun g s hs => (hms (inSide i g)).measure_preimage hs.nullMeasurableSet⟩
    haveI : NeZero μ := ⟨hμ⟩
    exact W.measure_ne_zero (NeZero.ne μ)
  rw [h1] at Puv
  refine hab ((mul_eq_zero.1 Puv).resolve_left ?_)
  rw [Complex.ofReal_ne_zero, measureReal_restrict_apply_univ]
  exact ENNReal.toReal_ne_zero.2 ⟨h2, hXf _⟩

end RankOneMERigidity.Lib.Forms
