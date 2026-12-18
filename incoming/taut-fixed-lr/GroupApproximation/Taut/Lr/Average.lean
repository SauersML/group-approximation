import GroupApproximation.Taut.Kazhdan.InduceSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages over translates from the right

For a function `u` on a group with values in a Banach space and a function `f` with compact support,
`conv μ f u g = ∫ f k • u (g k)`. If `u` is continuous, so is `conv μ f u` (`continuous_conv`). An
affine map that takes the values of `u` at `g k` to those at `g' k` takes the average at `g` to the
average at `g'` (`conv_affine`). For a function that is invariant under a lattice, the integral over
a fundamental domain is multiplied by the integral of `f` (`setIntegral_conv`).
-/

open MeasureTheory Topology
open GroupApproximation.Taut.Kazhdan (Domain)

noncomputable section

namespace GroupApproximation.Taut.Lr

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average of the translates of `u` from the right with the weights `f`. -/
def conv (μ : Measure G) (f : G → ℝ) (u : G → E) (g : G) : E := ∫ k, f k • u (g * k) ∂μ

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {f : G → ℝ} {u : G → E}

theorem integrable_conv (hf : Continuous f) (hc : HasCompactSupport f) (hu : Continuous u) (g : G) :
    Integrable (fun k => f k • u (g * k)) μ :=
  (hf.smul (hu.comp (continuous_const_mul g))).integrable_of_hasCompactSupport hc.smul_right

theorem continuous_conv (hf : Continuous f) (hc : HasCompactSupport f) (hu : Continuous u) :
    Continuous (conv μ f u) := by
  have h0 : Continuous (Function.uncurry fun g k : G => f k • u (g * k)) :=
    (hf.comp continuous_snd).smul (hu.comp continuous_mul)
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) h0 hc.isCompact
  refine h1.congr fun g => setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk => ?_
  rw [image_eq_zero_of_notMem_tsupport hk, zero_smul]

/-- A translate of the average is the average with translated weights. -/
theorem conv_mul (f : G → ℝ) (u : G → E) (g x : G) :
    conv μ f u (g * x) = conv μ (fun k => f (x⁻¹ * k)) u g := by
  have h := integral_mul_left_eq_self (μ := μ) (fun k => f (x⁻¹ * k) • u (g * k)) x
  rw [conv, conv, ← h]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change f k • u (g * x * k) = f (x⁻¹ * (x * k)) • u (g * (x * k))
  rw [inv_mul_cancel_left, mul_assoc]

theorem conv_equiv (f : G → ℝ) {L : E ≃ₗᵢ[ℝ] E} {g g' : G}
    (h : ∀ k, u (g' * k) = L (u (g * k))) : conv μ f u g' = L (conv μ f u g) := by
  have h1 := L.toContinuousLinearEquiv.integral_comp_comm (μ := μ) fun k => f k • u (g * k)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun k => ?_)) h1
  change f k • u (g' * k) = L (f k • u (g * k))
  rw [h, map_smul]

theorem conv_affine [CompleteSpace E] (hf : Continuous f) (hc : HasCompactSupport f) 
    (hu : Continuous u) {L : E ≃ₗᵢ[ℝ] E} {b : E} {g g' : G}
    (h : ∀ k, u (g' * k) = L (u (g * k)) + b) :
    conv μ f u g' = L (conv μ f u g) + (∫ k, f k ∂μ) • b := by
  have h1 := L.toContinuousLinearEquiv.integral_comp_comm (μ := μ) fun k => f k • u (g * k)
  have h2 : Integrable (fun k => f k • L (u (g * k))) μ :=
    integrable_conv hf hc (L.continuous.comp hu) g
  have h3 : Integrable (fun k => f k • b) μ :=
    (hf.integrable_of_hasCompactSupport hc).smul_const b
  have h4 : ∫ k, f k • L (u (g * k)) ∂μ = L (conv μ f u g) := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun k => ?_)) h1
    exact (map_smul L (f k) (u (g * k))).symm
  have h5 : conv μ f u g' = ∫ k, (f k • L (u (g * k)) + f k • b) ∂μ :=
    integral_congr_ae (ae_of_all _ fun k => by
      change f k • u (g' * k) = f k • L (u (g * k)) + f k • b
      rw [h, smul_add])
  rw [h5, integral_add h2 h3, h4, integral_smul_const]

theorem norm_conv_le (hf : Continuous f) (hc : HasCompactSupport f) {C : ℝ}
    (hC : ∀ g, ‖u g‖ ≤ C) (g : G) : ‖conv μ f u g‖ ≤ (∫ k, |f k| ∂μ) * C := by
  have h1 : Integrable (fun k => |f k| * C) μ :=
    (hf.integrable_of_hasCompactSupport hc).abs.mul_const C
  refine (norm_integral_le_of_norm_le h1 (ae_of_all _ fun k => ?_)).trans
    (integral_mul_const C _).le
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

theorem conv_sub (hf : Continuous f) (hc : HasCompactSupport f) {v : G → E} (hu : Continuous u)
    (hv : Continuous v) (g : G) :
    conv μ f (fun x => u x - v x) g = conv μ f u g - conv μ f v g := by
  rw [conv, conv, conv, ← integral_sub (integrable_conv hf hc hu g) (integrable_conv hf hc hv g)]
  exact integral_congr_ae (ae_of_all _ fun k => smul_sub _ _ _)

/-! ### Functions that are invariant under a cocompact subgroup -/

variable {Γ : Subgroup G} (D : Domain μ Γ)

theorem integrableOn_domain (hD : IsCompact (closure D.carrier)) (hu : Continuous u) :
    IntegrableOn u D.carrier μ :=
  (hu.continuousOn.integrableOn_compact hD).mono_set subset_closure

/-- A continuous function whose norm is invariant under a cocompact subgroup is bounded. -/
theorem exists_bound (hD : IsCompact (closure D.carrier)) (hu : Continuous u)
    (hi : ∀ (γ : Γ) (g : G), ‖u (γ • g)‖ = ‖u g‖) : ∃ C : ℝ, ∀ g, ‖u g‖ ≤ C := by
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, hγ, -⟩ := D.existsUnique g
  rw [← hi γ g]
  exact hC _ (subset_closure hγ)

/-- The integral over a fundamental domain of an average. -/
theorem setIntegral_conv [Countable Γ] [μ.IsMulRightInvariant] (hD : IsCompact (closure D.carrier))
    (hf : Continuous f) (hc : HasCompactSupport f) {θ : G → ℝ} (hθ : Continuous θ)
    (hi : ∀ (γ : Γ) (g : G), θ (γ • g) = θ g) :
    ∫ g in D.carrier, conv μ f θ g ∂μ = (∫ k, f k ∂μ) * ∫ g in D.carrier, θ g ∂μ := by
  obtain ⟨C, hC⟩ := exists_bound D hD hθ fun γ g => by rw [hi]
  have h0 : Continuous (Function.uncurry fun g k : G => f k • θ (g * k)) :=
    (hf.comp continuous_snd).smul (hθ.comp continuous_mul)
  have h1 : Integrable (fun z : G × G => C * ‖f z.2‖) ((μ.restrict D.carrier).prod μ) :=
    (integrable_const C).mul_prod (hf.integrable_of_hasCompactSupport hc).norm
  have h2 : Integrable (Function.uncurry fun g k : G => f k • θ (g * k))
      ((μ.restrict D.carrier).prod μ) := by
    refine h1.mono' h0.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖f z.2 • θ (z.1 * z.2)‖ ≤ C * ‖f z.2‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  calc ∫ g in D.carrier, conv μ f θ g ∂μ
      = ∫ k, ∫ g in D.carrier, f k • θ (g * k) ∂μ ∂μ := integral_integral_swap h2
    _ = ∫ k, f k • ∫ g in D.carrier, θ g ∂μ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun k => ?_)
        change ∫ g in D.carrier, f k • θ (g * k) ∂μ = f k • ∫ g in D.carrier, θ g ∂μ
        rw [integral_smul, D.setIntegral_mul_right hi k]
    _ = (∫ k, f k ∂μ) * ∫ g in D.carrier, θ g ∂μ := by rw [integral_smul_const, smul_eq_mul]

end GroupApproximation.Taut.Lr
