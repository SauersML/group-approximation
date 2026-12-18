/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Analysis.KirchbergCompletionRepresentation
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The representation induced from a cocompact lattice

Let `Γ` be a discrete subgroup of a locally compact group `G` that has a fundamental domain `D`
with compact closure, and let `π` be an orthogonal representation of `Γ` on a Hilbert space `E`.
`Ind` is the space of the continuous functions `Φ : G → E` with `Φ (γ g) = π γ (Φ g)`, with the
inner product `∫ g in D, ⟪Φ g, Ψ g⟫`.  The group `G` acts on it by translation from the right
(`shiftRep`), and this action is isometric and strongly continuous.

`mean Φ = ∫ g in D, Φ g` is a vector of `E`.  If no `k` in `G` moves `Φ` by more than `δ`, then no
`γ` in `Γ` moves `mean Φ` by more than a constant times `δ` (`norm_mean_sub_sq_le`).  The reason
is that `Φ (γ g')` and `Φ g` are the values at `g` of two translates of `Φ`, by `g⁻¹ γ g'` and by
`1`, and `g⁻¹ γ g'` stays in a compact set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Filter Topology UniformSpace
open scoped RealInnerProductSpace Pointwise

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

/-! ### Two general lemmas -/

/-- The inequality of Cauchy and Schwarz for the integral of a function with values in a normed
space, against the constant one. -/
theorem norm_integral_sq_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure α) [IsFiniteMeasure ν] {f : α → E} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => ‖f x‖ ^ 2) ν) :
    ‖∫ x, f x ∂ν‖ ^ 2 ≤ ν.real Set.univ * ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  have hV : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top _ _)
  have h1 : ‖∫ x, f x ∂ν‖ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
  obtain ⟨V, hVe⟩ : ∃ V, V = ν.real Set.univ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, ‖f x‖ ∂ν := ⟨_, rfl⟩
  rw [← hVe] at hV ⊢
  rw [← ha] at h1
  have e : ∀ x, (V * ‖f x‖ - a) ^ 2 = V ^ 2 * ‖f x‖ ^ 2 - 2 * V * a * ‖f x‖ + a ^ 2 :=
    fun x => by ring
  have i1 : Integrable (fun x => V ^ 2 * ‖f x‖ ^ 2) ν := hf2.const_mul _
  have i2 : Integrable (fun x => 2 * V * a * ‖f x‖) ν := hf.norm.const_mul _
  have i3 : Integrable (fun x => V ^ 2 * ‖f x‖ ^ 2 - 2 * V * a * ‖f x‖) ν := i1.sub i2
  have h2 : ∫ x, (V * ‖f x‖ - a) ^ 2 ∂ν = V ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂ν - V * a ^ 2 := by
    simp only [e]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul, ← ha, ← hVe]
    ring
  have h3 : 0 ≤ ∫ x, (V * ‖f x‖ - a) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  rw [h2] at h3
  have h4 : V * a ^ 2 ≤ V * (V * ∫ x, ‖f x‖ ^ 2 ∂ν) := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_mul_le_mul_left h4 hV)

/-- If the orbit maps of a representation on a pre-Hilbert space are continuous, then so are those
of its extension to the completion. -/
theorem continuous_completionRep {G P : Type*} [Group G] [TopologicalSpace G]
    [SeminormedAddCommGroup P] [InnerProductSpace ℝ P] (R : G →* (P ≃ₗᵢ[ℝ] P))
    (hR : ∀ a, Continuous fun g => R g a) (v : Completion P) :
    Continuous fun g => KirchbergCompletion.completionRep R g v := by
  refine continuous_of_uniform_approx_of_continuous fun s hs => ?_
  obtain ⟨ε, hε, hs⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨a, ha⟩ := (Completion.denseRange_coe (α := P)).exists_dist_lt v hε
  refine ⟨fun g => KirchbergCompletion.completionRep R g a, ?_, fun g => hs ?_⟩
  · simp only [KirchbergCompletion.completionRep_coe]
    exact (Completion.continuous_coe P).comp (hR a)
  · change dist (KirchbergCompletion.completionRep R g v)
      (KirchbergCompletion.completionRep R g (a : Completion P)) < ε
    rwa [LinearIsometryEquiv.dist_map]

/-! ### Fundamental domains with compact closure -/

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A measurable set with compact closure that contains exactly one point of each orbit of `Γ`. -/
structure Domain (Γ : Subgroup G) where
  /-- The set. -/
  carrier : Set G
  measurableSet : MeasurableSet carrier
  isCompact_closure : IsCompact (closure carrier)
  existsUnique : ∀ g : G, ∃! γ : Γ, γ • g ∈ carrier

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] {Γ : Subgroup G}

namespace Domain

variable (D : Domain Γ) (μ : Measure G) [μ.IsHaarMeasure]

theorem integrable {F : Type*} [NormedAddCommGroup F] {f : G → F} (hf : Continuous f) :
    Integrable f (μ.restrict D.carrier) :=
  (hf.continuousOn.integrableOn_compact D.isCompact_closure).mono_set subset_closure

instance isFiniteMeasure : IsFiniteMeasure (μ.restrict D.carrier) :=
  isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt D.isCompact_closure.measure_lt_top).ne

theorem isFundamentalDomain : IsFundamentalDomain Γ D.carrier μ :=
  IsFundamentalDomain.mk' D.measurableSet.nullMeasurableSet D.existsUnique

/-- The integral over `D` of a function that is invariant under `Γ` does not change when the
function is translated from the right. -/
theorem setIntegral_mul_right [Countable Γ] [μ.IsMulRightInvariant] {f : G → ℝ}
    (hf : ∀ (γ : Γ) (g : G), f (γ • g) = f g) (k : G) :
    ∫ g in D.carrier, f (g * k) ∂μ = ∫ g in D.carrier, f g ∂μ := by
  let S : Set G := {x | x * k⁻¹ ∈ D.carrier}
  have hS : MeasurableSet S := (continuous_mul_const k⁻¹).measurable D.measurableSet
  have hS' : IsFundamentalDomain Γ S μ := by
    refine IsFundamentalDomain.mk' hS.nullMeasurableSet fun x => ?_
    have e : ∀ γ : Γ, (γ • x) * k⁻¹ = γ • (x * k⁻¹) := fun γ => mul_assoc (γ : G) x k⁻¹
    obtain ⟨γ, h, hu⟩ := D.existsUnique (x * k⁻¹)
    refine ⟨γ, ?_, fun δ hδ => hu δ ?_⟩
    · change (γ • x) * k⁻¹ ∈ D.carrier
      rw [e]
      exact h
    · have h2 : (δ • x) * k⁻¹ ∈ D.carrier := hδ
      rw [e] at h2
      exact h2
  have h1 : ∫ g in D.carrier, f (g * k) ∂μ = ∫ x in S, f x ∂μ := by
    rw [← integral_indicator D.measurableSet, ← integral_indicator hS,
      ← integral_mul_right_eq_self (S.indicator f) k]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change D.carrier.indicator (fun g => f (g * k)) x = S.indicator f (x * k)
    by_cases hx : x ∈ D.carrier
    · have hx' : x * k ∈ S := by
        change x * k * k⁻¹ ∈ D.carrier
        rwa [mul_inv_cancel_right]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x * k ∉ S := by
        change ¬ x * k * k⁻¹ ∈ D.carrier
        rwa [mul_inv_cancel_right]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  haveI : MeasurableConstSMul Γ G := ⟨fun γ => (continuous_const_mul (γ : G)).measurable⟩
  rw [h1]
  exact hS'.setIntegral_eq (D.isFundamentalDomain μ) hf

theorem measureReal_pos [Countable Γ] : 0 < μ.real D.carrier := by
  have h0 : μ ≠ 0 :=
    Measure.measure_univ_ne_zero.1 (isOpen_univ.measure_ne_zero μ Set.univ_nonempty)
  haveI : MeasurableConstSMul Γ G := ⟨fun γ => (continuous_const_mul (γ : G)).measurable⟩
  exact ENNReal.toReal_pos ((D.isFundamentalDomain μ).measure_ne_zero h0)
    ((measure_mono subset_closure).trans_lt D.isCompact_closure.measure_lt_top).ne

end Domain

/-! ### The induced space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The continuous functions `Φ : G → E` with `Φ (γ g) = π γ (Φ g)`. -/
def equivariant (π : Γ →* (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ (G → E) where
  carrier := {Φ | Continuous Φ ∧ ∀ (γ : Γ) (g : G), Φ (γ • g) = π γ (Φ g)}
  add_mem' := fun {Φ Ψ} hΦ hΨ => ⟨hΦ.1.add hΨ.1, fun γ g => by
    rw [Pi.add_apply, hΦ.2, hΨ.2, Pi.add_apply, map_add]⟩
  zero_mem' := ⟨continuous_zero, fun γ g => (map_zero (π γ)).symm⟩
  smul_mem' := fun c Φ hΦ => ⟨hΦ.1.const_smul c, fun γ g => by
    rw [Pi.smul_apply, hΦ.2, Pi.smul_apply, map_smul]⟩

theorem mem_equivariant {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {Φ : G → E} :
    Φ ∈ equivariant π ↔ Continuous Φ ∧ ∀ (γ : Γ) (g : G), Φ (γ • g) = π γ (Φ g) := Iff.rfl

/-- The space of the induced representation, before it is completed: the continuous equivariant
functions, with the inner product of their restrictions to `D`. -/
def Ind (_μ : Measure G) (_D : Domain Γ) (π : Γ →* (E ≃ₗᵢ[ℝ] E)) : Type _ := equivariant π

variable (μ : Measure G) [μ.IsHaarMeasure] (D : Domain Γ) (π : Γ →* (E ≃ₗᵢ[ℝ] E))

noncomputable instance : AddCommGroup (Ind μ D π) := inferInstanceAs (AddCommGroup (equivariant π))

noncomputable instance : Module ℝ (Ind μ D π) := inferInstanceAs (Module ℝ (equivariant π))

variable {μ D π}

/-- The function that belongs to an element of the induced space. -/
def Ind.fn (Φ : Ind μ D π) : G → E := Subtype.val Φ

theorem Ind.continuous (Φ : Ind μ D π) : Continuous Φ.fn := (mem_equivariant.1 (Subtype.prop Φ)).1

theorem Ind.map_smul (Φ : Ind μ D π) (γ : Γ) (g : G) : Φ.fn (γ • g) = π γ (Φ.fn g) :=
  (mem_equivariant.1 (Subtype.prop Φ)).2 γ g

theorem Ind.ext {Φ Ψ : Ind μ D π} (h : ∀ g, Φ.fn g = Ψ.fn g) : Φ = Ψ := Subtype.ext (funext h)

variable (μ D π)

/-- The inner product of two equivariant functions is the integral over `D`. -/
noncomputable abbrev indCore : PreInnerProductSpace.Core ℝ (Ind μ D π) where
  inner Φ Ψ := ∫ g in D.carrier, ⟪Φ.fn g, Ψ.fn g⟫ ∂μ
  conj_inner_symm Φ Ψ := by
    change (starRingEnd ℝ) (∫ g in D.carrier, ⟪Ψ.fn g, Φ.fn g⟫ ∂μ) =
      ∫ g in D.carrier, ⟪Φ.fn g, Ψ.fn g⟫ ∂μ
    rw [RCLike.conj_to_real]
    exact integral_congr_ae (ae_of_all _ fun g => real_inner_comm _ _)
  re_inner_nonneg Φ := by
    rw [RCLike.re_to_real]
    exact integral_nonneg fun g => real_inner_self_nonneg
  add_left Φ Ψ Θ := by
    have h1 : Continuous fun g => ⟪Φ.fn g, Θ.fn g⟫ :=
      (continuous_inner (𝕜 := ℝ)).comp (Φ.continuous.prodMk Θ.continuous)
    have h2 : Continuous fun g => ⟪Ψ.fn g, Θ.fn g⟫ :=
      (continuous_inner (𝕜 := ℝ)).comp (Ψ.continuous.prodMk Θ.continuous)
    change ∫ g in D.carrier, ⟪Φ.fn g + Ψ.fn g, Θ.fn g⟫ ∂μ =
      ∫ g in D.carrier, ⟪Φ.fn g, Θ.fn g⟫ ∂μ + ∫ g in D.carrier, ⟪Ψ.fn g, Θ.fn g⟫ ∂μ
    rw [← integral_add (D.integrable μ h1) (D.integrable μ h2)]
    exact integral_congr_ae (ae_of_all _ fun g => inner_add_left _ _ _)
  smul_left Φ Ψ r := by
    change ∫ g in D.carrier, ⟪r • Φ.fn g, Ψ.fn g⟫ ∂μ =
      (starRingEnd ℝ) r * ∫ g in D.carrier, ⟪Φ.fn g, Ψ.fn g⟫ ∂μ
    rw [RCLike.conj_to_real, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun g => real_inner_smul_left _ _ _)

noncomputable instance : SeminormedAddCommGroup (Ind μ D π) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := indCore μ D π)

noncomputable instance : InnerProductSpace ℝ (Ind μ D π) := InnerProductSpace.ofCore (indCore μ D π)

variable {μ D π}

theorem norm_sq_eq (Φ : Ind μ D π) : ‖Φ‖ ^ 2 = ∫ g in D.carrier, ‖Φ.fn g‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq Φ]
  change ∫ g in D.carrier, ⟪Φ.fn g, Φ.fn g⟫ ∂μ = _
  simp only [real_inner_self_eq_norm_sq]

/-! ### Translation from the right -/

section Shift

variable (μ D π)

/-- The translate `g ↦ Φ (g k)`. -/
def shift (k : G) (Φ : Ind μ D π) : Ind μ D π :=
  ⟨fun g => Φ.fn (g * k), mem_equivariant.2 ⟨Φ.continuous.comp (continuous_mul_const k),
    fun γ g => (congrArg Φ.fn (mul_assoc (γ : G) g k)).trans (Φ.map_smul γ (g * k))⟩⟩

variable {μ D π}

theorem shift_fn (k : G) (Φ : Ind μ D π) (g : G) : (shift μ D π k Φ).fn g = Φ.fn (g * k) := rfl

variable [Countable Γ] [μ.IsMulRightInvariant]

theorem norm_shift (k : G) (Φ : Ind μ D π) : ‖shift μ D π k Φ‖ = ‖Φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  exact D.setIntegral_mul_right μ (f := fun g => ‖Φ.fn g‖ ^ 2)
    (fun γ g => show ‖Φ.fn (γ • g)‖ ^ 2 = ‖Φ.fn g‖ ^ 2 by
      rw [Φ.map_smul, LinearIsometryEquiv.norm_map]) k

variable (μ D π)

/-- Translation by `k` as an isometry of the induced space. -/
noncomputable def shiftEquiv (k : G) : Ind μ D π ≃ₗᵢ[ℝ] Ind μ D π where
  toFun := shift μ D π k
  invFun := shift μ D π k⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Φ := Ind.ext fun g => congrArg Φ.fn (inv_mul_cancel_right g k)
  right_inv Φ := Ind.ext fun g => congrArg Φ.fn (mul_inv_cancel_right g k)
  norm_map' := norm_shift k

/-- The representation of `G` on the induced space. -/
noncomputable def shiftRep : G →* (Ind μ D π ≃ₗᵢ[ℝ] Ind μ D π) :=
  MonoidHom.mk' (shiftEquiv μ D π) fun a b => LinearIsometryEquiv.ext fun Φ =>
    Ind.ext fun g => congrArg Φ.fn (mul_assoc g a b).symm

variable {μ D π}

theorem shiftRep_fn (k : G) (Φ : Ind μ D π) (g : G) :
    (shiftRep μ D π k Φ).fn g = Φ.fn (g * k) := rfl

theorem norm_shiftRep_sub_sq (k l : G) (Φ : Ind μ D π) :
    ‖shiftRep μ D π k Φ - shiftRep μ D π l Φ‖ ^ 2 =
      ∫ g in D.carrier, ‖Φ.fn (g * k) - Φ.fn (g * l)‖ ^ 2 ∂μ := norm_sq_eq _

theorem norm_shiftRep_sub_self_sq (k : G) (Φ : Ind μ D π) :
    ‖shiftRep μ D π k Φ - Φ‖ ^ 2 = ∫ g in D.carrier, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ :=
  norm_sq_eq _

theorem continuous_shiftRep (Φ : Ind μ D π) : Continuous fun k => shiftRep μ D π k Φ := by
  refine continuous_iff_continuousAt.2 fun l => ?_
  have hΦ := Φ.continuous
  let c : G → ℝ := fun k => ∫ g in closure D.carrier, ‖Φ.fn (g * k) - Φ.fn (g * l)‖ ^ 2 ∂μ
  have hc : Continuous c := by
    refine continuous_parametric_integral_of_continuous
      (f := fun k g => ‖Φ.fn (g * k) - Φ.fn (g * l)‖ ^ 2) ?_ D.isCompact_closure
    exact ((hΦ.comp (continuous_snd.mul continuous_fst)).sub
      (hΦ.comp (continuous_snd.mul continuous_const))).norm.pow 2
  have hc0 : c l = 0 := by
    simp [c]
  have hle : ∀ k, ‖shiftRep μ D π k Φ - shiftRep μ D π l Φ‖ ≤ √(c k) := by
    intro k
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_shiftRep_sub_sq]
    have h : Continuous fun g => ‖Φ.fn (g * k) - Φ.fn (g * l)‖ ^ 2 :=
      ((hΦ.comp (continuous_mul_const k)).sub (hΦ.comp (continuous_mul_const l))).norm.pow 2
    exact setIntegral_mono_set (h.continuousOn.integrableOn_compact D.isCompact_closure)
      (ae_of_all _ fun g => sq_nonneg _)
      (ae_of_all _ fun x => (fun hx => subset_closure hx : x ∈ D.carrier → x ∈ closure D.carrier))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) hle ?_)
  have h : Tendsto (fun k => √(c k)) (𝓝 l) (𝓝 (√(c l))) :=
    (Real.continuous_sqrt.comp hc).tendsto l
  rwa [hc0, Real.sqrt_zero] at h

end Shift

/-! ### The mean -/

theorem norm_setIntegral_fn_le (Φ : Ind μ D π) :
    ‖∫ g in D.carrier, Φ.fn g ∂μ‖ ≤ √(μ.real D.carrier) * ‖Φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, norm_sq_eq]
  have h := norm_integral_sq_le (μ.restrict D.carrier) (D.integrable μ Φ.continuous)
    (D.integrable μ (Φ.continuous.norm.pow 2))
  rwa [measureReal_restrict_apply_univ] at h

variable (μ D π)

/-- The integral of `Φ` over `D`, a vector of `E`. -/
noncomputable def mean : Ind μ D π →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun Φ => ∫ g in D.carrier, Φ.fn g ∂μ
      map_add' := fun Φ Ψ =>
        integral_add (D.integrable μ Φ.continuous) (D.integrable μ Ψ.continuous)
      map_smul' := fun r Φ => integral_smul r Φ.fn }
    (√(μ.real D.carrier)) norm_setIntegral_fn_le

variable {μ D π}

theorem mean_apply (Φ : Ind μ D π) : mean μ D π Φ = ∫ g in D.carrier, Φ.fn g ∂μ := rfl

/-- If no translation moves `Φ` by more than `δ`, then `γ` moves the mean of `Φ` by at most a
constant times `δ`. -/
theorem norm_mean_sub_sq_le [CompleteSpace E] [Countable Γ] [μ.IsMulRightInvariant] (γ : Γ)
    (Φ : Ind μ D π) {δ : ℝ} (hδ : ∀ k, ‖shiftRep μ D π k Φ - Φ‖ ≤ δ) :
    ‖π γ (mean μ D π Φ) - mean μ D π Φ‖ ^ 2 ≤
      μ.real ((closure D.carrier)⁻¹ * ({(γ : G)} * closure D.carrier)) * δ ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set G, Q = (closure D.carrier)⁻¹ * ({(γ : G)} * closure D.carrier) :=
    ⟨_, rfl⟩
  have hQc : IsCompact Q := by
    rw [hQ]
    exact D.isCompact_closure.inv.mul (isCompact_singleton.mul D.isCompact_closure)
  haveI : IsFiniteMeasure (μ.restrict Q) := isFiniteMeasure_restrict.2 hQc.measure_lt_top.ne
  rw [← hQ]
  have hV := D.measureReal_pos μ
  obtain ⟨V, hVe⟩ : ∃ V, V = μ.real D.carrier := ⟨_, rfl⟩
  have hVu : (μ.restrict D.carrier).real Set.univ = V := by
    rw [measureReal_restrict_apply_univ, hVe]
  rw [← hVe] at hV
  have hΦ := Φ.continuous
  have i1 : Integrable (fun g => Φ.fn (γ • g)) (μ.restrict D.carrier) :=
    D.integrable μ (hΦ.comp (continuous_const_mul (γ : G)))
  obtain ⟨b, hb⟩ : ∃ b, b = π γ (mean μ D π Φ) := ⟨_, rfl⟩
  have hb' : ∫ g in D.carrier, Φ.fn (γ • g) ∂μ = b := by
    have h := ((π γ).toContinuousLinearEquiv : E →L[ℝ] E).integral_comp_comm (D.integrable μ hΦ)
    rw [hb, mean_apply]
    exact (integral_congr_ae (ae_of_all _ fun g => Φ.map_smul γ g)).trans h
  -- the difference of `b` and one value of `Φ`, by the values at `γ g'`
  have s1 : ∀ g, ‖b - V • Φ.fn g‖ ^ 2 ≤
      V * ∫ g' in D.carrier, ‖Φ.fn (γ • g') - Φ.fn g‖ ^ 2 ∂μ := by
    intro g
    have hc : Continuous fun g' => Φ.fn (γ • g') - Φ.fn g :=
      (hΦ.comp (continuous_const_mul (γ : G))).sub continuous_const
    have h := norm_integral_sq_le (μ.restrict D.carrier) (D.integrable μ hc)
      (D.integrable μ (hc.norm.pow 2))
    rw [integral_sub i1 (integrable_const _), integral_const, hVu, hb'] at h
    exact h
  -- the values at `γ g'` are values of translates by elements of `Q`
  have s2 : ∀ g ∈ D.carrier, ∫ g' in D.carrier, ‖Φ.fn (γ • g') - Φ.fn g‖ ^ 2 ∂μ ≤
      ∫ k in Q, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ := by
    intro g hg
    let S : Set G := {k | (γ : G)⁻¹ * g * k ∈ D.carrier}
    have hS : MeasurableSet S :=
      (continuous_const_mul ((γ : G)⁻¹ * g)).measurable D.measurableSet
    have hSQ : S ⊆ Q := by
      intro k hk
      have e : g⁻¹ * ((γ : G) * ((γ : G)⁻¹ * g * k)) = k := by group
      rw [hQ, ← e]
      exact Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_closure hg))
        (Set.mul_mem_mul (Set.mem_singleton _) (subset_closure hk))
    have h1 : ∫ g' in D.carrier, ‖Φ.fn (γ • g') - Φ.fn g‖ ^ 2 ∂μ =
        ∫ k in S, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ := by
      rw [← integral_indicator D.measurableSet, ← integral_indicator hS,
        ← integral_mul_left_eq_self
          (D.carrier.indicator fun g' => ‖Φ.fn (γ • g') - Φ.fn g‖ ^ 2) ((γ : G)⁻¹ * g)]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change D.carrier.indicator (fun g' => ‖Φ.fn (γ • g') - Φ.fn g‖ ^ 2) ((γ : G)⁻¹ * g * k) =
        S.indicator (fun k => ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2) k
      have e : γ • ((γ : G)⁻¹ * g * k) = g * k := by
        rw [Subgroup.smul_def, smul_eq_mul]
        group
      by_cases hk : (γ : G)⁻¹ * g * k ∈ D.carrier
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (show k ∈ S from hk), e]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem (show k ∉ S from hk)]
    have hc : Continuous fun k => ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 :=
      ((hΦ.comp (continuous_const_mul g)).sub continuous_const).norm.pow 2
    rw [h1]
    exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact hQc)
      (ae_of_all _ fun k => sq_nonneg _) (ae_of_all _ fun x => (fun hx => hSQ hx : x ∈ S → x ∈ Q))
  have hF : Continuous fun p : G × G => ‖Φ.fn (p.1 * p.2) - Φ.fn p.1‖ ^ 2 :=
    ((hΦ.comp (continuous_fst.mul continuous_snd)).sub (hΦ.comp continuous_fst)).norm.pow 2
  have iF : Integrable (fun p : G × G => ‖Φ.fn (p.1 * p.2) - Φ.fn p.1‖ ^ 2)
      ((μ.restrict D.carrier).prod (μ.restrict Q)) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (D.isCompact_closure.prod hQc)).mono_set
      (Set.prod_mono subset_closure subset_rfl)
  -- the sum over `g` is the square of the norm of a difference of translates
  have s3 : ∫ g in D.carrier, ∫ k in Q, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ∂μ ≤ μ.real Q * δ ^ 2 := by
    rw [integral_integral_swap (f := fun g k => ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2) iF]
    have h : ∀ k ∈ Q, ∫ g in D.carrier, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ≤ δ ^ 2 := by
      intro k _
      rw [← norm_shiftRep_sub_self_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hδ k) 2
    have h3 : ∫ k in Q, ∫ g in D.carrier, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ∂μ ≤
        ∫ _ in Q, δ ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun k => integral_nonneg fun g => sq_nonneg _)
        (integrable_const _) (ae_restrict_of_forall_mem hQc.measurableSet h)
    rwa [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h3
  have s4 : ∫ g in D.carrier, ‖b - V • Φ.fn g‖ ^ 2 ∂μ ≤ V * (μ.real Q * δ ^ 2) := by
    have h : ∫ g in D.carrier, ‖b - V • Φ.fn g‖ ^ 2 ∂μ ≤
        ∫ g in D.carrier, V * ∫ k in Q, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _)
        (iF.integral_prod_left.const_mul V)
        (ae_restrict_of_forall_mem D.measurableSet fun g hg =>
          (s1 g).trans (mul_le_mul_of_nonneg_left (s2 g hg) hV.le))
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left s3 hV.le)
  have s5 : ‖V • (b - mean μ D π Φ)‖ ^ 2 ≤ V * (V * (μ.real Q * δ ^ 2)) := by
    have i2 : Integrable (fun g => V • Φ.fn g) (μ.restrict D.carrier) :=
      D.integrable μ (hΦ.const_smul V)
    have hc : Continuous fun g => b - V • Φ.fn g := continuous_const.sub (hΦ.const_smul V)
    have h := norm_integral_sq_le (μ.restrict D.carrier) (D.integrable μ hc)
      (D.integrable μ (hc.norm.pow 2))
    rw [integral_sub (integrable_const _) i2, integral_const, integral_smul, hVu, ← mean_apply Φ,
      ← smul_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left s4 hV.le)
  rw [norm_smul, mul_pow, Real.norm_of_nonneg hV.le] at s5
  rw [← hb]
  have s6 : V ^ 2 * ‖b - mean μ D π Φ‖ ^ 2 ≤ V ^ 2 * (μ.real Q * δ ^ 2) := by linarith
  exact le_of_mul_le_mul_left s6 (pow_pos hV 2)

end HyperbolicLatticeCouplings.Lib.Taut.Kazhdan
