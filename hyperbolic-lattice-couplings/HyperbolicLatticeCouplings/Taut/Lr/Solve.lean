/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Induce
public import HyperbolicLatticeCouplings.Taut.Lr.Average
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equivariant functions that are equal to their averages

Let `Γ` be a discrete cocompact subgroup of `G` that acts on a Banach space by affine isometries
`v ↦ π γ v + b γ`, and let `p` be a density on `G`. If averages over `p` contract the equivariant
functions for the linear action `π`, in the norm of `L ^ r` over a fundamental domain, there is
a continuous equivariant function for the affine action that is equal to its average over `p`
(`exists_conv_eq`). It is the sum of a series that converges uniformly, because an average is at
each point at most a constant times the integral over the fundamental domain (`exists_conv_le`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Topology
open HyperbolicLatticeCouplings.Lib.Taut.Kazhdan (Domain finite_translates exists_cutoff)
open scoped Pointwise

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### Two facts on numbers -/

theorem le_add_rpow {a l r : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hr : 1 ≤ r) :
    a ≤ l + l ^ (1 - r) * a ^ r := by
  rcases le_or_gt a l with h | h
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg ha _)))
  · have h0 : 0 < a := hl.trans h
    have h1 : a ^ (1 - r) * a ^ r = a := by
      rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
    have h2 : a ^ (1 - r) ≤ l ^ (1 - r) := Real.rpow_le_rpow_of_nonpos hl h.le (by linarith)
    calc a = a ^ (1 - r) * a ^ r := h1.symm
      _ ≤ l ^ (1 - r) * a ^ r := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha _)
      _ ≤ l + l ^ (1 - r) * a ^ r := le_add_of_nonneg_left hl.le

/-- A sequence of numbers `a j` with `a j ≤ l V + l ^ (1 - r) c ^ j A` for all `l` decays like the
powers of `c ^ (1 / r)`. -/
theorem le_of_forall_split {c r V A a : ℝ} (hc : 0 < c) (hr : 1 ≤ r) (j : ℕ)
    (h : ∀ l : ℝ, 0 < l → a ≤ l * V + l ^ (1 - r) * (c ^ j * A)) :
    a ≤ (V + A) * (c ^ (1 / r)) ^ j := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hs : 0 < c ^ (1 / r) := Real.rpow_pos_of_pos hc _
  have hl : 0 < (c ^ (1 / r)) ^ j := pow_pos hs j
  have h1 : c ^ j = ((c ^ (1 / r)) ^ j) ^ r := by
    rw [← Real.rpow_pow_comm hs.le, ← Real.rpow_mul hc.le, one_div_mul_cancel hr0, Real.rpow_one]
  have h2 : ((c ^ (1 / r)) ^ j) ^ (1 - r) * ((c ^ (1 / r)) ^ j) ^ r = (c ^ (1 / r)) ^ j := by
    rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]
  refine (h _ hl).trans (le_of_eq ?_)
  rw [h1, ← mul_assoc, h2]
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {Γ : Subgroup G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### An average is bounded by an integral over the fundamental domain -/

theorem exists_conv_le (hd : DiscreteTopology Γ) (D : Domain μ Γ)
    (hD : IsCompact (closure D.carrier))
    {f : G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : G → ℝ, Continuous θ → (∀ g, 0 ≤ θ g) →
      (∀ (γ : Γ) (g : G), θ (γ • g) = θ g) →
        ∀ g, conv μ f θ g ≤ C * ∫ x in D.carrier, θ x ∂μ := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨S, hS⟩ : ∃ S : Finset Γ, ∀ γ : Γ, (∃ g ∈ closure D.carrier * tsupport f,
      γ • g ∈ closure D.carrier) → γ ∈ S :=
    ⟨(finite_translates hd (hD.mul hc.isCompact) hD).toFinset, fun γ h =>
      (Set.Finite.mem_toFinset _).2 h⟩
  refine ⟨|M| * S.card, by positivity, fun θ hθ hθ0 hi => ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = D.carrier.indicator θ := ⟨_, rfl⟩
  have hψ0 : ∀ g, 0 ≤ ψ g := fun g => by
    rw [hψ]
    exact Set.indicator_nonneg (fun g _ => hθ0 g) g
  have hψi : Integrable ψ μ := by
    rw [hψ]
    exact (integrable_indicator_iff D.measurableSet).2 (integrableOn_domain D hD hθ)
  have hψI : ∫ g, ψ g ∂μ = ∫ x in D.carrier, θ x ∂μ := by
    rw [hψ]
    exact integral_indicator D.measurableSet
  have key : ∀ g ∈ D.carrier, conv μ f θ g ≤ |M| * S.card * ∫ x in D.carrier, θ x ∂μ := by
    intro g hg
    have h1 : ∀ k, f k • θ (g * k) ≤ ∑ γ ∈ S, |M| * ψ ((γ : G) * g * k) := fun k => by
      by_cases hk : f k = 0
      · rw [hk, zero_smul]
        exact Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (hψ0 _)
      obtain ⟨γ, hγ, -⟩ := D.existsUnique (g * k)
      have hγ' : (γ : G) * g * k ∈ D.carrier := by
        rw [mul_assoc]
        exact hγ
      have hγS : γ ∈ S := hS γ ⟨g * k, Set.mul_mem_mul (subset_closure hg)
        (subset_tsupport f hk), subset_closure hγ⟩
      have h2 : ψ ((γ : G) * g * k) = θ (g * k) := by
        rw [hψ, Set.indicator_of_mem hγ', mul_assoc]
        exact hi γ (g * k)
      calc f k • θ (g * k) ≤ |M| * θ (g * k) :=
            mul_le_mul_of_nonneg_right ((le_abs_self (f k)).trans ((hM k).trans (le_abs_self M)))
              (hθ0 _)
        _ = |M| * ψ ((γ : G) * g * k) := by rw [h2]
        _ ≤ ∑ γ ∈ S, |M| * ψ ((γ : G) * g * k) :=
            Finset.single_le_sum (f := fun γ : Γ => |M| * ψ ((γ : G) * g * k))
              (fun γ _ => mul_nonneg (abs_nonneg _) (hψ0 _)) hγS
    have h2 : ∀ γ ∈ S, Integrable (fun k => |M| * ψ ((γ : G) * g * k)) μ := fun γ _ =>
      (hψi.comp_mul_left ((γ : G) * g)).const_mul _
    have h3 : ∀ γ : Γ, ∫ k, |M| * ψ ((γ : G) * g * k) ∂μ = |M| * ∫ x in D.carrier, θ x ∂μ :=
      fun γ => by rw [integral_const_mul, integral_mul_left_eq_self ψ ((γ : G) * g), hψI]
    calc conv μ f θ g ≤ ∫ k, ∑ γ ∈ S, |M| * ψ ((γ : G) * g * k) ∂μ :=
          integral_mono (integrable_conv hf hc hθ g) (integrable_finsetSum _ h2) h1
      _ = ∑ γ ∈ S, |M| * ∫ x in D.carrier, θ x ∂μ := by
          rw [integral_finsetSum _ h2]
          exact Finset.sum_congr rfl fun γ _ => h3 γ
      _ = |M| * S.card * ∫ x in D.carrier, θ x ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  intro g
  obtain ⟨γ, hγ, -⟩ := D.existsUnique g
  have h1 : conv μ f θ (γ • g) = conv μ f θ g := integral_congr_ae (ae_of_all _ fun k => by
    change f k • θ (γ • g * k) = f k • θ (g * k)
    rw [← hi γ (g * k)]
    exact congrArg (fun x => f k • θ x) (mul_assoc (γ : G) g k))
  rw [← h1]
  exact key _ hγ

theorem norm_conv_le_conv {p : G → ℝ} (hp : Continuous p) (hc : HasCompactSupport p)
    (h0 : ∀ g, 0 ≤ p g) {u : G → E} (hu : Continuous u) (g : G) :
    ‖conv μ p u g‖ ≤ conv μ p (fun x => ‖u x‖) g := by
  refine norm_integral_le_of_norm_le (integrable_conv hp hc hu.norm g) (ae_of_all _ fun k => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h0 k), smul_eq_mul]

/-! ### Functions that vanish -/

/-- A continuous function whose norm is invariant vanishes if the integral of a power of its norm
over a fundamental domain does. -/
theorem eq_zero_of_setIntegral_le [Countable Γ] (D : Domain μ Γ)
    (hD : IsCompact (closure D.carrier))
    {u : G → E} (hu : Continuous u) (hi : ∀ (γ : Γ) (g : G), ‖u (γ • g)‖ = ‖u g‖) {r : ℝ}
    (hr : 0 < r) (h : ∫ g in D.carrier, ‖u g‖ ^ r ∂μ ≤ 0) (g : G) : u g = 0 := by
  haveI : MeasurableConstSMul Γ G := ⟨fun γ => (continuous_const_mul (γ : G)).measurable⟩
  have hc : Continuous fun g => ‖u g‖ ^ r := hu.norm.rpow_const fun _ => Or.inr hr.le
  have h0 : ∀ g, 0 ≤ ‖u g‖ ^ r := fun g => Real.rpow_nonneg (norm_nonneg _) r
  have h1 : ∫ g in D.carrier, ‖u g‖ ^ r ∂μ = 0 := le_antisymm h (integral_nonneg h0)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h0) (integrableOn_domain D hD hc)] at h1
  have h2 := (ae_restrict_iff' D.measurableSet).1 h1
  obtain ⟨t, ht⟩ : ∃ t : Set G, t = {g | ‖u g‖ ≠ 0} := ⟨_, rfl⟩
  have hto : IsOpen t := by
    rw [ht]
    exact isOpen_ne_fun hu.norm continuous_const
  have h3 : μ (t ∩ D.carrier) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h2)
    have hg1 : ‖u g‖ ≠ 0 := by
      have := hg.1
      rwa [ht] at this
    intro h4
    have h5 : ‖u g‖ ^ r = 0 := h4 hg.2
    exact hg1 ((Real.rpow_eq_zero (norm_nonneg _) hr.ne').1 h5)
  have h4 : ∀ γ : Γ, γ • t = t := fun γ => by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, ht, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hi]
  have h5 := (hto.measure_eq_zero_iff μ).1 (D.isFundamentalDomain.measure_zero_of_invariant t h4 h3)
  by_contra h6
  have h7 : g ∈ t := by
    rw [ht]
    exact norm_ne_zero_iff.2 h6
  rw [h5] at h7
  exact h7

/-! ### A function to start from -/

variable {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {b : Γ → E}

/-- There is a continuous equivariant function for the affine action. -/
theorem exists_start (hd : DiscreteTopology Γ) (D : Domain μ Γ) (hD : IsCompact (closure D.carrier))
    (hb : ∀ γ δ, b (γ * δ) = π γ (b δ) + b γ) :
    ∃ u : G → E, Continuous u ∧ ∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g) + b γ := by
  have hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite :=
    fun L L' hL hL' => finite_translates hd hL hL'
  obtain ⟨χ, hχ, -, hχc, -, hχ1⟩ := exists_cutoff hfin hD
  have h1 : ∀ g, ∑ᶠ γ : Γ, χ (γ • g) = 1 := fun g => by
    obtain ⟨δ, hδ, -⟩ := D.existsUnique g
    exact hχ1 δ g (subset_closure hδ)
  have hs : ∀ g : G, (Function.support fun γ : Γ => χ (γ • g)).Finite := fun g =>
    (hfin {g} (tsupport χ) isCompact_singleton hχc).subset fun γ hγ =>
      ⟨g, rfl, subset_tsupport χ hγ⟩
  refine ⟨fun g => ∑ᶠ γ : Γ, χ (γ • g) • b γ⁻¹, ?_, fun δ g => ?_⟩
  · refine continuous_finsum
      (fun γ => (hχ.comp (continuous_const_mul (γ : G))).smul continuous_const) fun g => ?_
    obtain ⟨L, hL, hLg⟩ := exists_compact_mem_nhds g
    refine ⟨L, hLg, (hfin L (tsupport χ) hL hχc).subset ?_⟩
    rintro γ ⟨x, hx, hxL⟩
    exact ⟨x, hxL, subset_tsupport χ
      (left_ne_zero_of_smul (show χ (γ • x) • b γ⁻¹ ≠ 0 from hx))⟩
  · have h2 : ∑ᶠ γ : Γ, χ (γ • δ • g) • b γ⁻¹ = ∑ᶠ γ : Γ, χ (γ • g) • b (δ * γ⁻¹) := by
      rw [← finsum_comp_equiv (Equiv.mulRight δ) (f := fun γ : Γ => χ (γ • g) • b (δ * γ⁻¹))]
      refine finsum_congr fun γ => ?_
      change χ (γ • δ • g) • b γ⁻¹ = χ ((γ * δ) • g) • b (δ * (γ * δ)⁻¹)
      rw [mul_smul, mul_inv_rev, mul_inv_cancel_left]
    have h3 : ∀ γ : Γ, χ (γ • g) • b (δ * γ⁻¹) = π δ (χ (γ • g) • b γ⁻¹) + χ (γ • g) • b δ :=
      fun γ => by rw [hb, smul_add, map_smul]
    have h4 : (Function.support fun γ : Γ => π δ (χ (γ • g) • b γ⁻¹)).Finite :=
      (hs g).subset fun γ hγ h => hγ (by
        have h' : χ (γ • g) = 0 := h
        change π δ (χ (γ • g) • b γ⁻¹) = 0
        rw [h', zero_smul, map_zero])
    have h5 : (Function.support fun γ : Γ => χ (γ • g) • b δ).Finite :=
      (hs g).subset fun γ hγ h => hγ (by
        have h' : χ (γ • g) = 0 := h
        change χ (γ • g) • b δ = 0
        rw [h', zero_smul])
    have h6 : π δ (∑ᶠ γ : Γ, χ (γ • g) • b γ⁻¹) = ∑ᶠ γ : Γ, π δ (χ (γ • g) • b γ⁻¹) :=
      (π δ).toLinearEquiv.toAddEquiv.map_finsum _
    change ∑ᶠ γ : Γ, χ (γ • δ • g) • b γ⁻¹ = π δ (∑ᶠ γ : Γ, χ (γ • g) • b γ⁻¹) + b δ
    rw [h2, finsum_congr h3, finsum_add_distrib h4 h5, h6, ← finsum_smul, h1, one_smul]

/-! ### The series -/

variable [CompleteSpace E]

/-- The average of a series that converges uniformly. -/
theorem conv_tsum {p : G → ℝ} (hp : Continuous p) (hc : HasCompactSupport p) {e : ℕ → G → E}
    (he : ∀ j, Continuous (e j)) {t : ℕ → ℝ} (ht : Summable t) (hb : ∀ j g, ‖e j g‖ ≤ t j) (g : G) :
    conv μ p (fun x => ∑' j, e j x) g = ∑' j, conv μ p (e j) g := by
  have hi : Integrable (fun k => |p k|) μ := (hp.integrable_of_hasCompactSupport hc).abs
  have h1 : ∀ j, ∫ k, ‖p k • e j (g * k)‖ ∂μ ≤ (∫ k, |p k| ∂μ) * t j := fun j => by
    rw [← integral_mul_const]
    refine integral_mono (integrable_conv hp hc (he j) g).norm (hi.mul_const _) fun k => ?_
    change ‖p k • e j (g * k)‖ ≤ |p k| * t j
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)
  have h2 : Summable fun j => ∫ k, ‖p k • e j (g * k)‖ ∂μ :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun k => norm_nonneg _) h1 (ht.mul_left _)
  have h3 := integral_tsum_of_summable_integral_norm (μ := μ) (F := fun j k => p k • e j (g * k))
    (fun j => integrable_conv hp hc (he j) g) h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun k => ?_)) h3.symm
  exact ((Summable.of_norm_bounded ht fun j => hb j (g * k)).tsum_const_smul (p k)).symm

/-- **An equivariant function that is equal to its average.** -/
theorem exists_conv_eq [Countable Γ] (hd : DiscreteTopology Γ) (D : Domain μ Γ)
    (hD : IsCompact (closure D.carrier)) (hb : ∀ γ δ, b (γ * δ) = π γ (b δ) + b γ) {p : G → ℝ}
    (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1)
    {r c : ℝ} (hr : 1 ≤ r) (hc1 : c < 1)
    (hcon : ∀ u : G → E, Continuous u → (∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g)) →
      ∫ g in D.carrier, ‖conv μ p u g‖ ^ r ∂μ ≤ c * ∫ g in D.carrier, ‖u g‖ ^ r ∂μ) :
    ∃ u : G → E, Continuous u ∧ (∀ (γ : Γ) (g : G), u (γ • g) = π γ (u g) + b γ) ∧
      ∀ g, conv μ p u g = u g := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  obtain ⟨u₀, hu₀, hi₀⟩ := exists_start (π := π) (b := b) hd D hD hb
  obtain ⟨C, hC0, hC⟩ := exists_conv_le (μ := μ) hd D hD hp hc
  -- the terms of the series
  obtain ⟨e, he0, hes⟩ : ∃ e : ℕ → G → E, (∀ g, e 0 g = conv μ p u₀ g - u₀ g) ∧
      ∀ j, e (j + 1) = conv μ p (e j) :=
    ⟨fun j => (conv μ p)^[j] fun g => conv μ p u₀ g - u₀ g, fun _ => rfl, fun j =>
      Function.iterate_succ_apply' _ _ _⟩
  have he0' : e 0 = fun g => conv μ p u₀ g - u₀ g := funext he0
  have hec : ∀ j, Continuous (e j) := fun j => by
    induction j with
    | zero =>
      rw [he0']
      exact (continuous_conv hp hc hu₀).sub hu₀
    | succ j ih =>
      rw [hes]
      exact continuous_conv hp hc ih
  have hei : ∀ j (γ : Γ) (g : G), e j (γ • g) = π γ (e j g) := fun j => by
    induction j with
    | zero =>
      intro γ g
      have h1 : conv μ p u₀ (γ • g) = π γ (conv μ p u₀ g) + (∫ k, p k ∂μ) • b γ :=
        conv_affine hp hc hu₀ fun k => (congrArg u₀ (mul_assoc (γ : G) g k)).trans (hi₀ γ (g * k))
      rw [he0, he0, h1, hi₀, hp1, one_smul, map_sub]
      abel
    | succ j ih =>
      intro γ g
      rw [hes]
      exact conv_equiv p fun k => (congrArg (e j) (mul_assoc (γ : G) g k)).trans (ih γ (g * k))
  have hen : ∀ j (γ : Γ) (g : G), ‖e j (γ • g)‖ = ‖e j g‖ := fun j γ g => by
    rw [hei, LinearIsometryEquiv.norm_map]
  -- the integrals decay
  obtain ⟨c', hc', hc0, hc1'⟩ : ∃ c' : ℝ, c ≤ c' ∧ 0 < c' ∧ c' < 1 :=
    ⟨max c (1 / 2), le_max_left _ _, lt_max_of_lt_right (by norm_num), max_lt hc1 (by norm_num)⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ g in D.carrier, ‖e 0 g‖ ^ r ∂μ := ⟨_, rfl⟩
  have hA0 : ∀ j, 0 ≤ ∫ g in D.carrier, ‖e j g‖ ^ r ∂μ := fun j =>
    integral_nonneg fun g => Real.rpow_nonneg (norm_nonneg _) r
  have hdec : ∀ j, ∫ g in D.carrier, ‖e j g‖ ^ r ∂μ ≤ c' ^ j * A := fun j => by
    induction j with
    | zero => rw [pow_zero, one_mul, hA]
    | succ j ih =>
      rw [hes, pow_succ']
      calc ∫ g in D.carrier, ‖conv μ p (e j) g‖ ^ r ∂μ
          ≤ c * ∫ g in D.carrier, ‖e j g‖ ^ r ∂μ := hcon (e j) (hec j) (hei j)
        _ ≤ c' * (c' ^ j * A) := mul_le_mul hc' ih (hA0 j) hc0.le
        _ = c' * c' ^ j * A := (mul_assoc _ _ _).symm
  obtain ⟨V, hV⟩ : ∃ V, V = μ.real D.carrier := ⟨_, rfl⟩
  have hV' : (μ.restrict D.carrier).real Set.univ = V := by
    rw [hV, measureReal_def, measureReal_def, Measure.restrict_apply_univ]
  obtain ⟨s, hs⟩ : ∃ s, s = c' ^ (1 / r) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.rpow_pos_of_pos hc0 _
  have hs1 : s < 1 := by
    rw [hs]
    exact Real.rpow_lt_one hc0.le hc1' (one_div_pos.2 (zero_lt_one.trans_le hr))
  have hint : ∀ j, ∫ g in D.carrier, ‖e j g‖ ∂μ ≤ (V + A) * s ^ j := fun j => by
    rw [hs]
    refine le_of_forall_split hc0 hr j fun l hl => ?_
    have i1 : IntegrableOn (fun g => ‖e j g‖ ^ r) D.carrier μ :=
      integrableOn_domain D hD ((hec j).norm.rpow_const fun _ => Or.inr hr0)
    calc ∫ g in D.carrier, ‖e j g‖ ∂μ
        ≤ ∫ g in D.carrier, (l + l ^ (1 - r) * ‖e j g‖ ^ r) ∂μ :=
          integral_mono (integrableOn_domain D hD (hec j).norm)
            ((integrable_const l).add (i1.const_mul _)) fun g => le_add_rpow (norm_nonneg _) hl hr
      _ = l * V + l ^ (1 - r) * ∫ g in D.carrier, ‖e j g‖ ^ r ∂μ := by
          rw [integral_add (integrable_const l) (i1.const_mul _), integral_const_mul,
            integral_const, smul_eq_mul, hV', mul_comm l]
      _ ≤ l * V + l ^ (1 - r) * (c' ^ j * A) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdec j) (Real.rpow_nonneg hl.le _))
  -- the terms decay uniformly
  obtain ⟨C₀, hC₀⟩ := exists_bound D hD (hec 0) (hen 0)
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 1)
  have hVA : 0 ≤ V + A := by
    rw [hV, hA]
    exact add_nonneg measureReal_nonneg (hA0 0)
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ + C * (V + A) / s := ⟨_, rfl⟩
  have hbd : ∀ j g, ‖e j g‖ ≤ K * s ^ j := fun j g => by
    rcases j with _ | j
    · rw [pow_zero, mul_one, hK]
      exact (hC₀ g).trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hC0 hVA) hs0.le))
    · rw [hes]
      calc ‖conv μ p (e j) g‖ ≤ conv μ p (fun x => ‖e j x‖) g :=
            norm_conv_le_conv hp hc h0 (hec j) g
        _ ≤ C * ∫ x in D.carrier, ‖e j x‖ ∂μ :=
            hC _ (hec j).norm (fun _ => norm_nonneg _) (hen j) g
        _ ≤ C * ((V + A) * s ^ j) := mul_le_mul_of_nonneg_left (hint j) hC0
        _ = C * (V + A) / s * s ^ (j + 1) := by
            rw [pow_succ', div_mul_eq_mul_div, eq_div_iff hs0.ne']
            ring
        _ ≤ K * s ^ (j + 1) := by
            rw [hK]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀') (pow_pos hs0 _).le
  have hsum : Summable fun j => K * s ^ j := (summable_geometric_of_lt_one hs0.le hs1).mul_left K
  have hsg : ∀ g, Summable fun j => e j g := fun g => Summable.of_norm_bounded hsum fun j => hbd j g
  have hwc : Continuous fun g => ∑' j, e j g := continuous_tsum hec hsum hbd
  refine ⟨fun g => u₀ g + ∑' j, e j g, hu₀.add hwc, fun γ g => ?_, fun g => ?_⟩
  · have h1 : ∑' j, e j (γ • g) = π γ (∑' j, e j g) := by
      simp only [hei]
      exact ((π γ).toContinuousLinearEquiv.map_tsum).symm
    change u₀ (γ • g) + ∑' j, e j (γ • g) = π γ (u₀ g + ∑' j, e j g) + b γ
    rw [h1, hi₀, map_add]
    abel
  · have h1 : conv μ p (fun x => u₀ x + ∑' j, e j x) g =
        conv μ p u₀ g + conv μ p (fun x => ∑' j, e j x) g := by
      rw [conv, conv, conv, ← integral_add (integrable_conv hp hc hu₀ g)
        (integrable_conv hp hc hwc g)]
      exact integral_congr_ae (ae_of_all _ fun k => smul_add _ _ _)
    have h2 : conv μ p (fun x => ∑' j, e j x) g = ∑' j, e (j + 1) g := by
      rw [conv_tsum hp hc hec hsum hbd]
      simp only [hes]
    have h3 := (hsg g).tsum_eq_zero_add
    change conv μ p (fun x => u₀ x + ∑' j, e j x) g = u₀ g + ∑' j, e j g
    rw [h1, h2, h3, he0]
    abel

end HyperbolicLatticeCouplings.Lib.Taut.Lr
