/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Statement
public import BergelsonQuestion118.Averages.RandomWalk
public import BergelsonQuestion118.Averages.Step

/-!
# Algebras of functions on which there is exactly one invariant mean

Let `ν N` be probability measures on a countable group. If the averages of a bounded function `φ`
over the translates of `ν N` converge uniformly to a constant `c`, both from the left and from the
right (`HasMean`), then every left invariant mean and every right invariant mean takes the value `c`
on `φ`. For by such an average, which is a finite convex combination of translates up to a small
error, `φ` becomes nearly constant.

So on an algebra of functions that all have this property, there is exactly one left invariant mean
and exactly one right invariant mean, and they are the same (`existsUnique_left`,
`exists_two_sided`).

The group is written as `G`, with an isomorphism `e : Γ ≃* G` from a group `Γ` that carries the
measures. In the application `Γ` is a copy of `G` in another universe.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace BergelsonQuestion118

open GroupApproximation

open MultipleAverages (ConvTo exists_finset_compl norm_integral_sub_sum_le)

universe u

/-! ### Averages that converge uniformly -/

section Averages

variable {Γ : Type u} [Group Γ] [MeasurableSpace Γ] {ν : ℕ → Measure Γ}

lemma convTo_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Γ → E} {c c' : E}
    (h : ConvTo ν w c) (h' : ConvTo ν w c') : c = c' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, h1, h2⟩ := ((h (ε / 2) (by positivity)).and (h' (ε / 2) (by positivity))).exists
  have t := dist_triangle_left c c' (∫ g, w (1 * g) ∂ν N)
  rw [dist_eq_norm (∫ g, w (1 * g) ∂ν N) c, dist_eq_norm (∫ g, w (1 * g) ∂ν N) c'] at t
  linarith [h1 1, h2 1]

lemma convTo_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Γ → E} {c : E}
    (h : ConvTo ν w c) (a : Γ) : ConvTo ν (fun g => w (a * g)) c := by
  intro ε hε
  refine (h ε hε).mono fun N hN x => ?_
  have h1 := hN (a * x)
  simp only [mul_assoc] at h1
  exact h1

variable [Countable Γ] [MeasurableSingletonClass Γ] {𝕜 : Type*} [RCLike 𝕜]

/-- Finite sums in place of the averages, up to a small error. -/
lemma exists_finite_average (hν : ∀ N, IsProbabilityMeasure (ν N)) {w : Γ → 𝕜} {c : 𝕜} {C : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ C) (h : ConvTo ν w c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Γ) (β : Γ → ℝ), |1 - ∑ b ∈ S, β b| ≤ ε ∧
      ∀ x, ‖(∑ b ∈ S, (β b : 𝕜) * w (x * b)) - c‖ ≤ ε := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hw 1)
  obtain ⟨N, hN⟩ := (h (ε / 2) (by positivity)).exists
  haveI := hν N
  obtain ⟨S, hS⟩ := exists_finset_compl (ν N) (show 0 < ε / (2 * (C + 1)) by positivity)
  have h1 : ε / (2 * (C + 1)) ≤ ε := div_le_self hε.le (by linarith)
  have h2 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨S, fun b => (ν N).real {b}, ?_, fun x => ?_⟩
  · have h3 : ‖(∫ _ : Γ, (1 : ℝ) ∂ν N) - ∑ b ∈ S, (ν N).real {b} • (1 : ℝ)‖
        ≤ 1 * (ν N).real (S : Set Γ)ᶜ :=
      norm_integral_sub_sum_le (ν N) S (w := fun _ => (1 : ℝ)) (C := 1) fun _ => by simp
    have e1 : ∫ _ : Γ, (1 : ℝ) ∂ν N = 1 := by simp
    rw [e1] at h3
    simp only [smul_eq_mul, mul_one, one_mul] at h3
    exact h3.trans (hS.trans h1)
  · have h3 : ‖(∫ b, w (x * b) ∂ν N) - ∑ b ∈ S, (ν N).real {b} • w (x * b)‖
        ≤ C * (ν N).real (S : Set Γ)ᶜ :=
      norm_integral_sub_sum_le (ν N) S (w := fun b => w (x * b)) (C := C) fun b => hw (x * b)
    have h4 : ‖(∫ b, w (x * b) ∂ν N) - c‖ ≤ ε / 2 := hN x
    have e1 : ∑ b ∈ S, (((ν N).real {b} : ℝ) : 𝕜) * w (x * b)
        = ∑ b ∈ S, (ν N).real {b} • w (x * b) :=
      Finset.sum_congr rfl fun b _ => (RCLike.real_smul_eq_coe_mul _ _).symm
    have t := dist_triangle_left (∑ b ∈ S, (ν N).real {b} • w (x * b)) c (∫ b, w (x * b) ∂ν N)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at t
    have h5 : C * (ν N).real (S : Set Γ)ᶜ ≤ ε / 2 := (mul_le_mul_of_nonneg_left hS hC).trans h2
    change ‖(∑ b ∈ S, (((ν N).real {b} : ℝ) : 𝕜) * w (x * b)) - c‖ ≤ ε
    rw [e1]
    linarith

end Averages

/-! ### Functions that have a mean -/

section HasMean

variable {Γ : Type u} [Group Γ] [MeasurableSpace Γ] {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G]

/-- The averages of the bounded function `φ` over the translates of the measures `ν N` converge to
`c` uniformly, from both sides. -/
structure HasMean (e : Γ ≃* G) (ν : ℕ → Measure Γ) (φ : G → 𝕜) (c : 𝕜) : Prop where
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  right : ConvTo ν (fun g => φ (e g)) c
  left : ConvTo ν (fun g => φ (e g)⁻¹) c

variable {e : Γ ≃* G} {ν : ℕ → Measure Γ}

/-- The mean of a nonnegative function is nonnegative. -/
lemma HasMean.nonneg {φ : G → 𝕜} {c : 𝕜} (h : HasMean e ν φ c) (h0 : ∀ g, 0 ≤ φ g) : 0 ≤ c := by
  have key : ∀ ε > 0, -ε ≤ RCLike.re c ∧ |RCLike.im c| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (h.right ε hε).exists
    have h1 : ‖(∫ g, φ (e (1 * g)) ∂ν N) - c‖ ≤ ε := hN 1
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∫ g, RCLike.re (φ (e (1 * g))) ∂ν N := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      exact integral_nonneg fun g => (RCLike.nonneg_iff.1 (h0 _)).1
    have e1 : ∫ g, φ (e (1 * g)) ∂ν N = (r : 𝕜) := by
      rw [hr, ← integral_ofReal]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      have h2 := RCLike.re_add_im (φ (e (1 * g)))
      rw [(RCLike.nonneg_iff.1 (h0 (e (1 * g)))).2, RCLike.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.symm
    rw [e1] at h1
    have h2 := (RCLike.abs_re_le_norm ((r : 𝕜) - c)).trans h1
    have h3 := (RCLike.abs_im_le_norm ((r : 𝕜) - c)).trans h1
    rw [map_sub, RCLike.ofReal_re] at h2
    rw [map_sub, RCLike.ofReal_im, zero_sub, abs_neg] at h3
    exact ⟨by linarith [(abs_le.1 h2).2], h3⟩
  rw [RCLike.nonneg_iff]
  constructor
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).1]
  · refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    exact (key ε hε).2

/-- If `φ` and its left translate have means, the means are equal. -/
lemma HasMean.eq_of_left {φ ψ : G → 𝕜} {c d : 𝕜} (hφ : HasMean e ν φ c) (hψ : HasMean e ν ψ d)
    (a : G) (h : ∀ g, ψ g = φ (a * g)) : d = c := by
  refine convTo_unique hψ.right ?_
  have h1 := convTo_translate hφ.right (e.symm a)
  have e1 : (fun g => ψ (e g)) = fun g => φ (e (e.symm a * g)) := by
    funext g
    rw [h, map_mul, MulEquiv.apply_symm_apply]
  rw [e1]
  exact h1

/-- If `φ` and its right translate have means, the means are equal. -/
lemma HasMean.eq_of_right {φ ψ : G → 𝕜} {c d : 𝕜} (hφ : HasMean e ν φ c) (hψ : HasMean e ν ψ d)
    (a : G) (h : ∀ g, ψ g = φ (g * a)) : d = c := by
  refine convTo_unique hψ.left ?_
  have h1 := convTo_translate hφ.left (e.symm a⁻¹)
  have e1 : (fun g => ψ (e g)⁻¹) = fun g => φ (e (e.symm a⁻¹ * g))⁻¹ := by
    funext g
    rw [h, map_mul, MulEquiv.apply_symm_apply, mul_inv_rev, inv_inv]
  rw [e1]
  exact h1

variable [Countable Γ] [MeasurableSingletonClass Γ]

lemma HasMean.add (hν : ∀ N, IsProbabilityMeasure (ν N)) {φ ψ : G → 𝕜} {c d : 𝕜}
    (hφ : HasMean e ν φ c) (hψ : HasMean e ν ψ d) : HasMean e ν (φ + ψ) (c + d) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  obtain ⟨D, hD⟩ := hψ.bdd
  have b1 : ∃ C, ∀ g, ‖φ (e g)‖ ≤ C := ⟨C, fun g => hC (e g)⟩
  have b2 : ∃ C, ∀ g, ‖ψ (e g)‖ ≤ C := ⟨D, fun g => hD (e g)⟩
  have b3 : ∃ C, ∀ g, ‖φ (e g)⁻¹‖ ≤ C := ⟨C, fun g => hC (e g)⁻¹⟩
  have b4 : ∃ C, ∀ g, ‖ψ (e g)⁻¹‖ ≤ C := ⟨D, fun g => hD (e g)⁻¹⟩
  exact ⟨⟨C + D, fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hD g))⟩,
    hφ.right.add hν b1 b2 hψ.right, hφ.left.add hν b3 b4 hψ.left⟩

lemma HasMean.smul (hν : ∀ N, IsProbabilityMeasure (ν N)) {φ : G → 𝕜} {c : 𝕜} (a : 𝕜)
    (hφ : HasMean e ν φ c) : HasMean e ν (a • φ) (a * c) := by
  obtain ⟨C, hC⟩ := hφ.bdd
  have b1 : ∃ C, ∀ g, ‖φ (e g)‖ ≤ C := ⟨C, fun g => hC (e g)⟩
  have b2 : ∃ C, ∀ g, ‖φ (e g)⁻¹‖ ≤ C := ⟨C, fun g => hC (e g)⁻¹⟩
  have h1 := hφ.right.clm hν b1 (ContinuousLinearMap.mul ℝ 𝕜 a)
  have h2 := hφ.left.clm hν b2 (ContinuousLinearMap.mul ℝ 𝕜 a)
  simp only [ContinuousLinearMap.mul_apply'] at h1 h2
  refine ⟨⟨‖a‖ * C, fun g => ?_⟩, h1, h2⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg a)

lemma HasMean.zero (hν : ∀ N, IsProbabilityMeasure (ν N)) : HasMean e ν (0 : G → 𝕜) 0 :=
  ⟨⟨0, fun _ => by simp⟩, MultipleAverages.convTo_const hν 0,
    MultipleAverages.convTo_const hν 0⟩

/-- A real function with averages that converge from both sides, as a function with values
in `𝕜`. -/
lemma HasMean.ofReal (hν : ∀ N, IsProbabilityMeasure (ν N)) {φ : Γ → ℝ} {c C : ℝ}
    (hC : ∀ g, |φ g| ≤ C) (h1 : ConvTo ν φ c) (h2 : ConvTo ν (fun g => φ g⁻¹) c) {ψ : G → 𝕜}
    (hψ : ∀ g, ψ (e g) = (φ g : 𝕜)) : HasMean e ν ψ (c : 𝕜) := by
  have b1 : ∃ C, ∀ g, ‖φ g‖ ≤ C := ⟨C, hC⟩
  have b2 : ∃ C, ∀ g, ‖φ g⁻¹‖ ≤ C := ⟨C, fun g => hC g⁻¹⟩
  have h3 := h1.clm hν b1 (RCLike.ofRealCLM (K := 𝕜))
  have h4 := h2.clm hν b2 (RCLike.ofRealCLM (K := 𝕜))
  simp only [RCLike.ofRealCLM_apply] at h3 h4
  have hψ' : ∀ g, ψ (e g)⁻¹ = (φ g⁻¹ : 𝕜) := fun g => by rw [← map_inv, hψ]
  refine ⟨⟨C, fun g => ?_⟩, ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := e.surjective g
    rw [hψ, RCLike.norm_ofReal]
    exact hC g
  · simp only [hψ]
    exact h3
  · simp only [hψ']
    exact h4

end HasMean

/-! ### Means are bounded -/

section Bounded

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] {𝒜 : Subalgebra 𝕜 (G → 𝕜)}

/-- A mean of a function with real values between `-δ` and `δ` lies between `-δ` and `δ`. -/
lemma IsMean.norm_le_of_real {m : 𝒜 →ₗ[𝕜] 𝕜} (hm : IsMean m) {ρ : 𝒜} {r : G → ℝ} {δ : ℝ}
    (hρ : ∀ g, (ρ : G → 𝕜) g = (r g : 𝕜)) (hr : ∀ g, |r g| ≤ δ) : ‖m ρ‖ ≤ δ := by
  have hp : 0 ≤ m ((δ : 𝕜) • (1 : 𝒜) - ρ) := hm.nonneg _ fun g => by
    change (0 : 𝕜) ≤ (δ : 𝕜) * 1 - (ρ : G → 𝕜) g
    rw [hρ, mul_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg]
    linarith [(abs_le.1 (hr g)).2]
  have hq : 0 ≤ m ((δ : 𝕜) • (1 : 𝒜) + ρ) := hm.nonneg _ fun g => by
    change (0 : 𝕜) ≤ (δ : 𝕜) * 1 + (ρ : G → 𝕜) g
    rw [hρ, mul_one, ← RCLike.ofReal_add, RCLike.ofReal_nonneg]
    linarith [(abs_le.1 (hr g)).1]
  rw [map_sub, map_smul, hm.map_one, smul_eq_mul, mul_one] at hp
  rw [map_add, map_smul, hm.map_one, smul_eq_mul, mul_one] at hq
  obtain ⟨p1, p2⟩ := RCLike.nonneg_iff.1 hp
  obtain ⟨q1, -⟩ := RCLike.nonneg_iff.1 hq
  rw [map_sub, RCLike.ofReal_re] at p1
  rw [map_sub, RCLike.ofReal_im, zero_sub, neg_eq_zero] at p2
  rw [map_add, RCLike.ofReal_re] at q1
  have h2 := RCLike.re_add_im (m ρ)
  rw [p2, RCLike.ofReal_zero, zero_mul, add_zero] at h2
  rw [← h2, RCLike.norm_ofReal, abs_le]
  constructor <;> linarith

/-- On an algebra that is closed under complex conjugation, a mean is at most twice as large as the
function. -/
lemma IsMean.norm_le {m : 𝒜 →ₗ[𝕜] 𝕜} (hm : IsMean m)
    (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜) {χ : 𝒜} {δ : ℝ}
    (hχ : ∀ g, ‖(χ : G → 𝕜) g‖ ≤ δ) : ‖m χ‖ ≤ 2 * δ := by
  have m1 : (fun g => ((RCLike.re ((χ : G → 𝕜) g) : ℝ) : 𝕜)) ∈ 𝒜 := by
    have h1 : (fun g => ((RCLike.re ((χ : G → 𝕜) g) : ℝ) : 𝕜))
        = (2 : 𝕜)⁻¹ • ((χ : G → 𝕜) + fun g => conj ((χ : G → 𝕜) g)) := by
      funext g
      rw [RCLike.re_eq_add_conj]
      change _ = (2 : 𝕜)⁻¹ * ((χ : G → 𝕜) g + conj ((χ : G → 𝕜) g))
      ring
    rw [h1]
    exact 𝒜.smul_mem (add_mem χ.2 (hconj _ χ.2)) _
  have m2 : (fun g => ((RCLike.im ((χ : G → 𝕜) g) : ℝ) : 𝕜)) ∈ 𝒜 := by
    have h1 : (fun g => ((RCLike.im ((χ : G → 𝕜) g) : ℝ) : 𝕜))
        = (RCLike.I / 2 : 𝕜) • ((fun g => conj ((χ : G → 𝕜) g)) + (-1 : 𝕜) • (χ : G → 𝕜)) := by
      funext g
      rw [RCLike.im_eq_conj_sub]
      change _ = (RCLike.I / 2 : 𝕜) * (conj ((χ : G → 𝕜) g) + (-1 : 𝕜) * (χ : G → 𝕜) g)
      ring
    rw [h1]
    exact 𝒜.smul_mem (add_mem (hconj _ χ.2) (𝒜.smul_mem χ.2 _)) _
  obtain ⟨χ₁, h1⟩ : ∃ χ₁ : 𝒜, ∀ g, (χ₁ : G → 𝕜) g = ((RCLike.re ((χ : G → 𝕜) g) : ℝ) : 𝕜) :=
    ⟨⟨_, m1⟩, fun _ => rfl⟩
  obtain ⟨χ₂, h2⟩ : ∃ χ₂ : 𝒜, ∀ g, (χ₂ : G → 𝕜) g = ((RCLike.im ((χ : G → 𝕜) g) : ℝ) : 𝕜) :=
    ⟨⟨_, m2⟩, fun _ => rfl⟩
  have h3 : χ = χ₁ + (RCLike.I : 𝕜) • χ₂ := by
    refine Subtype.ext (funext fun g => ?_)
    change (χ : G → 𝕜) g = (χ₁ : G → 𝕜) g + RCLike.I * (χ₂ : G → 𝕜) g
    rw [h1, h2, mul_comm (RCLike.I : 𝕜)]
    exact (RCLike.re_add_im _).symm
  have b1 : ‖m χ₁‖ ≤ δ := hm.norm_le_of_real h1 fun g => (RCLike.abs_re_le_norm _).trans (hχ g)
  have b2 : ‖m χ₂‖ ≤ δ := hm.norm_le_of_real h2 fun g => (RCLike.abs_im_le_norm _).trans (hχ g)
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rcases eq_or_ne (RCLike.I : 𝕜) 0 with h | h
    · rw [h, norm_zero]
      exact zero_le_one
    · exact (RCLike.norm_I_of_ne_zero h).le
  rw [h3, map_add, map_smul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have b3 : ‖(RCLike.I : 𝕜)‖ * ‖m χ₂‖ ≤ 1 * ‖m χ₂‖ := mul_le_mul_of_nonneg_right hI (norm_nonneg _)
  linarith

/-- If finite combinations of functions with the same mean as `φ` are nearly equal to the constant
`c`, then the mean of `φ` is `c`. -/
lemma IsMean.eq_of_averages {ι : Type*} {m : 𝒜 →ₗ[𝕜] 𝕜} (hm : IsMean m)
    (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜) (φ : 𝒜) {c : 𝕜}
    (H : ∀ δ > 0, ∃ (S : Finset ι) (β : ι → ℝ) (t : ι → 𝒜), |1 - ∑ b ∈ S, β b| ≤ δ ∧
      (∀ b, m (t b) = m φ) ∧ ∀ g, ‖(∑ b ∈ S, (β b : 𝕜) * (t b : G → 𝕜) g) - c‖ ≤ δ) :
    m φ = c := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, 2 * δ + δ * ‖m φ‖ ≤ ε := by
    refine ⟨ε / (2 + ‖m φ‖), by positivity, le_of_eq ?_⟩
    have h1 : ε / (2 + ‖m φ‖) * (2 + ‖m φ‖) = ε := div_mul_cancel₀ ε (by positivity)
    rw [mul_add] at h1
    linarith
  obtain ⟨S, β, t, hβ, ht, hS⟩ := H δ hδ0
  obtain ⟨χ, hχ⟩ : ∃ χ : 𝒜, χ = (∑ b ∈ S, (β b : 𝕜) • t b) - c • (1 : 𝒜) := ⟨_, rfl⟩
  have h1 : ∀ g, ‖(χ : G → 𝕜) g‖ ≤ δ := by
    intro g
    obtain ⟨ev, hev⟩ : ∃ ev : 𝒜 →ₗ[𝕜] 𝕜, ∀ a : 𝒜, ev a = (a : G → 𝕜) g :=
      ⟨{ toFun := fun a => (a : G → 𝕜) g
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
    have h2 : c • ev 1 = c := by
      rw [hev]
      exact mul_one c
    have h3 : ev χ = (∑ b ∈ S, (β b : 𝕜) * (t b : G → 𝕜) g) - c := by
      rw [hχ, map_sub, map_sum, map_smul, h2]
      refine congrArg (· - c) (Finset.sum_congr rfl fun b _ => ?_)
      rw [map_smul, hev, smul_eq_mul]
    rw [← hev, h3]
    exact hS g
  have h2 : m χ = ((∑ b ∈ S, β b : ℝ) : 𝕜) * m φ - c := by
    have h6 : m χ = (∑ b ∈ S, (β b : 𝕜) * m φ) - c := by
      rw [hχ, map_sub, map_sum, map_smul, hm.map_one, smul_eq_mul, mul_one]
      refine congrArg (· - c) (Finset.sum_congr rfl fun b _ => ?_)
      rw [map_smul, ht, smul_eq_mul]
    rw [h6, ← Finset.sum_mul, RCLike.ofReal_sum]
  have h3 : m φ - c = m χ + ((1 - ∑ b ∈ S, β b : ℝ) : 𝕜) * m φ := by
    rw [h2, RCLike.ofReal_sub, RCLike.ofReal_one]
    ring
  rw [dist_eq_norm, h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_ofReal]
  have h4 := hm.norm_le hconj h1
  have h5 := mul_le_mul_of_nonneg_right hβ (norm_nonneg (m φ))
  linarith

end Bounded

/-! ### Exactly one invariant mean -/

section Unique

variable {Γ : Type u} [Group Γ] [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] {𝒜 : Subalgebra 𝕜 (G → 𝕜)}
variable {e : Γ ≃* G} {ν : ℕ → Measure Γ}

/-- The value of a left invariant mean. -/
lemma IsLeftInvariantMean.eq (hν : ∀ N, IsProbabilityMeasure (ν N)) {m : 𝒜 →ₗ[𝕜] 𝕜}
    (hm : IsLeftInvariantMean m) (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜)
    (hleft : ∀ (a : G), ∀ φ ∈ 𝒜, (fun g => φ (a * g)) ∈ 𝒜) (φ : 𝒜) {c : 𝕜}
    (h : HasMean e ν (φ : G → 𝕜) c) : m φ = c := by
  obtain ⟨C, hC⟩ := h.bdd
  refine hm.toIsMean.eq_of_averages (ι := Γ) hconj φ fun δ hδ => ?_
  obtain ⟨S, β, h1, h2⟩ := exists_finite_average hν (w := fun g => (φ : G → 𝕜) (e g)⁻¹)
    (fun g => hC (e g)⁻¹) h.left hδ
  refine ⟨S, β, fun b => ⟨_, hleft (e b)⁻¹ _ φ.2⟩, h1,
    fun b => hm.invariant (e b)⁻¹ φ _ fun g => rfl, fun g => ?_⟩
  have h3 := h2 (e.symm g⁻¹)
  have h4 : ∀ b, (e (e.symm g⁻¹ * b))⁻¹ = (e b)⁻¹ * g := fun b => by
    rw [map_mul, MulEquiv.apply_symm_apply, mul_inv_rev, inv_inv]
  simp only [h4] at h3
  exact h3

/-- The value of a right invariant mean. -/
lemma IsRightInvariantMean.eq (hν : ∀ N, IsProbabilityMeasure (ν N)) {m : 𝒜 →ₗ[𝕜] 𝕜}
    (hm : IsRightInvariantMean m) (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜)
    (hright : ∀ (a : G), ∀ φ ∈ 𝒜, (fun g => φ (g * a)) ∈ 𝒜) (φ : 𝒜) {c : 𝕜}
    (h : HasMean e ν (φ : G → 𝕜) c) : m φ = c := by
  obtain ⟨C, hC⟩ := h.bdd
  refine hm.toIsMean.eq_of_averages (ι := Γ) hconj φ fun δ hδ => ?_
  obtain ⟨S, β, h1, h2⟩ := exists_finite_average hν (w := fun g => (φ : G → 𝕜) (e g))
    (fun g => hC (e g)) h.right hδ
  refine ⟨S, β, fun b => ⟨_, hright (e b) _ φ.2⟩, h1,
    fun b => hm.invariant (e b) φ _ fun g => rfl, fun g => ?_⟩
  have h3 := h2 (e.symm g)
  simp only [map_mul, MulEquiv.apply_symm_apply] at h3
  exact h3

/-- If all functions of the algebra have a mean, these means form a mean that is invariant from both
sides. -/
theorem exists_mean (hν : ∀ N, IsProbabilityMeasure (ν N))
    (h𝒜 : ∀ φ ∈ 𝒜, ∃ c, HasMean e ν φ c) :
    ∃ m : 𝒜 →ₗ[𝕜] 𝕜, IsLeftInvariantMean m ∧ IsRightInvariantMean m ∧
      ∀ φ : 𝒜, HasMean e ν (φ : G → 𝕜) (m φ) := by
  choose m hm using fun φ : 𝒜 => h𝒜 φ.1 φ.2
  have h1 : HasMean e ν ((1 : 𝒜) : G → 𝕜) (1 : 𝕜) :=
    ⟨⟨1, fun _ => show ‖(1 : 𝕜)‖ ≤ 1 from le_of_eq norm_one⟩, MultipleAverages.convTo_const hν 1,
      MultipleAverages.convTo_const hν 1⟩
  let M : 𝒜 →ₗ[𝕜] 𝕜 :=
    { toFun := m
      map_add' := fun φ ψ => convTo_unique (hm (φ + ψ)).right ((hm φ).add hν (hm ψ)).right
      map_smul' := fun a φ => convTo_unique (hm (a • φ)).right ((hm φ).smul hν a).right }
  have hM : IsMean M := ⟨convTo_unique (hm 1).right h1.right, fun φ h => (hm φ).nonneg h⟩
  exact ⟨M, ⟨hM, fun a φ ψ h => (hm φ).eq_of_left (hm ψ) a h⟩,
    ⟨hM, fun a φ ψ h => (hm φ).eq_of_right (hm ψ) a h⟩, hm⟩

/-- **Exactly one left invariant mean** on an algebra of functions that have a mean, if the algebra
is closed under complex conjugation and under left translation. -/
theorem existsUnique_left (hν : ∀ N, IsProbabilityMeasure (ν N))
    (h𝒜 : ∀ φ ∈ 𝒜, ∃ c, HasMean e ν φ c) (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜)
    (hleft : ∀ (a : G), ∀ φ ∈ 𝒜, (fun g => φ (a * g)) ∈ 𝒜) :
    ∃! m : 𝒜 →ₗ[𝕜] 𝕜, IsLeftInvariantMean m := by
  obtain ⟨m, hl, -, hm⟩ := exists_mean hν h𝒜
  exact ⟨m, hl, fun m' h' => LinearMap.ext fun φ => h'.eq hν hconj hleft φ (hm φ)⟩

/-- On an algebra that is also closed under right translation, the only left invariant mean is the
only right invariant mean. -/
theorem exists_two_sided (hν : ∀ N, IsProbabilityMeasure (ν N))
    (h𝒜 : ∀ φ ∈ 𝒜, ∃ c, HasMean e ν φ c) (hconj : ∀ φ ∈ 𝒜, (fun g => conj (φ g)) ∈ 𝒜)
    (hleft : ∀ (a : G), ∀ φ ∈ 𝒜, (fun g => φ (a * g)) ∈ 𝒜)
    (hright : ∀ (a : G), ∀ φ ∈ 𝒜, (fun g => φ (g * a)) ∈ 𝒜) :
    ∃ m : 𝒜 →ₗ[𝕜] 𝕜, (∀ m', IsLeftInvariantMean m' ↔ m' = m) ∧
      ∀ m', IsRightInvariantMean m' ↔ m' = m := by
  obtain ⟨m, hl, hr, hm⟩ := exists_mean hν h𝒜
  refine ⟨m, fun m' => ⟨fun h' => ?_, ?_⟩, fun m' => ⟨fun h' => ?_, ?_⟩⟩
  · exact LinearMap.ext fun φ => h'.eq hν hconj hleft φ (hm φ)
  · rintro rfl
    exact hl
  · exact LinearMap.ext fun φ => h'.eq hν hconj hright φ (hm φ)
  · rintro rfl
    exact hr

end Unique

end BergelsonQuestion118
