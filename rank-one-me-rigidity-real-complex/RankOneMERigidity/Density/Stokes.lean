/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Density.Wedge

/-!
# Stokes: exact forms with compact support pair to zero with closed forms

`integral_pair_extDeriv`: if `η` is a smooth `m`-form with compact support and `β` a `C¹` closed
`(m+1)`-form on a space of dimension `2 (m+1)`, then the integral of `pair (dη) β` vanishes.
`integral_pair_extDeriv_pullback`: the same for the pullback `F^* c` of a smooth closed form by a map
`F` that is only `C¹`, by mollification.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Equiv Finset Filter
open scoped Topology ContDiff Convolution

namespace RankOneMERigidity.Lib.Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- A cycle of the positions `q 0, ..., q r` keeps the other positions, and moves `q r` to `q 0`.
Its sign is `(-1) ^ r`. -/
theorem exists_cycle {N p : ℕ} (q : Fin (p + 1) ↪ Fin N) (r : Fin (p + 1)) :
    ∃ π : Perm (Fin N), Perm.sign π = (-1) ^ (r : ℕ) ∧ π (q 0) = q r ∧
      (∀ j : Fin p, π (q j.succ) = q (r.succAbove j)) ∧ ∀ x, x ∉ Set.range q → π x = x := by
  classical
  refine ⟨(Fin.cycleRange r)⁻¹.viaFintypeEmbedding q, ?_, ?_, fun j => ?_, fun x hx => ?_⟩
  · rw [Perm.viaFintypeEmbedding_sign, Perm.sign_inv, Fin.sign_cycleRange]
  · rw [Perm.viaFintypeEmbedding_apply_image]
    exact congrArg q (Fin.cycleRange_symm_zero r)
  · rw [Perm.viaFintypeEmbedding_apply_image]
    exact congrArg q (Fin.cycleRange_symm_succ r j)
  · exact Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx

/-- The integral of the pairing of `dη` with a closed form is zero. -/
theorem integral_pair_extDeriv (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] {η : E → Form E m} {β : E → Form E (m + 1)}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hβ : ContDiff ℝ 1 β)
    (hclosed : ∀ y, extDeriv β y = 0) :
    ∫ y, pair e (extDeriv η y) (β y) ∂μ = 0 := by
  classical
  -- positions of the two blocks
  set q₁ : Fin (m + 1) ↪ Fin ((m + 1) + (m + 1)) := Fin.castAddEmb (m + 1) with hq₁
  set q₂ : Fin ((m + 1) + 1) ↪ Fin ((m + 1) + (m + 1)) :=
    ⟨Fin.cons (α := fun _ => Fin ((m + 1) + (m + 1))) (Fin.castAdd (m + 1) 0)
      (Fin.natAdd (m + 1)), by
      refine Fin.cons_injective_iff.2 ⟨?_, Fin.natAdd_injective _ _⟩
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega⟩ with hq₂
  have q₂0 : q₂ 0 = Fin.castAdd (m + 1) 0 := rfl
  have q₂s : ∀ j : Fin (m + 1), q₂ j.succ = Fin.natAdd (m + 1) j := fun j => rfl
  set t : Perm (Fin ((m + 1) + (m + 1))) → Fin m → E :=
    fun σ j => e (σ (Fin.castAdd (m + 1) j.succ)) with ht
  set u : Perm (Fin ((m + 1) + (m + 1))) → Fin (m + 1) → E :=
    fun σ j => e (σ (Fin.natAdd (m + 1) j)) with hu
  set v0 : Perm (Fin ((m + 1) + (m + 1))) → E := fun σ => e (σ (Fin.castAdd (m + 1) 0)) with hv0
  set f : Perm (Fin ((m + 1) + (m + 1))) → E → ℂ := fun σ y => η y (t σ) with hf
  set g : Perm (Fin ((m + 1) + (m + 1))) → E → ℂ := fun σ y => β y (u σ) with hg
  have hfd : ∀ σ, ContDiff ℝ 1 (f σ) := fun σ =>
    (ContinuousAlternatingMap.apply ℝ E ℂ (t σ)).contDiff.comp hη
  have hgd : ∀ σ, ContDiff ℝ 1 (g σ) := fun σ =>
    (ContinuousAlternatingMap.apply ℝ E ℂ (u σ)).contDiff.comp hβ
  have hfc : ∀ σ, HasCompactSupport (f σ) := fun σ =>
    hηc.comp_left (g := fun A : Form E m => A (t σ)) rfl
  have cont_df : ∀ σ, Continuous fun y => fderiv ℝ (f σ) y (v0 σ) := fun σ =>
    ((hfd σ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cont_dg : ∀ σ, Continuous fun y => fderiv ℝ (g σ) y (v0 σ) := fun σ =>
    ((hgd σ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have int1 : ∀ σ, Integrable (fun y => fderiv ℝ (f σ) y (v0 σ) * g σ y) μ := fun σ =>
    ((cont_df σ).mul (hgd σ).continuous).integrable_of_hasCompactSupport
      (((hfc σ).fderiv_apply ℝ (v0 σ)).mul_right)
  have int2 : ∀ σ, Integrable (fun y => f σ y * fderiv ℝ (g σ) y (v0 σ)) μ := fun σ =>
    ((hfd σ).continuous.mul (cont_dg σ)).integrable_of_hasCompactSupport (hfc σ).mul_right
  have int3 : ∀ σ, Integrable (fun y => f σ y * g σ y) μ := fun σ =>
    ((hfd σ).continuous.mul (hgd σ).continuous).integrable_of_hasCompactSupport (hfc σ).mul_right
  have ibp : ∀ σ, ∫ y, f σ y * fderiv ℝ (g σ) y (v0 σ) ∂μ =
      - ∫ y, fderiv ℝ (f σ) y (v0 σ) * g σ y ∂μ := fun σ =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int1 σ) (int2 σ) (int3 σ)
      (fun y _ => ((hfd σ).differentiable one_ne_zero) y)
      (fun y _ => ((hgd σ).differentiable one_ne_zero) y)
  have sq : ∀ σ : Perm (Fin ((m + 1) + (m + 1))), ∀ n : ℕ,
      ((Perm.sign σ : ℤ) : ℂ) * (-1) ^ n * ((-1) ^ n) = ((Perm.sign σ : ℤ) : ℂ) := by
    intro σ n
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  -- the pairing of `dη` with `β`, after moving the derivative to the first position
  have A : ∀ y, pair e (extDeriv η y) (β y) = ((m + 1 : ℕ) : ℂ) *
      ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * (fderiv ℝ (f σ) y (v0 σ) * g σ y) := by
    intro y
    set T : Fin (m + 1) → Perm (Fin ((m + 1) + (m + 1))) → ℂ := fun r σ =>
      ((Perm.sign σ : ℤ) : ℂ) * ((-1) ^ (r : ℕ) *
        (fderiv ℝ (fun y => η y (r.removeNth fun i => e (σ (Fin.castAdd (m + 1) i)))) y
          (e (σ (Fin.castAdd (m + 1) r))) * g σ y)) with hT
    have h1 : pair e (extDeriv η y) (β y) = ∑ r, ∑ σ, T r σ := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [extDeriv_apply ((hη.differentiable one_ne_zero) y), sum_mul, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [hT, hg, hu, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    have h2 : ∀ r, ∑ σ, T r σ =
        ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * (fderiv ℝ (f σ) y (v0 σ) * g σ y) := by
      intro r
      obtain ⟨π, hs, h0, hsucc, hfix⟩ := exists_cycle q₁ r
      symm
      refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
      -- `σ = σ' * π`
      set σ' := σ * π⁻¹ with hσ'
      have hσ : σ = σ' * π := by rw [hσ', inv_mul_cancel_right]
      have e0 : σ (Fin.castAdd (m + 1) 0) = σ' (Fin.castAdd (m + 1) r) := by
        rw [hσ, Perm.mul_apply]
        exact congrArg σ' h0
      have es : ∀ j : Fin m, σ (Fin.castAdd (m + 1) j.succ) =
          σ' (Fin.castAdd (m + 1) (r.succAbove j)) := by
        intro j
        rw [hσ, Perm.mul_apply]
        exact congrArg σ' (hsucc j)
      have en : ∀ j : Fin (m + 1), σ (Fin.natAdd (m + 1) j) = σ' (Fin.natAdd (m + 1) j) := by
        intro j
        rw [hσ, Perm.mul_apply, hfix]
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp [hq₁] at this
        omega
      have et : t σ = r.removeNth fun i => e (σ' (Fin.castAdd (m + 1) i)) := by
        funext j
        exact congrArg e (es j)
      have eu : u σ = u σ' := by
        funext j
        exact congrArg e (en j)
      have sgn : ((Perm.sign σ : ℤ) : ℂ) = ((Perm.sign σ' : ℤ) : ℂ) * (-1) ^ (r : ℕ) := by
        conv_lhs => rw [hσ]
        rw [Perm.sign_mul, hs]
        push_cast
        ring
      have ev : v0 σ = e (σ' (Fin.castAdd (m + 1) r)) := congrArg e e0
      change ((Perm.sign σ : ℤ) : ℂ) * (fderiv ℝ (f σ) y (v0 σ) * g σ y) = T r σ'
      simp only [hT, hf, hg, et, eu, ev, sgn]
      ring
    rw [h1, sum_congr rfl fun r _ => h2 r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the same sum with the derivative on `β` is zero, since `β` is closed
  have B : ∀ y, ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * (f σ y * fderiv ℝ (g σ) y (v0 σ)) = 0 := by
    intro y
    set S := ∑ σ, ((Perm.sign σ : ℤ) : ℂ) * (f σ y * fderiv ℝ (g σ) y (v0 σ)) with hS
    set x : Perm (Fin ((m + 1) + (m + 1))) → Fin ((m + 1) + 1) → E :=
      fun σ j => e (σ (q₂ j)) with hx
    set T : Fin ((m + 1) + 1) → Perm (Fin ((m + 1) + (m + 1))) → ℂ := fun r σ =>
      ((Perm.sign σ : ℤ) : ℂ) * (f σ y * ((-1) ^ (r : ℕ) *
        fderiv ℝ (fun y => β y (r.removeNth (x σ))) y (x σ r))) with hT
    have h1 : ∑ r, ∑ σ, T r σ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun σ _ => ?_
      have h := congrArg (fun a : Form E ((m + 1) + 1) => a (x σ)) (hclosed y)
      rw [extDeriv_apply ((hβ.differentiable one_ne_zero) y)] at h
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
      simp only [hT]
      rw [← mul_sum, ← mul_sum, h, mul_zero, mul_zero]
    have h2 : ∀ r, ∑ σ, T r σ = S := by
      intro r
      obtain ⟨π, hs, h0, hsucc, hfix⟩ := exists_cycle q₂ r
      rw [hS]
      symm
      refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
      set σ' := σ * π⁻¹ with hσ'
      have hσ : σ = σ' * π := by rw [hσ', inv_mul_cancel_right]
      have e0 : σ (Fin.castAdd (m + 1) 0) = σ' (q₂ r) := by
        rw [hσ, Perm.mul_apply, ← q₂0, h0]
      have es : ∀ j : Fin (m + 1), σ (Fin.natAdd (m + 1) j) = σ' (q₂ (r.succAbove j)) := by
        intro j
        rw [hσ, Perm.mul_apply, ← q₂s, hsucc]
      have et : t σ = t σ' := by
        funext j
        refine congrArg e ?_
        rw [hσ, Perm.mul_apply, hfix]
        rintro ⟨i, hi⟩
        refine Fin.cases ?_ (fun i => ?_) i hi
        · intro hi
          have := congrArg Fin.val hi
          simp [q₂0] at this
        · intro hi
          have := congrArg Fin.val hi
          simp [q₂s] at this
          omega
      have eu : u σ = r.removeNth (x σ') := by
        funext j
        exact congrArg e (es j)
      have sgn : ((Perm.sign σ : ℤ) : ℂ) = ((Perm.sign σ' : ℤ) : ℂ) * (-1) ^ (r : ℕ) := by
        conv_lhs => rw [hσ]
        rw [Perm.sign_mul, hs]
        push_cast
        ring
      have ev : v0 σ = x σ' r := congrArg e e0
      change ((Perm.sign σ : ℤ) : ℂ) * (f σ y * fderiv ℝ (g σ) y (v0 σ)) = T r σ'
      simp only [hT, hf, hg, et, eu, ev, sgn]
      ring
    rw [sum_congr rfl fun r _ => h2 r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have i1 : ∀ σ ∈ (univ : Finset (Perm (Fin ((m + 1) + (m + 1))))), Integrable (fun y =>
      ((Perm.sign σ : ℤ) : ℂ) * (fderiv ℝ (f σ) y (v0 σ) * g σ y)) μ :=
    fun σ _ => (int1 σ).const_mul _
  have i2 : ∀ σ ∈ (univ : Finset (Perm (Fin ((m + 1) + (m + 1))))), Integrable (fun y =>
      ((Perm.sign σ : ℤ) : ℂ) * (f σ y * fderiv ℝ (g σ) y (v0 σ))) μ :=
    fun σ _ => (int2 σ).const_mul _
  have C : ∑ σ, ∫ y, ((Perm.sign σ : ℤ) : ℂ) * (fderiv ℝ (f σ) y (v0 σ) * g σ y) ∂μ = 0 := by
    have h : ∑ σ, ∫ y, ((Perm.sign σ : ℤ) : ℂ) * (f σ y * fderiv ℝ (g σ) y (v0 σ)) ∂μ = 0 := by
      rw [← integral_finsetSum _ i2]
      simp only [B, integral_zero]
    simp only [integral_const_mul, ibp, mul_neg, sum_neg_distrib, neg_eq_zero] at h
    simpa only [integral_const_mul] using h
  simp only [A]
  rw [integral_const_mul, integral_finsetSum _ i1, C, mul_zero]

/-- The same for the pullback of a smooth closed form by a `C¹` map. -/
theorem integral_pair_extDeriv_pullback (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] {η : E → Form E m} {c : E → Form E (m + 1)} {F : E → E}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hc : ContDiff ℝ ∞ c)
    (hclosed : ∀ y, extDeriv c y = 0) (hF : ContDiff ℝ 1 F) :
    ∫ y, pair e (extDeriv η y) ((c (F y)).compContinuousLinearMap (fderiv ℝ F y)) ∂μ = 0 := by
  -- `F` with compact support, unchanged near the support of `η`
  obtain ⟨R, hR0, hR⟩ := (hηc.isCompact.isBounded).subset_closedBall_lt 0 (0 : E)
  set χ : ContDiffBump (0 : E) := ⟨R + 2, R + 3, by linarith, by linarith⟩ with hχ
  set G : E → E := fun y => χ y • F y with hG
  have hGd : ContDiff ℝ 1 G := χ.contDiff.smul hF
  have hGc : HasCompactSupport G := χ.hasCompactSupport.smul_right
  have hGF : ∀ y ∈ Metric.ball (0 : E) (R + 2), G y = F y := by
    intro y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [hG, h1, one_smul]
  have hGF' : ∀ y ∈ tsupport η, fderiv ℝ G y = fderiv ℝ F y := by
    intro y hy
    refine Filter.EventuallyEq.fderiv_eq ?_
    have h1 : y ∈ Metric.ball (0 : E) (R + 2) :=
      Metric.closedBall_subset_ball (by linarith) (hR hy)
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with z hz using hGF z hz
  -- mollification
  set ρ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩ with hρ
  have hρ0 : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Gn : ℕ → E → E := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G with hGn
  set DG : E → E →L[ℝ] E := fderiv ℝ G with hDG
  have hDGc : Continuous DG := hGd.continuous_fderiv one_ne_zero
  have hDGs : HasCompactSupport DG := hGc.fderiv ℝ
  have hGns : ∀ n, ContDiff ℝ ∞ (Gn n) := fun n =>
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hGd.continuous.locallyIntegrable
  set Dn : ℕ → E → E →L[ℝ] E := fun n y => fderiv ℝ (Gn n) y with hDn
  have hDnconv : ∀ n y, Dn n y =
      ((ρ n).normed μ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, μ] DG) y := fun n y =>
    (hGc.hasFDerivAt_convolution_right _
      (ρ n).integrable_normed.locallyIntegrable hGd y).fderiv
  have hDnconv' : ∀ n y, Dn n y =
      ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] DG) y := by
    intro n y
    rw [hDnconv]
    rfl
  have lim : ∀ y, Tendsto (fun n => Gn n y) atTop (𝓝 (G y)) := fun y =>
    ContDiffBump.convolution_tendsto_right_of_continuous hρ0 hGd.continuous y
  have limD : ∀ y, Tendsto (fun n => Dn n y) atTop (𝓝 (DG y)) := by
    intro y
    simp only [hDnconv']
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ0 hDGc y
  obtain ⟨C0, hC0⟩ := hGc.exists_bound_of_continuous hGd.continuous
  obtain ⟨C1, hC1⟩ := hDGs.exists_bound_of_continuous hDGc
  have bound : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (g : E → V), Continuous g → ∀ C : ℝ, (∀ x, ‖g x‖ ≤ C) → ∀ n y,
      ‖((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) y‖ ≤ C := by
    intro V _ _ _ g hg C hC n y
    have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have h := dist_convolution_le (μ := μ) (f := (ρ n).normed μ) (g := g) (x₀ := y)
      (R := (ρ n).rOut) (ε := C) (z₀ := (0 : V)) hC' ((ρ n).support_normed_eq (μ := μ)).subset
      (fun x => (ρ n).nonneg_normed x) ((ρ n).integral_normed (μ := μ)) hg.aestronglyMeasurable
      (fun x _ => by rw [dist_zero_right]; exact hC x)
    rwa [dist_zero_right] at h
  have b0 : ∀ n y, ‖Gn n y‖ ≤ C0 := fun n y => bound G hGd.continuous C0 hC0 n y
  have b1 : ∀ n y, ‖Dn n y‖ ≤ C1 := fun n y => by
    rw [hDnconv']
    exact bound DG hDGc C1 hC1 n y
  set β : ℕ → E → Form E (m + 1) := fun n y =>
    (c (Gn n y)).compContinuousLinearMap (fderiv ℝ (Gn n) y) with hβ
  have hβs : ∀ n, ContDiff ℝ 1 (β n) := by
    intro n
    have h1 : ContDiff ℝ 1 fun y => c (Gn n y) :=
      (hc.comp (hGns n)).of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ 1 fun y => fderiv ℝ (Gn n) y :=
      (hGns n).fderiv_right (by exact_mod_cast le_top)
    exact contDiff_continuousAlternatingMapCompContinuousLinearMap h1 h2
  have hβc : ∀ n y, extDeriv (β n) y = 0 := by
    intro n y
    simp only [hβ]
    rw [extDeriv_pullback (r := ∞) ((hc.differentiable (by simp)) _) ((hGns n).contDiffAt)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast le_top), hclosed]
    ext v
    rfl
  have zero : ∀ n, ∫ y, pair e (extDeriv η y) (β n y) ∂μ = 0 := fun n =>
    integral_pair_extDeriv e μ (hη.of_le (by exact_mod_cast le_top)) hηc (hβs n) (hβc n)
  -- the limit
  obtain ⟨CW, hCW0, hCW⟩ := norm_pair_le e
  obtain ⟨Cc, hCc⟩ := (isCompact_closedBall (0 : E) C0).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans
    (hCc 0 (Metric.mem_closedBall_self ((norm_nonneg _).trans (hC0 0))))
  have hdη : Continuous fun y => extDeriv η y := by
    have h1 : Continuous fun y => fderiv ℝ η y :=
      (hη.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ).continuous.comp h1
  have hdηc : HasCompactSupport fun y => extDeriv η y :=
    (hηc.fderiv ℝ).comp_left (g := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
      (map_zero _)
  have hpair : Continuous fun p : Form E (m + 1) × Form E (m + 1) => pair e p.1 p.2 := by
    unfold pair
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (((ContinuousAlternatingMap.apply ℝ E ℂ _).continuous.comp continuous_fst).mul
        ((ContinuousAlternatingMap.apply ℝ E ℂ _).continuous.comp continuous_snd))
  have tends : Tendsto (fun n => ∫ y, pair e (extDeriv η y) (β n y) ∂μ) atTop
      (𝓝 (∫ y, pair e (extDeriv η y) ((c (G y)).compContinuousLinearMap (DG y)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => CW * (‖extDeriv η y‖ * (Cc * C1 ^ (m + 1)))) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (hpair.comp (hdη.prodMk (hβs n).continuous)).aestronglyMeasurable
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact continuous_const.mul (hdη.norm.mul continuous_const)
      · exact (hdηc.norm.mul_right).mul_left
    · refine ae_of_all _ fun y => (hCW _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hCW0
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin]
      exact mul_le_mul (hCc _ (mem_closedBall_zero_iff.2 (b0 n y)))
        (pow_le_pow_left₀ (norm_nonneg _) (b1 n y) _) (by positivity) hCc0
    · refine ae_of_all _ fun y => ?_
      have h1 : Tendsto (fun n => β n y) atTop
          (𝓝 ((c (G y)).compContinuousLinearMap (DG y))) := by
        have h2 := ((contDiff_continuousAlternatingMapCompContinuousLinearMap (𝕜 := ℝ)
          (n := 0) (f := fun p : Form E (m + 1) × (E →L[ℝ] E) => p.1)
          (g := fun p => p.2) contDiff_fst contDiff_snd).continuous).tendsto
          (c (G y), DG y)
        exact h2.comp (((hc.continuous.tendsto _).comp (lim y)).prodMk_nhds (limD y))
      exact (hpair.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h1)
  have h0 := tendsto_nhds_unique tends (by simp only [zero]; exact tendsto_const_nhds)
  rw [← h0]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport η
  · have h1 : y ∈ Metric.ball (0 : E) (R + 2) :=
      Metric.closedBall_subset_ball (by linarith) (hR hy)
    simp only [hDG, hGF y h1, hGF' y hy]
  · have h1 : extDeriv η y = 0 := by
      have h2 : fderiv ℝ η y = 0 := fderiv_of_notMem_tsupport ℝ hy
      unfold extDeriv
      rw [h2]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
    have h3 : ∀ B : Form E (m + 1), pair e 0 B = 0 := by
      intro B
      simp [pair]
    simp only [h1, h3]

end RankOneMERigidity.Lib.Forms
