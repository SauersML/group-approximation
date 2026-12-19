import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.L2Space
import GroupApproximation.KExclusion.Equilibrium.Rows

/-!
# The number of particles in a long stretch of an ergodic row

If the law of a row with at most `K` particles at each place is ergodic under the shift, and the
mean number of particles at the place `0` is `ρ`, then the number of particles in the places
`0, …, k - 1` differs from `ρ * k` in the mean by at most `ε * k`, for all large `k`.

*Proof.*  This is the mean ergodic theorem of J. von Neumann for the shift on the square integrable
functions.  The averages converge to the projection of `x 0 - ρ` to the functions that the shift
does not change.  These are the constants, and `x 0 - ρ` is orthogonal to them.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

/-- The mean of the absolute value is at most the norm of the square integrable function. -/
theorem integral_abs_le_norm {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] (T : Lp ℝ 2 m) : ∫ x, |T x| ∂m ≤ ‖T‖ := by
  have hT : AEStronglyMeasurable T m := (Lp.memLp T).aestronglyMeasurable
  have h1 : ∫ x, ‖T x‖ ∂m = (eLpNorm T 1 m).toReal := by
    rw [integral_norm_eq_lintegral_enorm hT, eLpNorm_one_eq_lintegral_enorm]
  rw [Lp.norm_def]
  exact h1.trans_le (ENNReal.toReal_mono (Lp.eLpNorm_ne_top T)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two hT))

/-- **In an ergodic row the number of particles in a long stretch is close to its mean.** -/
theorem exists_forall_integral_abs_sum_sub_le {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν]
    {K : ℕ} {ρ : ℝ} (hν : Ergodic shift ν) (hK : ∀ᵐ x ∂ν, ∀ i, x i ≤ K)
    (hρ : ∫ x, (x 0 : ℝ) ∂ν = ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∫ x, |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k| ∂ν ≤ ε * k := by
  have hS : MeasurePreserving shift ν ν := hν.toMeasurePreserving
  let g : ℕ → (ℤ → ℕ) → ℝ := fun i x ↦ (x i : ℝ) - ρ
  have hgm : ∀ i, Measurable (g i) := fun i ↦ (measurable_entry i).sub measurable_const
  have hx : ∀ᵐ x ∂ν, ∀ i, |(x i : ℝ)| ≤ K := hK.mono fun x hx i ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (hx i)
  have hg : ∀ i, MemLp (g i) 2 ν := fun i ↦
    MemLp.of_bound (hgm i).aestronglyMeasurable (K + |ρ|) (hx.mono fun x hx ↦
      (norm_sub_le (x i : ℝ) ρ).trans (add_le_add (hx i) le_rfl))
  let V : ℕ → Lp ℝ 2 ν := fun i ↦ (hg i).toLp (g i)
  let U : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
    (Lp.compMeasurePreservingₗᵢ ℝ shift hS).toContinuousLinearMap
  have hU : ∀ T : Lp ℝ 2 ν, U T = Lp.compMeasurePreserving shift hS T := fun T ↦ rfl
  -- the shift takes the entry `i` to the entry `i + 1`
  have hUV : ∀ i, U (V i) = V (i + 1) := by
    intro i
    rw [hU]
    refine (Lp.toLp_compMeasurePreserving (hg i) hS).trans
      (MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_))
    change (x ((i : ℤ) + 1) : ℝ) - ρ = (x ((i + 1 : ℕ) : ℤ) : ℝ) - ρ
    rw [Nat.cast_add, Nat.cast_one]
  have hiter : ∀ i, U^[i] (V 0) = V i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, hUV]
  -- the entry minus its mean is orthogonal to all functions that the shift does not change
  have hproj : (U.eqLocus (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)).orthogonalProjectionOnto (V 0) = 0 := by
    refine Submodule.orthogonalProjectionOnto_eq_zero_iff.2
      ((Submodule.mem_orthogonal _ _).2 fun T hT ↦ ?_)
    have hT1 : Lp.compMeasurePreserving shift hS T = T := hT
    have hT2 : T ∘ shift =ᵐ[ν] T := by
      have h := Lp.coeFn_compMeasurePreserving T hS
      rw [hT1] at h
      exact h.symm
    obtain ⟨c, hc⟩ := hν.ae_eq_const_of_ae_eq_comp_ae (Lp.memLp T).aestronglyMeasurable hT2
    have h1 : ∫ x, g 0 x ∂ν = 0 := by
      have h2 : Integrable (fun x : ℤ → ℕ ↦ (x 0 : ℝ)) ν :=
        integrable_of_abs_le (measurable_entry 0).aestronglyMeasurable (hx.mono fun x hx ↦ hx 0)
      have h3 : ∫ x, ((x 0 : ℝ) - ρ) ∂ν = 0 := by
        rw [integral_sub h2 (integrable_const ρ), hρ, integral_const, probReal_univ, one_smul,
          sub_self]
      exact h3
    rw [L2.inner_def]
    have h4 : ∀ᵐ x ∂ν, inner ℝ (T x) (V 0 x) = c * g 0 x := by
      filter_upwards [hc, (hg 0).coeFn_toLp] with x hx1 hx2
      have h5 : V 0 x = g 0 x := hx2
      rw [h5, hx1, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae h4, integral_const_mul, h1, mul_zero]
  have hlim : Tendsto (fun k ↦ birkhoffAverage ℝ U _root_.id k (V 0)) atTop (𝓝 0) := by
    have h := U.tendsto_birkhoffAverage_orthogonalProjection
      (LinearIsometry.norm_toContinuousLinearMap_le _) (V 0)
    rw [hproj] at h
    exact h
  have hnorm : ∀ᶠ k in atTop, ‖birkhoffAverage ℝ U _root_.id k (V 0)‖ < ε := by
    have h := hlim.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hnorm
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  have hk2 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  let T : Lp ℝ 2 ν := (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, V i
  have hT : birkhoffAverage ℝ U _root_.id k (V 0) = T :=
    congrArg (fun R : Lp ℝ 2 ν ↦ (k : ℝ)⁻¹ • R) (Finset.sum_congr rfl fun i _ ↦ hiter i)
  have hT1 : ∀ᵐ x ∂ν, |∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k| = k * |T x| := by
    have h1 : ∀ᵐ x ∂ν, ∀ i, V i x = g i x := ae_all_iff.2 fun i ↦ (hg i).coeFn_toLp
    filter_upwards [h1, Lp.coeFn_smul ((k : ℝ)⁻¹) (∑ i ∈ Finset.range k, V i),
      Lp.coeFn_finsetSum (Finset.range k) V] with x hx1 hx2 hx3
    have h2 : T x = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, g i x := by
      refine hx2.trans ?_
      rw [Pi.smul_apply, hx3, Finset.sum_apply, smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hx1 i)
    have h3 : ∑ i ∈ Finset.range k, g i x = ∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k := by
      have h4 : ∑ i ∈ Finset.range k, ((x i : ℝ) - ρ) =
          ∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      exact h4
    rw [h2, h3, abs_mul, abs_of_pos (inv_pos.2 hk2), ← mul_assoc, mul_inv_cancel₀ hk2.ne', one_mul]
  rw [integral_congr_ae hT1, integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hk2.le
  refine (integral_abs_le_norm T).trans ?_
  rw [← hT]
  exact (hk₀ k hk).le

end GroupApproximation.KExclusion.Equilibrium
