import GroupApproximation.KExclusion.Equilibrium.Rows

/-!
# Two ordered rows with the same density are equal

A pair of random rows has a law that the shift keeps.  Almost surely one row is below the other;
which one may depend on chance.  If both rows have the density `ρ` in the mean, then they are equal.

*Proof.*  Because the rows are ordered, the sum of the differences `|x i - y i|` over `k` places is
the difference of the two numbers of particles in these places.  Both numbers are close to `ρ * k`.
So the mean of `|x 0 - y 0|` is as small as one likes.
-/

set_option autoImplicit false

open Filter MeasureTheory Set

namespace GroupApproximation.KExclusion.Equilibrium

/-- For ordered rows the sum of the differences is the difference of the sums. -/
theorem sum_abs_sub_eq {x y : ℤ → ℕ} (h : x ≤ y ∨ y ≤ x) (k : ℕ) :
    ∑ i ∈ Finset.range k, |(x i : ℝ) - y i| =
      |∑ i ∈ Finset.range k, (x i : ℝ) - ∑ i ∈ Finset.range k, (y i : ℝ)| := by
  rw [← Finset.sum_sub_distrib]
  rcases h with h | h
  · have h1 : ∀ i : ℕ, (x i : ℝ) - y i ≤ 0 := fun i ↦ sub_nonpos.2 (Nat.cast_le.2 (h i))
    rw [abs_of_nonpos (Finset.sum_nonpos fun i _ ↦ h1 i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonpos (h1 i)
  · have h1 : ∀ i : ℕ, 0 ≤ (x i : ℝ) - y i := fun i ↦ sub_nonneg.2 (Nat.cast_le.2 (h i))
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ h1 i)]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (h1 i)

/-- **Two ordered rows with the same density are equal.** -/
theorem ae_eq_of_ordered {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))} [IsProbabilityMeasure π] {K : ℕ} {ρ : ℝ}
    (hπ : π.map (Prod.map shift shift) = π) (hle : ∀ᵐ z ∂π, z.1 ≤ z.2 ∨ z.2 ≤ z.1)
    (h1 : ∀ᵐ z ∂π, ∀ i, z.1 i ≤ K) (h2 : ∀ᵐ z ∂π, ∀ i, z.2 i ≤ K)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧
      ∫ z, |∑ i ∈ Finset.range k, (z.1 i : ℝ) - ρ * k| ∂π ≤ ε * k ∧
      ∫ z, |∑ i ∈ Finset.range k, (z.2 i : ℝ) - ρ * k| ∂π ≤ ε * k) :
    ∀ᵐ z ∂π, z.1 = z.2 := by
  have hm1 : ∀ i : ℤ, Measurable fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.1 i : ℝ) := fun i ↦
    (measurable_entry i).comp measurable_fst
  have hm2 : ∀ i : ℤ, Measurable fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.2 i : ℝ) := fun i ↦
    (measurable_entry i).comp measurable_snd
  let d : ℤ → (ℤ → ℕ) × (ℤ → ℕ) → ℝ := fun i z ↦ |(z.1 i : ℝ) - z.2 i|
  have hdm : ∀ i, Measurable (d i) := by
    intro i
    have h : Measurable fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ (z.1 i : ℝ) - z.2 i := (hm1 i).sub (hm2 i)
    exact h.abs
  have hd0 : ∀ i z, 0 ≤ d i z := fun i z ↦ abs_nonneg _
  have hdi : ∀ i, Integrable (d i) π := by
    refine fun i ↦ integrable_of_abs_le (C := K) (hdm i).aestronglyMeasurable ?_
    filter_upwards [h1, h2] with z hz1 hz2
    have h3 : (z.1 i : ℝ) ≤ K := Nat.cast_le.2 (hz1 i)
    have h4 : (z.2 i : ℝ) ≤ K := Nat.cast_le.2 (hz2 i)
    have h5 : (0 : ℝ) ≤ z.1 i := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ z.2 i := Nat.cast_nonneg _
    change |(|(z.1 i : ℝ) - z.2 i|)| ≤ K
    rw [abs_abs, abs_le]
    constructor <;> linarith
  -- the mean difference is the same at all places
  have hstep : ∀ i, ∫ z, d (i + 1) z ∂π = ∫ z, d i z ∂π := by
    intro i
    have h3 := integral_map (μ := π) (measurable_shift.prodMap measurable_shift).aemeasurable
      (f := d i) (hdm i).aestronglyMeasurable
    rw [hπ] at h3
    exact h3.symm
  have hall : ∀ i, ∫ z, d i z ∂π = ∫ z, d 0 z ∂π := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (hstep i).trans ih
    | pred i ih =>
      rw [← hstep, sub_add_cancel]
      exact ih
  -- it is small
  have hsmall : ∀ ε : ℝ, 0 < ε → ∫ z, d 0 z ∂π ≤ 0 + ε := by
    intro ε hε
    obtain ⟨k, hk, hk1, hk2⟩ := hmean (ε / 2) (half_pos hε)
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hsum : ∀ (x : ℤ → ℕ), (∀ i, x i ≤ K) →
        |(|∑ i ∈ Finset.range k, (x i : ℝ) - ρ * k|)| ≤ k * K + |ρ * k| := by
      intro x hx
      rw [abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)]
      refine (Finset.sum_le_card_nsmul (Finset.range k) (fun i : ℕ ↦ (x i : ℝ)) (K : ℝ)
        fun i _ ↦ Nat.cast_le.2 (hx i)).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]
    have hs1 : Measurable fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ ∑ i ∈ Finset.range k, (z.1 i : ℝ) :=
      Finset.measurable_fun_sum _ fun i _ ↦ hm1 i
    have hs2 : Measurable fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ ∑ i ∈ Finset.range k, (z.2 i : ℝ) :=
      Finset.measurable_fun_sum _ fun i _ ↦ hm2 i
    have hi1 : Integrable
        (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ |∑ i ∈ Finset.range k, (z.1 i : ℝ) - ρ * k|) π :=
      integrable_of_abs_le (hs1.sub_const (ρ * k)).abs.aestronglyMeasurable
        (h1.mono fun z hz ↦ hsum z.1 hz)
    have hi2 : Integrable
        (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ |∑ i ∈ Finset.range k, (z.2 i : ℝ) - ρ * k|) π :=
      integrable_of_abs_le (hs2.sub_const (ρ * k)).abs.aestronglyMeasurable
        (h2.mono fun z hz ↦ hsum z.2 hz)
    have h3 : k * ∫ z, d 0 z ∂π = ∫ z, ∑ i ∈ Finset.range k, d i z ∂π := by
      rw [integral_finsetSum _ fun (i : ℕ) _ ↦ hdi i, Finset.sum_congr rfl fun (i : ℕ) _ ↦ hall i,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : ∫ z, ∑ i ∈ Finset.range k, d i z ∂π ≤
        ∫ z, (|∑ i ∈ Finset.range k, (z.1 i : ℝ) - ρ * k| +
          |∑ i ∈ Finset.range k, (z.2 i : ℝ) - ρ * k|) ∂π := by
      refine integral_mono_ae (integrable_finsetSum _ fun (i : ℕ) _ ↦ hdi i) (hi1.add hi2) ?_
      filter_upwards [hle] with z hz
      refine (sum_abs_sub_eq hz k).trans_le ?_
      refine (abs_sub_le _ (ρ * k) _).trans_eq ?_
      rw [abs_sub_comm (ρ * k)]
    rw [integral_add hi1 hi2] at h4
    have h5 : k * ∫ z, d 0 z ∂π ≤ k * ε := by
      rw [h3]
      linarith
    rw [zero_add]
    exact le_of_mul_le_mul_left h5 hk0
  have hzero : ∫ z, d 0 z ∂π = 0 :=
    le_antisymm (le_of_forall_pos_le_add hsmall) (integral_nonneg (hd0 0))
  have h7 : ∀ᵐ z ∂π, ∀ i, d i z = 0 := ae_all_iff.2 fun i ↦
    (integral_eq_zero_iff_of_nonneg (hd0 i) (hdi i)).1 ((hall i).trans hzero)
  filter_upwards [h7] with z hz
  funext i
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.1 (abs_eq_zero.1 (hz i)))

end GroupApproximation.KExclusion.Equilibrium
