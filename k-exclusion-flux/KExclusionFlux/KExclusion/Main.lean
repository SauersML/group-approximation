/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Concave
public import KExclusionFlux.KExclusion.Line.Exists
public import KExclusionFlux.KExclusion.Line.Law
public import KExclusionFlux.KExclusion.StatementTests

/-!
# The flux of K-exclusion is strictly concave

`fluxTheorem` proves the three statements of `KExclusion/Statement` together.  For particles on `ℤ`
with at most `K` at a place, which move one place in one direction at the rings of independent
Poisson clocks:

* almost surely the clocks and the start determine what happens (`pathsExist`);
* for every evenly spread start the mean number of particles that cross the bond `0` in a unit of
  time converges, to a number that depends on the density only (`fluxIsLimit`);
* this number, the flux, is a strictly concave function of the density on `[0, K]`
  (`fluxStrictlyConcave`).

*Proof of the last two.*  An evenly spread start has a height function `heightOf η` that differs
from a straight line by at most a constant (`abs_heightOf_sub_le`).  Then the mean heights at later
times differ by at most the same constant, so the flux is the speed of the straight line
(`tendsto_rateUpTo`, `flux_eq_speed`), and the speed is strictly concave (`strictConcaveOn_speed`).

That the flux exists and is concave is due to T. Seppäläinen (Ann. Probab. 27 (1999), 361-415), who
leaves strict concavity open in arXiv:math/0009040, Section 2.3.4.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K : ℕ} {η : ℤ → ℕ} {ρ D : ℝ}

/-! ### The height function of a start -/

/-- The height function with the steps `η` that is zero at the place `0`. -/
noncomputable def heightOf (η : ℤ → ℕ) : ℤ → ℝ
  | Int.ofNat n => ∑ j ∈ Finset.range n, (η (1 + j) : ℝ)
  | Int.negSucc n => -∑ j ∈ Finset.range (n + 1), (η (-n + j) : ℝ)

theorem heightOf_natCast (η : ℤ → ℕ) (n : ℕ) :
    heightOf η n = ∑ j ∈ Finset.range n, (η (1 + j) : ℝ) :=
  rfl

theorem heightOf_neg (η : ℤ → ℕ) (n : ℕ) :
    heightOf η (-n - 1) = -∑ j ∈ Finset.range (n + 1), (η (-n + j) : ℝ) := by
  have h1 : -(n : ℤ) - 1 = Int.negSucc n := by
    rw [Int.negSucc_eq]
    ring
  rw [h1]
  rfl

theorem heightOf_zero (η : ℤ → ℕ) : heightOf η 0 = 0 :=
  (heightOf_natCast η 0).trans (Finset.sum_range_zero _)

/-- Every whole number is `n` or `-n - 1`. -/
theorem exists_nat_or_neg (x : ℤ) : ∃ n : ℕ, x = n ∨ x = -n - 1 := by
  rcases le_or_gt 0 x with h | h
  · exact ⟨x.toNat, Or.inl (by omega)⟩
  · exact ⟨(-x - 1).toNat, Or.inr (by omega)⟩

theorem stepsOf_heightOf (η : ℤ → ℕ) : StepsOf η (heightOf η) := by
  intro x
  obtain ⟨n, hn | hn⟩ := exists_nat_or_neg x
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 : x = 0 := by omega
      have h2 : x - 1 = -((0 : ℕ) : ℤ) - 1 := by omega
      have h3 : -((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = 0 := by norm_num
      rw [h2, heightOf_neg, h1, heightOf_zero, zero_add, Finset.sum_range_one, h3, zero_sub,
        neg_neg]
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 : x - 1 = (m : ℤ) := by omega
      have h2 : x = ((m + 1 : ℕ) : ℤ) := by omega
      have h3 : (1 : ℤ) + (m : ℤ) = x := by omega
      have h4 : heightOf η x = ∑ j ∈ Finset.range (m + 1), (η (1 + j) : ℝ) := by
        rw [h2]
        exact heightOf_natCast η (m + 1)
      rw [h1, heightOf_natCast, h4, Finset.sum_range_succ, add_sub_cancel_left, h3]
  · have h1 : x - 1 = -((n + 1 : ℕ) : ℤ) - 1 := by
      rw [hn]
      push_cast
      ring
    have h2 : ∑ j ∈ Finset.range (n + 1 + 1), (η (-((n + 1 : ℕ) : ℤ) + j) : ℝ) =
        ∑ j ∈ Finset.range (n + 1), (η (-n + j) : ℝ) + η x := by
      rw [Finset.sum_range_succ']
      have h3 : -((n + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = x := by
        rw [hn]
        push_cast
        ring
      rw [h3]
      refine congrArg (· + (η x : ℝ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h4 : -((n + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = -n + j := by
        push_cast
        ring
      rw [h4]
    have h3 : heightOf η x = -∑ j ∈ Finset.range (n + 1), (η (-n + j) : ℝ) := by
      rw [hn]
      exact heightOf_neg η n
    rw [h1, heightOf_neg, h2, h3]
    ring

/-- For an evenly spread start the height function stays close to a straight line. -/
theorem abs_heightOf_sub_le
    (hD : ∀ (i : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (η (i + j) : ℝ) - ρ * k| ≤ D) (x : ℤ) :
    |heightOf η x - line ρ x| ≤ D := by
  unfold line
  obtain ⟨n, hn | hn⟩ := exists_nat_or_neg x
  · rw [hn, heightOf_natCast, Int.cast_natCast]
    exact hD 1 n
  · have h1 := hD (-n) (n + 1)
    have h2 : heightOf η x - ρ * (x : ℝ) =
        -(∑ j ∈ Finset.range (n + 1), (η (-n + j) : ℝ) - ρ * ((n + 1 : ℕ) : ℝ)) := by
      rw [hn, heightOf_neg]
      push_cast
      ring
    rw [h2, abs_neg]
    exact h1

/-! ### The flux is the speed -/

/-- The mean number of crossings is the mean rise from the straight line, up to a constant. -/
theorem abs_integral_crossed_sub_le (h0 : 0 ≤ ρ) (hρ : ρ ≤ K) (hη : ∀ i, η i ≤ K)
    (hD : ∀ (i : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (η (i + j) : ℝ) - ρ * k| ≤ D) (T : ℝ≥0) :
    |∫ ω, (crossed K η T ω : ℝ) ∂law - lineMean K T ρ| ≤ D := by
  have h1 := tendsto_meanHeight hη (stepsOf_heightOf η) T
  have h2 := tendsto_line_zero h0 hρ T.coe_nonneg
  refine le_of_tendsto' ((h1.sub h2).abs) fun n ↦ ?_
  rw [heightOf_zero, sub_zero]
  exact abs_meanHeight_sub_le (K := (K : ℝ)) (s := wide n) T.coe_nonneg 0
    (abs_heightOf_sub_le hD)

/-- **For an evenly spread start the mean number of crossings in a unit of time converges to the
speed of the straight line.** -/
theorem tendsto_rateUpTo (h0 : 0 ≤ ρ) (hρ : ρ ≤ K) (hη : ∀ i, η i ≤ K) (he : Evenly ρ η) :
    Tendsto (rateUpTo K η) atTop (𝓝 (speed K ρ)) := by
  obtain ⟨D, hD⟩ := he
  have hT : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have h1 := (tendsto_lineMean_div h0 hρ).comp hT
  have h2 : Tendsto (fun T : ℝ≥0 ↦ D / (T : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have h3 := h1.sub h2
  have h4 := h1.add h2
  rw [sub_zero] at h3
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 h4 (fun T ↦ ?_) fun T ↦ ?_
  · change lineMean K T ρ / T - D / T ≤ (∫ ω, (crossed K η T ω : ℝ) ∂law) / T
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ T.coe_nonneg
    linarith [(abs_le.1 (abs_integral_crossed_sub_le h0 hρ hη hD T)).1]
  · change (∫ ω, (crossed K η T ω : ℝ) ∂law) / T ≤ lineMean K T ρ / T + D / T
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ T.coe_nonneg
    linarith [(abs_le.1 (abs_integral_crossed_sub_le h0 hρ hη hD T)).2]

/-- **The flux is the speed of the straight line.** -/
theorem flux_eq_speed (h0 : 0 ≤ ρ) (hρ : ρ ≤ K) : flux K ρ = speed K ρ :=
  (tendsto_rateUpTo h0 hρ (evenStart_le h0 hρ) (evenly_evenStart h0)).limUnder_eq

/-- A number whose multiples all stay below one constant is not positive. -/
theorem nonpos_of_forall_mul_le {r : ℝ} (h : ∀ k : ℕ, r * k ≤ D) : r ≤ 0 := by
  by_contra hr
  have h1 : 0 < r := not_le.1 hr
  obtain ⟨k, hk⟩ := exists_nat_gt (D / r)
  rw [div_lt_iff₀ h1] at hk
  linarith [h k]

/-- The density of an evenly spread start with at most `K` particles at a place lies between `0` and
`K`. -/
theorem Evenly.density_mem (he : Evenly ρ η) (hη : ∀ i, η i ≤ K) : 0 ≤ ρ ∧ ρ ≤ K := by
  obtain ⟨D, hD⟩ := he
  have h1 : ∀ k : ℕ, 0 ≤ ∑ j ∈ Finset.range k, (η (0 + j) : ℝ) ∧
      ∑ j ∈ Finset.range k, (η (0 + j) : ℝ) ≤ k * K := by
    intro k
    refine ⟨Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _, ?_⟩
    have h2 := Finset.sum_le_card_nsmul (Finset.range k) (fun j : ℕ ↦ (η (0 + j) : ℝ)) K
      fun j _ ↦ Nat.cast_le.2 (hη _)
    rwa [Finset.card_range, nsmul_eq_mul] at h2
  constructor
  · have h2 : -ρ ≤ 0 := nonpos_of_forall_mul_le (D := D) fun k ↦ by
      have h3 := (abs_le.1 (hD 0 k)).2
      linarith [(h1 k).1]
    linarith
  · have h2 : ρ - K ≤ 0 := nonpos_of_forall_mul_le (D := D) fun k ↦ by
      have h3 := (abs_le.1 (hD 0 k)).1
      linarith [(h1 k).2]
    linarith

/-! ### The theorem -/

/-- **The flux exists, and it depends on the density only.** -/
theorem fluxIsLimit : FluxIsLimit := by
  intro K ρ η hη he
  obtain ⟨h0, hρ⟩ := he.density_mem hη
  refine ⟨fun T ↦ integrable_crossed T, ?_⟩
  rw [flux_eq_speed h0 hρ]
  exact tendsto_rateUpTo h0 hρ hη he

/-- **The flux of K-exclusion is strictly concave.** -/
theorem fluxStrictlyConcave : FluxStrictlyConcave := by
  intro K _
  have h := strictConcaveOn_speed K
  refine ⟨h.1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hw := h.1 hu hv ha.le hb.le hab
  rw [flux_eq_speed hu.1 hu.2, flux_eq_speed hv.1 hv.2, flux_eq_speed hw.1 hw.2]
  exact h.2 hu hv huv ha hb hab

/-- **The process is determined by its clocks, the flux exists as a limit, and it is strictly
concave.** -/
theorem fluxTheorem : FluxTheorem :=
  ⟨pathsExist, fluxIsLimit, fluxStrictlyConcave⟩

end KExclusionFlux.KExclusion
