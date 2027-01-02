/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Prop81
public import ProximityRoutesKPZ.Ch3.UpperExact

/-!
# Chapter 3, Corollary 4.2 from the bound on the contacts

These are steps of the proof, not results by themselves: the polynomial bound on the integral
`contactInt` over the delays is Proposition 4.1 of the chapter. With Proposition 8.1 of chapter 1
it bounds the second moment of the difference of the costs from two sources.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cut ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law
open ProximityRoutesKPZ.Explore
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch3

open PoissonContent

/-- The weights of Proposition 8.1 beat every power of the radius. -/
lemma summable_scale (m : ℕ) :
    Summable fun L : ℕ => sa L ^ m * exp (-(sc (L - 3) ^ 2 / 4)) := by
  set r : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) with hr
  have r1 : 1 < r := Real.one_lt_rpow one_lt_two (by norm_num)
  have l2 : 0 < log 2 := log_pos one_lt_two
  set d : ℝ := m * log 2 + 1 with hd
  have d0 : 0 < d := by positivity
  have t := tendsto_pow_const_div_const_pow_of_one_lt 1 r1
  have ev := t.eventually_le_const (show (0 : ℝ) < 2 / d by positivity)
  set A : ℝ := 400 * 4 ^ 10 with hA
  refine Summable.of_norm_bounded_eventually_nat (g := fun L : ℕ => A ^ m * exp (-(L : ℝ)))
    (Real.summable_exp_neg_nat.mul_left _) ?_
  filter_upwards [ev] with L hL
  have sa0 : 0 ≤ sa L := zero_le_one.trans (one_le_sa L)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg sa0 _) (exp_pos _).le)]
  have rL : 0 < r ^ L := pow_pos (zero_lt_one.trans r1) _
  have h1 : d * L ≤ 2 * r ^ L := by
    rw [pow_one, div_le_iff₀ rL] at hL
    have h := mul_le_mul_of_nonneg_left hL d0.le
    have e : d * (2 / d * r ^ L) = 2 * r ^ L := by field_simp
    linarith
  have h2 : 2 * r ^ L ≤ sc (L - 3) ^ 2 / 4 := by
    have e1 : r ^ L = (2 : ℝ) ^ ((L : ℝ) / 5) := by
      rw [hr, ← Real.rpow_mul_natCast zero_le_two]
      congr 1
      ring
    have e2 : sc (L - 3) ^ 2 / 4 = 4 * (2 : ℝ) ^ (((L - 3 : ℕ) : ℝ) / 5) := by
      have e : ((2 : ℝ) ^ (((L - 3 : ℕ) : ℝ) / 10)) ^ 2
          = (2 : ℝ) ^ (((L - 3 : ℕ) : ℝ) / 5) := by
        rw [← Real.rpow_mul_natCast zero_le_two]
        congr 1
        push_cast
        ring
      unfold sc
      rw [mul_pow, e]
      ring
    have h3 : (L : ℝ) / 5 ≤ ((L - 3 : ℕ) : ℝ) / 5 + 1 := by
      have : L ≤ (L - 3) + 5 := by omega
      have : (L : ℝ) ≤ ((L - 3 : ℕ) : ℝ) + 5 := by exact_mod_cast this
      linarith
    have h4 := Real.rpow_le_rpow_of_exponent_le one_le_two h3
    rw [Real.rpow_add two_pos, Real.rpow_one] at h4
    rw [e1, e2]
    linarith
  have e3 : sa L ^ m = A ^ m * exp (L * m * log 2) := by
    have e : (2 : ℝ) ^ (L * m) = exp (L * m * log 2) := by
      rw [show (L : ℝ) * m * log 2 = ((L * m : ℕ) : ℝ) * log 2 by push_cast; ring,
        exp_nat_mul, exp_log two_pos]
    rw [sa_eq, mul_pow, ← pow_mul, e]
  rw [e3, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have e4 : d * L = L * m * log 2 + L := by rw [hd]; ring
  linarith

variable {E : Set ℂ → ℂ → ℂ → Prop} {μ K : ℝ}

/-- **Corollary 4.2**, given the bound on the contacts. -/
lemma variance_of_contacts (hE : IsNetworkRule E) (μ1 : 1 ≤ μ) (K1 : 1 ≤ K)
    (hJ : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ N : ℕ, 0 < N → ∀ a b : ℤ, ∀ L : ℕ,
      contactInt E N μ K a b L ≤ ENNReal.ofReal (C * sa L ^ k)) :
    ∃ Cv : ℝ, 0 < Cv ∧ ∀ n b : ℕ, 1 ≤ n →
      ∫⁻ c, ENNReal.ofReal ((toRight ⟨E, Law.glue c, n, μ, K⟩ 0
          - toRight ⟨E, Law.glue c, n, μ, K⟩ ⟨0, b⟩) ^ 2) ∂P0
        ≤ ENNReal.ofReal (Cv * (b + 1)) := by
  obtain ⟨C, hC, j0, hm⟩ := exists_move_one μ K μ1 K1
  obtain ⟨C0, hC0, k, hJ⟩ := hJ
  set w : ℕ → ℝ := fun L => sa L ^ (5 + (k + 22)) * exp (-(sc (L - 3) ^ 2 / 4)) with hw
  have sa1 := one_le_sa
  have w0 : ∀ L, 0 ≤ (C0 + 1) * w L := fun L =>
    mul_nonneg (by linarith) (mul_nonneg (pow_nonneg (zero_le_one.trans (sa1 L)) _)
      (exp_pos _).le)
  have sw : Summable fun L => (C0 + 1) * w L := (summable_scale _).mul_left _
  set S : ℝ := ∑' L, (C0 + 1) * w L with hS
  have S0 : 0 ≤ S := tsum_nonneg w0
  set M : ℝ := C * S with hM
  have M0 : 0 ≤ M := mul_nonneg hC.le S0
  refine ⟨M + 1, by linarith, fun n b hn => ?_⟩
  have valid : Valid ⟨E, ∅, (n : ℝ), μ, K⟩ := ⟨μ1, K1, Nat.cast_nonneg n⟩
  set Δ : ℤ → ℝ := fun a => ∫ c, (F E n μ K c a - F E n μ K c b) ^ 2 ∂P0 with hΔ
  have step : ∀ a : ℤ, Δ a - Δ (a + 1) ≤ M := by
    intro a
    have h := hm E hE n (by omega) a b
    have term : ∀ L : ℕ, (if j0 + 2 ≤ L then
          ENNReal.ofReal (sa L ^ 5 * Real.exp (-(sc (L - 3) ^ 2 / 4)))
            * (contactInt E n μ K a b L + ENNReal.ofReal (sa L ^ 22))
        else 0) ≤ ENNReal.ofReal ((C0 + 1) * w L) := by
      intro L
      split
      swap
      · exact zero_le
      have s0 : 0 ≤ sa L := zero_le_one.trans (sa1 L)
      have s5 : 0 ≤ sa L ^ 5 * exp (-(sc (L - 3) ^ 2 / 4)) :=
        mul_nonneg (pow_nonneg s0 _) (exp_pos _).le
      refine (mul_le_mul' le_rfl (add_le_add (hJ n (by omega) a b L) le_rfl)).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hC0.le (pow_nonneg s0 _)) (pow_nonneg s0 _),
        ← ENNReal.ofReal_mul s5]
      refine ENNReal.ofReal_le_ofReal ?_
      have p1 : sa L ^ k ≤ sa L ^ (k + 22) := pow_le_pow_right₀ (sa1 L) (by omega)
      have p2 : sa L ^ 22 ≤ sa L ^ (k + 22) := pow_le_pow_right₀ (sa1 L) (by omega)
      have p3 : C0 * sa L ^ k + sa L ^ 22 ≤ (C0 + 1) * sa L ^ (k + 22) := by
        have := mul_le_mul_of_nonneg_left p1 hC0.le
        linarith [show (C0 + 1) * sa L ^ (k + 22)
          = C0 * sa L ^ (k + 22) + sa L ^ (k + 22) by ring]
      refine (mul_le_mul_of_nonneg_left p3 s5).trans_eq ?_
      rw [hw]
      dsimp only
      rw [pow_add (sa L) 5 (k + 22)]
      ring
    have tail := (ENNReal.tsum_le_tsum term).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg w0 sw).symm
    have h' := h.trans (mul_le_mul' le_rfl tail)
    rw [← ENNReal.ofReal_mul hC.le] at h'
    exact (ENNReal.ofReal_le_ofReal_iff M0).1 h'
  have tele : ∀ m : ℕ, Δ 0 - Δ m ≤ m * M := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := step m
      push_cast
      linarith [show ((m : ℝ) + 1) * M = m * M + M by ring]
  have last : Δ (b : ℤ) = 0 := by simp [hΔ]
  have D0 : Δ 0 ≤ b * M := by
    have := tele b
    rwa [last, sub_zero] at this
  have e0 : edge 0 = 0 := by apply Complex.ext <;> simp [edge]
  have eb : edge (b : ℤ) = ⟨0, b⟩ := by apply Complex.ext <;> simp [edge]
  have e : ∀ c, (toRight ⟨E, Law.glue c, n, μ, K⟩ 0
      - toRight ⟨E, Law.glue c, n, μ, K⟩ ⟨0, b⟩) ^ 2
        = (F E n μ K c 0 - F E n μ K c b) ^ 2 := by
    intro c
    rw [← e0, ← eb]
    rfl
  have typ := ae_typical (E := E) (N := n) (μ := μ) (K := K) hE valid
  have meas : AEStronglyMeasurable (fun c => (F E n μ K c 0 - F E n μ K c b) ^ 2) P0 := by
    refine (((measurable_G hE valid 0).sub (measurable_G hE valid b)).pow_const
      2).aestronglyMeasurable.congr ?_
    filter_upwards [typ] with c tc
    simp only [Pi.sub_apply]
    rw [G_eq valid tc.1, G_eq valid tc.1]
  have int : Integrable (fun c => (F E n μ K c 0 - F E n μ K c b) ^ 2) P0 := by
    refine Integrable.of_bound meas ((K * b) ^ 2) ?_
    filter_upwards [typ] with c tc
    have h := F_sub_le valid tc.1 0 b
    have e : |((0 : ℤ) : ℝ) - ((b : ℤ) : ℝ)| = b := by simp
    rw [e] at h
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [lintegral_congr fun c => congrArg ENNReal.ofReal (e c),
    ← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (D0.trans ?_)
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  linarith [show (M + 1) * ((b : ℝ) + 1) = b * M + (M + b + 1) by ring]

end Ch3
end ProximityRoutesKPZ
