/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Irregular

/-!
# A cell is rarely irregular

`P (I(q) > j) ≤ C exp (- sc j ^ 2 / 4)`, statement (5.1) of chapter 1.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Linear
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Irregular

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

/-- The probability that the grid through a cell has a hole. -/
lemma measure_not_occ (h : IsPoissonProcess P ω) (q : ℤ × ℤ) {s : ℝ} (hs : 0 < s) :
    P {a | ¬ Occ (ω a) q s} ≤ ENNReal.ofReal (41 ^ 2 * Real.exp (-s ^ 2)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 20 := ⟨_, rfl⟩
  set I := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N with hI
  have cI : I.card = 41 ^ 2 := by
    have c : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hI, Finset.card_product, c, pow_two, show 2 * N + 1 = 41 by omega]
  set A : ℤ × ℤ → Set ℂ := fun i => {v | idx s (v - xc q) = i} with hA
  have hsub : {a | ¬ Occ (ω a) q s} ⊆ ⋃ i ∈ I, {a | (ω a ∩ A i).ncard = 0} := by
    intro a ha
    by_contra hcon
    simp only [mem_iUnion, mem_setOf_eq, not_exists] at hcon
    refine ha fun w hw => ?_
    have key : ∀ x : ℝ, |x| < 20 * s → ⌊x / s⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
      intro x hx
      have hNr : (N : ℝ) = 20 := by exact_mod_cast hN
      rw [abs_lt] at hx
      have h1 : -(N : ℝ) ≤ x / s := by
        rw [le_div_iff₀ hs, hNr]
        linarith [hx.1]
      have h2 : x / s ≤ N := by
        rw [div_le_iff₀ hs, hNr]
        exact hx.2.le
      refine Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast h1), ?_⟩
      exact_mod_cast (Int.floor_le (x / s)).trans h2
    have d : ‖w - xc q‖ < 20 * s := by
      rw [← dist_eq_norm]
      exact mem_ball.1 hw
    have mem : idx s (w - xc q) ∈ I := Finset.mem_product.2
      ⟨key _ ((Complex.abs_re_le_norm _).trans_lt d),
        key _ ((Complex.abs_im_le_norm _).trans_lt d)⟩
    obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero (hcon _ mem)
    exact ⟨v, hv.1, hv.2⟩
  have one : ∀ i : ℤ × ℤ, P {a | (ω a ∩ A i).ncard = 0}
      = ENNReal.ofReal (Real.exp (-s ^ 2)) := by
    intro i
    have e : A i = (fun v => v + -xc q) ⁻¹' {p | idx s p = i} := by
      ext v
      simp [hA, sub_eq_add_neg]
    have m : MeasurableSet (A i) :=
      e ▸ (measurableSet_square hs i).preimage (measurable_add_const (-xc q))
    have b : Bornology.IsBounded (A i) := by
      obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 (isBounded_square hs i)
      refine (isBounded_iff_subset_closedBall (xc q)).2 ⟨R, fun v hv => ?_⟩
      have := hR (show v - xc q ∈ {p | idx s p = i} from hv)
      rw [mem_closedBall_zero_iff] at this
      rwa [mem_closedBall, dist_eq_norm]
    rw [h.void m b, e, measure_preimage_add_right, volume_square hs,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [one, Finset.sum_const, nsmul_eq_mul]
  rw [cI, ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The squares of the small sides grow by at least one eighth per scale. -/
lemma sc_sq_add (j k : ℕ) : sc j ^ 2 / 4 + k / 4 ≤ sc (j + k) ^ 2 / 4 := by
  have e : ∀ i : ℕ, sc i ^ 2 = 16 * (2 : ℝ) ^ ((i : ℝ) / 5) := by
    intro i
    have : ((2 : ℝ) ^ ((i : ℝ) / 10)) ^ 2 = (2 : ℝ) ^ ((i : ℝ) / 5) := by
      rw [← Real.rpow_mul_natCast zero_le_two]
      congr 1
      push_cast
      ring
    unfold sc
    rw [mul_pow, this]
    ring
  have split : (2 : ℝ) ^ (((j + k : ℕ) : ℝ) / 5)
      = (2 : ℝ) ^ ((j : ℝ) / 5) * (2 : ℝ) ^ ((k : ℝ) / 5) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have one : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 5) := Real.one_le_rpow one_le_two (by positivity)
  have lin : 1 + (k : ℝ) / 8 ≤ (2 : ℝ) ^ ((k : ℝ) / 5) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine le_trans ?_ (by rw [add_comm]; exact Real.add_one_le_exp _)
    have l := Real.log_two_gt_d9
    have := mul_le_mul_of_nonneg_right l.le (show (0 : ℝ) ≤ k / 5 by positivity)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  rw [e, e, split]
  have := mul_le_mul_of_nonneg_left lin (show (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 5) by positivity)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right one (show (0 : ℝ) ≤ (k : ℝ) / 8 by positivity)
  linarith

/-- **Statement (5.1): a cell is rarely irregular.** -/
lemma exists_reg_bound : ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ q : ℤ × ℤ,
      P {a | ¬ Reg (ω a) j q} ≤ ENNReal.ofReal (C * Real.exp (-(sc j ^ 2 / 4))) := by
  obtain ⟨j₁, h1⟩ := eventually_atTop.1 (eventually_ring.{u})
  have S0 : Summable fun k : ℕ => Real.exp (-((k : ℝ) / 4)) := by
    have : (fun k : ℕ => Real.exp (-((k : ℝ) / 4))) = fun k : ℕ => Real.exp (-(1 / 4)) ^ k := by
      funext k
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))
  set S := ∑' k : ℕ, Real.exp (-((k : ℝ) / 4)) with hS
  have S1 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  set A : ℝ := 3201 ^ 2 + 1 with hA
  have A0 : 0 < A := by positivity
  refine ⟨41 ^ 2 + 1 + A * S, by positivity, j₁, fun j hj Ω _ P _ ω h q => ?_⟩
  have h4 := four_le_sc j
  have hsm := Fence.small h4
  have saj : sa j = Fence.rad (sc j) := rfl
  rw [← saj] at hsm
  have sa_big : 2000 ≤ sa j := by linarith
  set t := sc j with ht
  set n : ℕ := ⌊sa j / 22⌋₊ with hn
  have n10 : 10 ≤ n := Nat.le_floor (by push_cast; linarith)
  have nle : (n : ℝ) ≤ sa j / 22 := Nat.floor_le (by positivity)
  have ngt : sa j / 22 < n + 1 := Nat.lt_floor_add_one _
  have n0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have tn : t ≤ n := by linarith
  have split : {a | ¬ Reg (ω a) j q} ⊆
      {a | ¬ Occ (ω a) q (n : ℝ)} ∪ {a | ⌊sa j ^ 3⌋₊ < (ω a ∩ ball (xc q) (sa j)).ncard} ∪
        ⋃ k : ℕ, {a | ¬ Ring (ω a) (j + k) (xc q)} := by
    intro a ha
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists, not_not, not_lt] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    refine ha ⟨⟨⟨n, n10, by linarith, c1⟩, c2⟩, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact c3 k
  have big : 500 ≤ sa j := by linarith
  have e1 : P {a | ¬ Occ (ω a) q (n : ℝ)}
      ≤ ENNReal.ofReal (41 ^ 2 * Real.exp (-(t ^ 2 / 4))) := by
    refine (measure_not_occ h q n0).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)))
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ t) tn 2
    linarith [sq_nonneg t]
  have e2 : P {a | ⌊sa j ^ 3⌋₊ < (ω a ∩ ball (xc q) (sa j)).ncard}
      ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / 4))) := by
    have sub : ball (xc q) (sa j) ⊆ closedBall (xc q) (4 * sa j) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    refine (measure_many h measurableSet_ball (one_le_sa j) sub big).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    have h1 : t ≤ sa j := by linarith
    have h2 : t ^ 2 ≤ sa j ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : sa j ^ 2 ≤ sa j ^ 3 := pow_le_pow_right₀ (one_le_sa j) (by norm_num)
    linarith [sq_nonneg t]
  have e3 : P (⋃ k : ℕ, {a | ¬ Ring (ω a) (j + k) (xc q)})
      ≤ ENNReal.ofReal (A * S * Real.exp (-(t ^ 2 / 4))) := by
    have one : ∀ k : ℕ, P {a | ¬ Ring (ω a) (j + k) (xc q)}
        ≤ ENNReal.ofReal (A * Real.exp (-(t ^ 2 / 4)) * Real.exp (-((k : ℝ) / 4))) := by
      intro k
      refine (h1 (j + k) (le_trans hj (Nat.le_add_right _ _)) Ω P ω h (xc q)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [← hA, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) A0.le
      have := sc_sq_add j k
      rw [← ht] at this
      linarith [sq_nonneg (sc (j + k))]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum one).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (S0.mul_left _), tsum_mul_left,
      ← hS]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine (measure_mono split).trans ((measure_union_le _ _).trans
    ((add_le_add_left (measure_union_le _ _) _).trans ?_))
  refine (add_le_add (add_le_add e1 e2) e3).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Irregular
end ProximityRoutesKPZ
