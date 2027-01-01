/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Minors.Statement
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Minors of the derivative of a centre of mass

The derivative `D` of a centre of mass of points `z i` with weights `φ i ^ p` solves `K D = A`, where
`K` is the weighted sum of the second derivatives and `A` contains the derivatives of the weights.
If the functions that are averaged grow like the square of the distance, `a i` is the size of their
first derivatives and `R` bounds all `a i`, then the minors of `D` of order `j ≤ p` are at most a
constant times `R` (`minorNorm_le_of_weights`). The weights need not add up to 1.

The proof applies the bound for barycentres (`LemmaTwoForDerivatives`) to `H = Q / (1 + t)` with
`t = ∑ φ i ^ p * a i` and `Q = ∑ φ i ^ p * a i • z i ⊗ z i`.
-/

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

/-- The inequality of the means for the weights: a weight `φ i ^ q` with smaller exponent. -/
theorem sum_pow_le {ι : Type*} [Fintype ι] {φ a : ι → ℝ} {R : ℝ} (q : ℕ) (hφ : ∀ i, 0 ≤ φ i)
    (ha : ∀ i, 1 ≤ a i) (haR : ∀ i, a i ≤ R) :
    (∑ i, φ i ^ q * a i) ^ (q + 2) ≤
      (Fintype.card ι : ℝ) ^ (q + 2) * ((∑ i, φ i ^ (q + 2) * a i) ^ q * R ^ 2) := by
  have ha0 : ∀ i, 0 ≤ a i := fun i => zero_le_one.trans (ha i)
  have hterm : ∀ i, 0 ≤ φ i ^ (q + 2) * a i := fun i =>
    mul_nonneg (pow_nonneg (hφ i) _) (ha0 i)
  have h1 : ∀ i, (φ i ^ q * a i) ^ (q + 1 + 1) ≤
      (∑ i, φ i ^ (q + 2) * a i) ^ q * R ^ 2 := fun i => by
    have e : (φ i ^ q * a i) ^ (q + 1 + 1) = (φ i ^ (q + 2) * a i) ^ q * a i ^ 2 := by ring
    rw [e]
    refine mul_le_mul (pow_le_pow_left₀ (hterm i) ?_ q) (pow_le_pow_left₀ (ha0 i) (haR i) 2)
      (sq_nonneg _) (pow_nonneg (Finset.sum_nonneg fun i _ => hterm i) _)
    exact Finset.single_le_sum (f := fun i => φ i ^ (q + 2) * a i) (fun i _ => hterm i)
      (Finset.mem_univ i)
  have h2 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i => φ i ^ q * a i)
    (fun i _ => mul_nonneg (pow_nonneg (hφ i) _) (ha0 i)) (q + 1)
  have h3 : ∑ i, (φ i ^ q * a i) ^ (q + 1 + 1) ≤
      (Fintype.card ι : ℝ) * ((∑ i, φ i ^ (q + 2) * a i) ^ q * R ^ 2) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => (φ i ^ q * a i) ^ (q + 1 + 1)) _
      fun i _ => h1 i
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h4 := h2.trans h3
    rw [Finset.card_univ, div_le_iff₀ (pow_pos hc _)] at h4
    calc (∑ i, φ i ^ q * a i) ^ (q + 2) ≤ _ := h4
      _ = _ := by ring

/-- The bound (3.5), for real numbers: `s` and `t` are the two sums of weights, `κ` is one minus the
largest eigenvalue. -/
theorem sqrt_pow_mul_rpow_le {m s t R κ : ℝ} {q j : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hs0 : 0 ≤ s)
    (hsR : s ≤ m * R) (ht : 1 ≤ t) (htR : t ≤ m * R)
    (hst : s ^ (q + 2) ≤ m ^ (q + 2) * (t ^ q * R ^ 2)) (hκ : (1 + t)⁻¹ ≤ κ) (hκ1 : κ ≤ 1)
    (hj : 1 ≤ j) (hjq : j ≤ q + 2) :
    √(s / (1 + t)) ^ j * κ ^ (((j : ℝ) - 3) / 2) ≤ (1 + 2 * m) ^ (q + 2) * R := by
  have ht0 : 0 < 1 + t := by linarith
  have hκ0 : 0 < κ := (inv_pos.2 ht0).trans_le hκ
  have hm0 : 0 ≤ m := by linarith
  have hR0 : 0 ≤ R := by linarith
  set x := √(s / (1 + t)) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = s / (1 + t) := Real.sq_sqrt (div_nonneg hs0 ht0.le)
  have hκinv : κ⁻¹ ≤ 1 + t := (inv_le_comm₀ ht0 hκ0).1 hκ
  have hbase : 1 + 2 * m ≤ (1 + 2 * m) ^ (q + 2) := le_self_pow₀ (by linarith) (by omega)
  have hB : 2 * m * R ≤ (1 + 2 * m) ^ (q + 2) * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR0
  have hcases : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hcases with rfl | rfl | hj3
  · refine le_trans ?_ hB
    have e : (((1 : ℕ) : ℝ) - 3) / 2 = -1 := by norm_num
    rw [e, Real.rpow_neg_one, pow_one]
    have h1 : x * κ⁻¹ ≤ x * (1 + t) := mul_le_mul_of_nonneg_left hκinv hx0
    have h2 : (x * (1 + t)) ^ 2 ≤ (2 * m * R) ^ 2 := by
      have e2 : (x * (1 + t)) ^ 2 = s * (1 + t) := by
        rw [mul_pow, hx2]
        field_simp
      rw [e2]
      have h3 : 1 + t ≤ 2 * (m * R) := by nlinarith
      have h4 : s * (1 + t) ≤ (m * R) * (2 * (m * R)) :=
        mul_le_mul hsR h3 ht0.le (mul_nonneg hm0 hR0)
      nlinarith [sq_nonneg (m * R)]
    exact h1.trans ((pow_le_pow_iff_left₀ (mul_nonneg hx0 ht0.le)
      (mul_nonneg (by linarith) hR0) two_ne_zero).1 h2)
  · refine le_trans ?_ hB
    have h1 : κ ^ ((((2 : ℕ) : ℝ) - 3) / 2) ≤ κ⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by norm_num)
    calc x ^ 2 * κ ^ ((((2 : ℕ) : ℝ) - 3) / 2) ≤ x ^ 2 * (1 + t) :=
          mul_le_mul_of_nonneg_left (h1.trans hκinv) (sq_nonneg _)
      _ = s := by
          rw [hx2]
          field_simp
      _ ≤ 2 * m * R := by nlinarith [mul_nonneg hm0 hR0]
  · have h1 : κ ^ (((j : ℝ) - 3) / 2) ≤ 1 := by
      refine Real.rpow_le_one hκ0.le hκ1 ?_
      have : (3 : ℝ) ≤ j := by exact_mod_cast hj3
      linarith
    have h2 : x ^ j ≤ (1 + 2 * m) ^ (q + 2) * R := by
      have hone : 1 ≤ (1 + 2 * m) ^ (q + 2) * R := by nlinarith
      rcases le_total x 1 with hx1 | hx1
      · exact (pow_le_one₀ hx0 hx1).trans hone
      · refine (pow_le_pow_right₀ hx1 hjq).trans ?_
        have h3 : x ^ (q + 2) ≤ m ^ (q + 2) * R := by
          refine (pow_le_pow_iff_left₀ (pow_nonneg hx0 _)
            (mul_nonneg (pow_nonneg hm0 _) hR0) two_ne_zero).1 ?_
          have e : (x ^ (q + 2)) ^ 2 = s ^ (q + 2) / (1 + t) ^ (q + 2) := by
            rw [← pow_mul, mul_comm, pow_mul, hx2, div_pow]
          rw [e, div_le_iff₀ (pow_pos ht0 _)]
          have h4 : t ^ q ≤ (1 + t) ^ (q + 2) :=
            (pow_le_pow_left₀ (by linarith) (by linarith) q).trans
              (pow_le_pow_right₀ (by linarith) (by omega))
          have h5 : m ^ (q + 2) ≤ (m ^ (q + 2)) ^ 2 :=
            le_self_pow₀ (one_le_pow₀ hm) two_ne_zero
          have h6 : m ^ (q + 2) * (t ^ q * R ^ 2) ≤
              (m ^ (q + 2)) ^ 2 * ((1 + t) ^ (q + 2) * R ^ 2) :=
            mul_le_mul h5 (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
              (mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)) (sq_nonneg _)
          calc s ^ (q + 2) ≤ _ := hst.trans h6
            _ = (m ^ (q + 2) * R) ^ 2 * (1 + t) ^ (q + 2) := by ring
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ hR0)
        exact pow_le_pow_left₀ hm0 (by linarith) _
    calc x ^ j * κ ^ (((j : ℝ) - 3) / 2) ≤ x ^ j * 1 :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0 _)
      _ ≤ _ := by rwa [mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator `∑ c i • z i ⊗ z i`. -/
noncomputable def sumRankOne {ι : Type*} [Fintype ι] (c : ι → ℝ) (z : ι → V) : V →L[ℝ] V :=
  ∑ i, c i • rankOne ℝ (z i) (z i)

section SumRankOne

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {z : ι → V}

theorem inner_sumRankOne (v w : V) :
    ⟪sumRankOne c z v, w⟫ = ∑ i, c i * (⟪z i, v⟫ * ⟪z i, w⟫) := by
  have e : sumRankOne c z v = ∑ i, c i • (⟪z i, v⟫ • z i) := by
    simp [sumRankOne]
  rw [e, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [real_inner_smul_left, real_inner_smul_left]

theorem isPositive_sumRankOne (hc : ∀ i, 0 ≤ c i) : (sumRankOne c z).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (isPositive_rankOne_self (𝕜 := ℝ) (z i)).smul_of_nonneg (hc i)

theorem norm_sumRankOne_le (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖sumRankOne c z‖ ≤ ∑ i, c i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_rankOne, Real.norm_of_nonneg (hc i)]
  exact mul_le_of_le_one_right (hc i) (mul_le_one₀ (hz i) (norm_nonneg _) (hz i))

theorem trace_sumRankOne_le [FiniteDimensional ℝ V] (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, ‖z i‖ ≤ 1) :
    LinearMap.trace ℝ V (sumRankOne c z : V →ₗ[ℝ] V) ≤ ∑ i, c i := by
  have e : LinearMap.trace ℝ V (sumRankOne c z : V →ₗ[ℝ] V) = ∑ i, c i * ⟪z i, z i⟫ := by
    rw [sumRankOne, ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rankOne, smul_eq_mul]
  rw [e]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hc i) ?_
  rw [real_inner_self_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) (hz i)

end SumRankOne

/-- The minors of the derivative `D` of a centre of mass, of all orders `j ≤ q + 2`. The weights are
`φ i ^ (q + 2)`, and `β i` is the derivative of `φ i`. -/
theorem minorNorm_le_of_weights [FiniteDimensional ℝ V] (hL2 : LemmaTwoForDerivatives V V)
    {ι : Type*} [Fintype ι] {q j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q + 2)
    {φ a : ι → ℝ} {z : ι → V} {β : ι → V →L[ℝ] ℝ} {K D : V →L[ℝ] V} {L R : ℝ}
    (hφ0 : ∀ i, 0 ≤ φ i) (hφ1 : ∀ i, φ i ≤ 1) (hsum : 1 ≤ ∑ i, φ i ^ (q + 2))
    (ha : ∀ i, 1 ≤ a i) (haR : ∀ i, a i ≤ R) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hL0 : 0 ≤ L) (hβ : ∀ i, ‖β i‖ ≤ L)
    (hK : ∀ v, ∑ i, φ i ^ (q + 2) * (a i * (‖v‖ ^ 2 - ⟪z i, v⟫ ^ 2) + 2 * ⟪z i, v⟫ ^ 2) ≤
      ⟪K v, v⟫)
    (hD : ∀ v w, ⟪K (D v), w⟫ =
      ∑ i, ((q + 2 : ℕ) * φ i ^ (q + 1) * β i v) * (a i * ⟪z i, w⟫)) :
    minorNorm j D ≤
      ((1 + 2 * ((q + 2 : ℕ) * L)) * 2 * (1 + 2 * Fintype.card ι)) ^ (q + 2) * R := by
  have ha0 : ∀ i, 0 ≤ a i := fun i => zero_le_one.trans (ha i)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    linarith
  obtain ⟨i₀⟩ := hne
  have hR : 1 ≤ R := (ha i₀).trans (haR i₀)
  have hR0 : 0 ≤ R := by linarith
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hm : 1 ≤ m := by
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
    rw [hmdef]
    exact_mod_cast h1
  set t : ℝ := ∑ i, φ i ^ (q + 2) * a i with ht
  set s : ℝ := ∑ i, φ i ^ q * a i with hs
  have hpow : ∀ (n : ℕ) i, 0 ≤ φ i ^ n := fun n i => pow_nonneg (hφ0 i) n
  have hc : ∀ i, 0 ≤ φ i ^ (q + 2) * a i := fun i => mul_nonneg (hpow _ i) (ha0 i)
  have hbound : ∀ n : ℕ, ∑ i, φ i ^ n * a i ≤ m * R := fun n => by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => φ i ^ n * a i) R fun i _ =>
      (mul_le_of_le_one_left (ha0 i) (pow_le_one₀ (hφ0 i) (hφ1 i))).trans (haR i)
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have ht1 : 1 ≤ t := hsum.trans
    (Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hpow _ i) (ha i))
  have ht0 : 0 < 1 + t := by linarith
  have hti : 0 < (1 + t)⁻¹ := inv_pos.2 ht0
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (hpow _ i) (ha0 i)
  -- the pair of Lemma 2
  set c : ι → ℝ := fun i => (1 + t)⁻¹ * (φ i ^ (q + 2) * a i) with hcdef
  have hc0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg hti.le (hc i)
  have hcsum : ∑ i, c i = (1 + t)⁻¹ * t := (Finset.mul_sum _ _ _).symm
  have hcsum' : ∑ i, c i = 1 - (1 + t)⁻¹ := by
    rw [hcsum]
    linear_combination inv_mul_cancel₀ ht0.ne'
  set H : V →L[ℝ] V := sumRankOne c z with hH
  have hHnorm : ‖H‖ ≤ 1 - (1 + t)⁻¹ := by
    rw [← hcsum']
    exact norm_sumRankOne_le hc0 hz
  have hHin : ∀ v w, ⟪H v, w⟫ =
      (1 + t)⁻¹ * ∑ i, φ i ^ (q + 2) * a i * (⟪z i, v⟫ * ⟪z i, w⟫) := fun v w => by
    rw [hH, inner_sumRankOne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hcdef]
      ring
  have hKK : ∀ v, (1 + t) * ‖v‖ ^ 2 - ∑ i, φ i ^ (q + 2) * a i * (⟪z i, v⟫ * ⟪z i, v⟫) ≤
      2 * ⟪K v, v⟫ := fun v => by
    have hsq : ∀ i, ⟪z i, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
      have h1 := abs_real_inner_le_norm (z i) v
      have h2 : |⟪z i, v⟫| ≤ ‖v‖ := h1.trans (mul_le_of_le_one_left (norm_nonneg _) (hz i))
      exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h1 : ‖v‖ ^ 2 ≤ ⟪K v, v⟫ := by
      refine le_trans ?_ (hK v)
      calc ‖v‖ ^ 2 ≤ (∑ i, φ i ^ (q + 2)) * ‖v‖ ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hsum
        _ = ∑ i, φ i ^ (q + 2) * ‖v‖ ^ 2 := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hpow _ i)
      nlinarith [hsq i, ha i, sq_nonneg ⟪z i, v⟫,
        mul_nonneg (sub_nonneg.2 (ha i)) (sub_nonneg.2 (hsq i))]
    have h2 : t * ‖v‖ ^ 2 - ∑ i, φ i ^ (q + 2) * a i * (⟪z i, v⟫ * ⟪z i, v⟫) ≤ ⟪K v, v⟫ := by
      refine le_trans ?_ (hK v)
      rw [ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 : 0 ≤ φ i ^ (q + 2) * (2 * ⟪z i, v⟫ ^ 2) :=
        mul_nonneg (hpow _ i) (mul_nonneg zero_le_two (sq_nonneg _))
      calc _ = φ i ^ (q + 2) * (a i * (‖v‖ ^ 2 - ⟪z i, v⟫ ^ 2)) := by ring
        _ ≤ _ := by
          rw [mul_add (φ i ^ (q + 2))]
          linarith
    linarith
  set K' : V →L[ℝ] V := (2 * (1 + t)⁻¹) • K with hK'
  have hpair : BarycentrePair H K' :=
    { pos := isPositive_sumRankOne hc0
      trace_le := (trace_sumRankOne_le hc0 hz).trans (by rw [hcsum']; linarith)
      lt_one := by linarith
      le := fun v => by
        rw [hHin, hK', _root_.smul_apply, real_inner_smul_left]
        have h1 := mul_le_mul_of_nonneg_left (hKK v) hti.le
        have e : (1 + t)⁻¹ * ((1 + t) * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
        rw [mul_sub, e] at h1
        linarith }
  set B : V →L[ℝ] V := K' ∘L D with hB
  set b : ℝ := (q + 2 : ℕ) * L with hb
  have hb0 : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hL0
  set e : ℝ := 2 * b * √(s / (1 + t)) with he
  have he0 : 0 ≤ e := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hBv : ∀ v w, ⟪B v, w⟫ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫ := fun v w => by
    have h1 : (∑ i, ((q + 2 : ℕ) * φ i ^ (q + 1) * β i v) * (a i * ⟪z i, w⟫)) ^ 2 ≤
        (∑ i, φ i ^ q * a i * (b * ‖v‖) ^ 2) *
          ∑ i, φ i ^ (q + 2) * a i * (⟪z i, w⟫ * ⟪z i, w⟫) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (mul_nonneg (hpow _ i) (ha0 i)) (sq_nonneg _))
        (fun i _ => mul_nonneg (hc i) (mul_self_nonneg _)) fun i _ => ?_
      have h2 : ((q + 2 : ℕ) * β i v) ^ 2 ≤ (b * ‖v‖) ^ 2 := by
        rw [← sq_abs ((q + 2 : ℕ) * β i v), abs_mul, Nat.abs_cast]
        refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ?_ 2
        rw [hb, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact ((β i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hβ i) (norm_nonneg _))
      have h3 : 0 ≤ φ i ^ (2 * q + 2) * a i ^ 2 * ⟪z i, w⟫ ^ 2 :=
        mul_nonneg (mul_nonneg (hpow _ i) (sq_nonneg _)) (sq_nonneg _)
      calc _ = φ i ^ (2 * q + 2) * a i ^ 2 * ⟪z i, w⟫ ^ 2 * ((q + 2 : ℕ) * β i v) ^ 2 := by ring
        _ ≤ φ i ^ (2 * q + 2) * a i ^ 2 * ⟪z i, w⟫ ^ 2 * (b * ‖v‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have h4 : ⟪B v, w⟫ = 2 * (1 + t)⁻¹ *
        ∑ i, ((q + 2 : ℕ) * φ i ^ (q + 1) * β i v) * (a i * ⟪z i, w⟫) := by
      rw [hB, hK', ContinuousLinearMap.comp_apply, _root_.smul_apply,
        real_inner_smul_left, hD]
    have h5 : e ^ 2 = 4 * b ^ 2 * (s * (1 + t)⁻¹) := by
      rw [he, mul_pow, Real.sq_sqrt (div_nonneg hs0 ht0.le), div_eq_mul_inv]
      ring
    rw [h4, mul_pow, h5, hHin]
    have h6 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (2 * (1 + t)⁻¹))
    refine h6.trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← hs]
    ring
  have hmain := hL2 H K' B D e hpair he0 hBv hB.symm j hj
  refine hmain.trans ?_
  have hκ : (1 + t)⁻¹ ≤ 1 - ‖H‖ := by linarith
  have hκ1 : 1 - ‖H‖ ≤ 1 := by linarith [norm_nonneg H]
  have hreal := sqrt_pow_mul_rpow_le (q := q) (j := j) hm hR hs0 (hbound q) ht1 (hbound _)
    (sum_pow_le q hφ0 ha haR) hκ hκ1 hj hjq
  have h1b : 1 ≤ 1 + 2 * b := by linarith
  have h7 : (2 * b) ^ j ≤ (1 + 2 * b) ^ (q + 2) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) j).trans (pow_le_pow_right₀ h1b hjq)
  have h8 : (2 : ℝ) ^ (j - 1) ≤ 2 ^ (q + 2) := pow_le_pow_right₀ one_le_two (by omega)
  have h9 : (2 * b) ^ j * 2 ^ (j - 1) ≤ (1 + 2 * b) ^ (q + 2) * 2 ^ (q + 2) :=
    mul_le_mul h7 h8 (by positivity) (by positivity)
  have h10 : 0 ≤ √(s / (1 + t)) ^ j * (1 - ‖H‖) ^ (((j : ℝ) - 3) / 2) :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (hti.le.trans hκ) _)
  calc e ^ j * (2 ^ (j - 1) * (1 - ‖H‖) ^ (((j : ℝ) - 3) / 2))
      = (2 * b) ^ j * 2 ^ (j - 1) *
          (√(s / (1 + t)) ^ j * (1 - ‖H‖) ^ (((j : ℝ) - 3) / 2)) := by
        rw [he, mul_pow (2 * b)]
        ring
    _ ≤ (1 + 2 * b) ^ (q + 2) * 2 ^ (q + 2) * ((1 + 2 * m) ^ (q + 2) * R) :=
        mul_le_mul h9 hreal h10 (by positivity)
    _ = ((1 + 2 * b) * 2 * (1 + 2 * m)) ^ (q + 2) * R := by
        rw [mul_pow, mul_pow]
        ring

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
