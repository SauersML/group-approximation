/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CyclicMeasureFreeFactors.Levels

/-!
# Almost every point has a level

For a uniform odometer and elements `q j`, `j < d`, that are far enough apart (`hsep`), almost every point has
only finitely many `l` with `act l x`, if the blocks with the number `l` have the length `2 ^ ((d + 2) l)`
(`Odometer.ae_good`).

A block with the number `l` is marked with probability `2 ^ (-l)`. At a given place a point is a candidate
with probability at least `2 ^ (-(l + 2) d)`, and there are about `2 ^ ((d + 2) l)` places in a block, up to a
constant factor, at which these events are independent. So the block is bad with probability at most
`exp (-c 4 ^ l)`, up to a factor that is only exponential in `l`. The sum over `l` converges, and the lemma of
Borel and Cantelli gives the claim.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

open MeasureTheory

namespace Odometer

variable {Γ : Type*} [Group Γ] {g : Γ} {X : Type*} [MulAction Γ X] [MeasurableSpace X]
  {O : Odometer g X} {μ : Measure X}

theorem real_mark (hU : O.IsUniform μ) (K l : ℕ) : μ.real {x | O.mark K l x} = (1 / 2 : ℝ) ^ l := by
  have h := hU Unit Unit (fun _ _ => 1) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (K * l + l)
    (Fintype.piFinset fun _ : Unit => Fintype.piFinset fun _ : Unit => Finset.range (2 ^ (K * l))) (by
      intro h hh i j
      have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hh i) j)
      exact h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  have hset : {x | O.mark K l x} = {x | (fun (_ _ : Unit) => O.res (K * l + l) ((1 : Γ) • x)) ∈
      Fintype.piFinset fun _ : Unit => Fintype.piFinset fun _ : Unit => Finset.range (2 ^ (K * l))} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Fintype.mem_piFinset]
    constructor
    · intro hx _
      rw [Fintype.mem_piFinset]
      intro _
      rw [Finset.mem_range, one_smul]
      exact hx
    · intro hx
      have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 (hx ()) ())
      rw [one_smul] at h1
      exact h1
  have h2 : (2 : ℝ) ^ (K * l) ≠ 0 := by positivity
  rw [hset, h]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one,
    Finset.card_range]
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, div_mul_eq_div_div, div_self h2, one_div_pow]

theorem real_fail (hU : O.IsUniform μ) {N d : ℕ} (z : Fin N → Fin d → Γ)
    (hz : ∀ i j i' j', z i j * (z i' j')⁻¹ ∈ Subgroup.zpowers g → i = i' ∧ j = j') (m : ℕ)
    (U : Finset ℕ) (hUm : ∀ u ∈ U, u < 2 ^ m) :
    μ.real {x | ∀ i, ∃ j, O.res m (z i j • x) ∉ U} = (1 - ((U.card : ℝ) / 2 ^ m) ^ d) ^ N := by
  classical
  have h := hU (Fin N) (Fin d) z hz m
    (Fintype.piFinset fun _ : Fin N => (Fintype.piFinset fun _ : Fin d => Finset.range (2 ^ m)) \
      Fintype.piFinset fun _ : Fin d => U)
    (fun _ hh i j => Finset.mem_range.1 (Fintype.mem_piFinset.1
      (Finset.mem_sdiff.1 (Fintype.mem_piFinset.1 hh i)).1 j))
  have hset : {x | ∀ i, ∃ j, O.res m (z i j • x) ∉ U} = {x | (fun i j => O.res m (z i j • x)) ∈
      Fintype.piFinset fun _ : Fin N => (Fintype.piFinset fun _ : Fin d => Finset.range (2 ^ m)) \
        Fintype.piFinset fun _ : Fin d => U} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fintype.mem_piFinset, Finset.mem_sdiff, Finset.mem_range, not_forall]
    exact ⟨fun hx i => ⟨fun j => O.res_lt _ _, hx i⟩, fun hx i => (hx i).2⟩
  have hsub : (Fintype.piFinset fun _ : Fin d => U) ⊆
      Fintype.piFinset fun _ : Fin d => Finset.range (2 ^ m) :=
    Fintype.piFinset_subset _ _ fun _ u hu => Finset.mem_range.2 (hUm u hu)
  have hcU : U.card ≤ 2 ^ m := by
    have h1 := Finset.card_le_card (s := U) (t := Finset.range (2 ^ m)) fun u hu =>
      Finset.mem_range.2 (hUm u hu)
    rwa [Finset.card_range] at h1
  have hle : U.card ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hcU d
  have hA : ((2 : ℝ) ^ m) ^ d ≠ 0 := by positivity
  rw [hset, h, Fintype.card_piFinset_const, Finset.card_sdiff_of_subset hsub, Fintype.card_piFinset_const,
    Fintype.card_piFinset_const, Finset.card_range, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← div_pow, sub_div,
    div_self hA, ← div_pow]

variable [IsProbabilityMeasure μ]

theorem real_bad_le (hU : O.IsUniform μ) (K r : ℕ) {d : ℕ} (q : Fin d → Γ) {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hsep : ∀ (i j : Fin d) (n : ℤ), (k₀ : ℤ) ∣ n → q i * g ^ n * (q j)⁻¹ ∈ Subgroup.zpowers g →
      i = j ∧ n = 0)
    (l N : ℕ) (hN : ∀ t < N, r + k₀ * t + r < 2 ^ (K * l)) :
    μ.real {x | O.bad K r q l x} ≤
      2 ^ (K * l) * (1 - (((middle K r l).card : ℝ) / 2 ^ (K * (l + 1) + (l + 1))) ^ d) ^ N := by
  have hsub : {x | O.bad K r q l x} ⊆ ⋃ ρ ∈ Finset.range (2 ^ (K * l)), {x | ∀ t : Fin N, ∃ j : Fin d,
      O.res (K * (l + 1) + (l + 1)) ((q j * g ^ (((r + k₀ * t : ℕ) : ℤ) - (ρ : ℤ))) • x) ∉
        middle K r l} := by
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨O.res (K * l) x, Finset.mem_range.2 (O.res_lt _ _), fun t => ?_⟩
    have hx' : O.bad K r q l x := hx
    have h := hx' (r + k₀ * t) (Nat.le_add_right _ _) (hN t t.2)
    simp only [cand, not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by rw [mul_smul]; exact hj⟩
  have hone : ∀ ρ ∈ Finset.range (2 ^ (K * l)), μ.real {x | ∀ t : Fin N, ∃ j : Fin d,
      O.res (K * (l + 1) + (l + 1)) ((q j * g ^ (((r + k₀ * t : ℕ) : ℤ) - (ρ : ℤ))) • x) ∉
        middle K r l} =
      (1 - (((middle K r l).card : ℝ) / 2 ^ (K * (l + 1) + (l + 1))) ^ d) ^ N := by
    intro ρ _
    refine real_fail hU (fun (t : Fin N) (j : Fin d) => q j * g ^ (((r + k₀ * t : ℕ) : ℤ) - (ρ : ℤ)))
      ?_ _ _ ?_
    · intro t j t' j' h
      have h1 : ∀ A B : ℤ, q j * g ^ A * (q j' * g ^ B)⁻¹ = q j * g ^ (A - B) * (q j')⁻¹ := by
        intro A B
        rw [zpow_sub, mul_inv_rev]
        simp only [mul_assoc]
      have h2 : (((r + k₀ * t : ℕ) : ℤ) - (ρ : ℤ)) - (((r + k₀ * t' : ℕ) : ℤ) - (ρ : ℤ)) =
          (k₀ : ℤ) * (((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ)) := by
        push_cast
        ring
      have h' : q j * g ^ (((r + k₀ * t : ℕ) : ℤ) - (ρ : ℤ)) *
          (q j' * g ^ (((r + k₀ * t' : ℕ) : ℤ) - (ρ : ℤ)))⁻¹ ∈ Subgroup.zpowers g := h
      rw [h1, h2] at h'
      obtain ⟨h3, h4⟩ := hsep j j' _ (dvd_mul_right _ _) h'
      have h5 : ((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ) = 0 :=
        (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast hk₀.ne')
      exact ⟨Fin.ext (by omega), h3⟩
    · intro u hu
      have h1 := (Finset.mem_Ico.1 hu).2
      have h2 : 2 ^ (K * (l + 1)) ≤ 2 ^ (K * (l + 1) + (l + 1)) :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
      exact (h1.trans_le (Nat.sub_le _ _)).trans_le h2
  calc μ.real {x | O.bad K r q l x} ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ = 2 ^ (K * l) * (1 - (((middle K r l).card : ℝ) / 2 ^ (K * (l + 1) + (l + 1))) ^ d) ^ N := by
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]

/-- The probability that a block is bad. -/
theorem exists_real_bad_le (hU : O.IsUniform μ) (r : ℕ) {d : ℕ} (q : Fin d → Γ) {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hsep : ∀ (i j : Fin d) (n : ℤ), (k₀ : ℤ) ∣ n → q i * g ^ n * (q j)⁻¹ ∈ Subgroup.zpowers g →
      i = j ∧ n = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ l₁ : ℕ, ∀ l ≥ l₁, μ.real {x | O.bad (d + 2) r q l x} ≤
      2 ^ ((d + 2) * l) * Real.exp (-(c * 4 ^ l)) := by
  have hk₀' : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  refine ⟨1 / (2 * k₀ * 4 ^ d), by positivity, 4 * r + 2 * k₀, fun l hl => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ ((d + 2) * l) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ ((d + 2) * (l + 1)) := ⟨_, rfl⟩
  have hB1 : 4 * r + 2 * k₀ ≤ B := by
    have h1 : l < 2 ^ l := Nat.lt_two_pow_self
    have h2 : 2 ^ l ≤ 2 ^ ((d + 2) * l) :=
      Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left l (by omega))
    rw [hB]
    exact le_trans hl (h1.le.trans h2)
  have hAB : B ≤ A := by
    rw [hA, hB]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.le_succ l))
  -- the number of places
  obtain ⟨N, m, hNm, hm⟩ : ∃ N m : ℕ, k₀ * N + m = B - 2 * r ∧ m < k₀ :=
    ⟨(B - 2 * r) / k₀, (B - 2 * r) % k₀, Nat.div_add_mod _ _, Nat.mod_lt _ hk₀⟩
  have hN : ∀ t < N, r + k₀ * t + r < 2 ^ ((d + 2) * l) := by
    intro t ht
    have h1 : k₀ * (t + 1) ≤ k₀ * N := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_succ] at h1
    rw [← hB]
    omega
  have hN2 : B ≤ 2 * (k₀ * N) := by omega
  refine (real_bad_le hU (d + 2) r q hk₀ hsep l N hN).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the probability of one place
  have hcard : A ≤ 2 * (middle (d + 2) r l).card := by
    rw [middle, Nat.card_Ico, ← hA]
    omega
  have hcard' : (middle (d + 2) r l).card ≤ A := by
    rw [middle, Nat.card_Ico, ← hA]
    omega
  have hA0 : (0 : ℝ) < A := by
    rw [hA]
    positivity
  have hM : (2 : ℝ) ^ ((d + 2) * (l + 1) + (l + 1)) = A * 2 ^ (l + 1) := by
    rw [hA, pow_add, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (1 / 2 : ℝ) ^ (l + 2) ≤
      ((middle (d + 2) r l).card : ℝ) / 2 ^ ((d + 2) * (l + 1) + (l + 1)) := by
    have h1 : (A : ℝ) ≤ 2 * ((middle (d + 2) r l).card : ℝ) := by exact_mod_cast hcard
    have h2 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
    have h3 : (2 : ℝ) ^ (l + 2) = 2 ^ (l + 1) * 2 := pow_succ _ _
    rw [hM, one_div_pow, div_le_div_iff₀ (pow_pos two_pos _) (mul_pos hA0 h2), h3]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2.le]
  have hp1 : ((middle (d + 2) r l).card : ℝ) / 2 ^ ((d + 2) * (l + 1) + (l + 1)) ≤ 1 := by
    rw [hM, div_le_one (mul_pos hA0 (pow_pos two_pos _))]
    have h1 : ((middle (d + 2) r l).card : ℝ) ≤ A := by exact_mod_cast hcard'
    have h2 : (1 : ℝ) ≤ 2 ^ (l + 1) := one_le_pow₀ (by norm_num)
    exact h1.trans (le_mul_of_one_le_right hA0.le h2)
  have hδ : ((1 / 2 : ℝ) ^ (l + 2)) ^ d = 1 / (2 ^ (d * l) * 4 ^ d) := by
    have h1 : (2 : ℝ) ^ ((l + 2) * d) = 2 ^ (d * l) * 4 ^ d := by
      have h2 : (l + 2) * d = d * l + 2 * d := by ring
      rw [h2, pow_add, pow_mul (2 : ℝ) 2 d]
      norm_num
    rw [← pow_mul, one_div_pow, h1]
  have hB' : (B : ℝ) = 2 ^ (d * l) * 4 ^ l := by
    have h2 : (d + 2) * l = d * l + 2 * l := by ring
    rw [hB, Nat.cast_pow, Nat.cast_ofNat, h2, pow_add, pow_mul (2 : ℝ) 2 l]
    norm_num
  have hexp : 1 / (2 * (k₀ : ℝ) * 4 ^ d) * 4 ^ l ≤ N * (1 / (2 ^ (d * l) * 4 ^ d)) := by
    have h1 : (2 : ℝ) ^ (d * l) * 4 ^ l ≤ 2 * (k₀ * N) := by
      rw [← hB']
      exact_mod_cast hN2
    rw [one_div_mul_eq_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (4 : ℝ) ^ l * (2 ^ (d * l) * 4 ^ d) = (2 ^ (d * l) * 4 ^ l) * 4 ^ d := by ring
      _ ≤ (2 * (k₀ * N)) * 4 ^ d := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = N * (2 * k₀ * 4 ^ d) := by ring
  have h0 : 0 ≤ 1 - (((middle (d + 2) r l).card : ℝ) / 2 ^ ((d + 2) * (l + 1) + (l + 1))) ^ d :=
    sub_nonneg.2 (pow_le_one₀ (by positivity) hp1)
  have h1 : 1 - (((middle (d + 2) r l).card : ℝ) / 2 ^ ((d + 2) * (l + 1) + (l + 1))) ^ d ≤
      Real.exp (-(1 / (2 ^ (d * l) * 4 ^ d))) := by
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    rw [← hδ]
    exact sub_le_sub_left (pow_le_pow_left₀ (by positivity) hp d) 1
  calc (1 - (((middle (d + 2) r l).card : ℝ) / 2 ^ ((d + 2) * (l + 1) + (l + 1))) ^ d) ^ N
      ≤ Real.exp (-(1 / (2 ^ (d * l) * 4 ^ d))) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-(N * (1 / (2 ^ (d * l) * 4 ^ d)))) := by rw [← Real.exp_natCast_mul, mul_neg]
    _ ≤ Real.exp (-(1 / (2 * (k₀ : ℝ) * 4 ^ d) * 4 ^ l)) := Real.exp_le_exp.2 (neg_le_neg hexp)

/-- The exponential function beats every power. -/
theorem exp_bound {c : ℝ} (hc : 0 < c) (K l : ℕ) :
    2 ^ (K * (l + 1)) * (2 ^ (K * (l + 1)) * (2 ^ (K * l) * Real.exp (-(c * 4 ^ l)))) ≤
      (2 ^ K) ^ 2 * ((2 * K + 1).factorial : ℝ) / c ^ (2 * K + 1) * (1 / 4) ^ l := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4 ^ l := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (K * l) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ (by norm_num)
  have hBT : B ^ 2 = T ^ K := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h5 : K * l * 2 = 2 * (l * K) := by ring
    rw [hB, hT, h4, ← pow_mul, ← pow_mul, ← pow_mul, h5]
  have hB3 : B ^ 3 ≤ T ^ (2 * K) := by
    calc B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
      _ = (B ^ 2) ^ 2 := by ring
      _ = T ^ (2 * K) := by rw [hBT, ← pow_mul, mul_comm K 2]
  have hF : (0 : ℝ) < ((2 * K + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcT : 0 < c * T := mul_pos hc hT0
  have hexp : Real.exp (-(c * T)) ≤ ((2 * K + 1).factorial : ℝ) / (c * T) ^ (2 * K + 1) := by
    have h := (div_le_iff₀ hF).1 (Real.pow_div_factorial_le_exp (c * T) hcT.le (2 * K + 1))
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    exact h.trans_eq (mul_comm _ _)
  have hA : (2 : ℝ) ^ (K * (l + 1)) = 2 ^ K * B := by
    rw [hB, Nat.mul_add, Nat.mul_one, pow_add]
    exact mul_comm _ _
  rw [← hT, ← hB, hA]
  calc 2 ^ K * B * (2 ^ K * B * (B * Real.exp (-(c * T)))) =
      (2 ^ K) ^ 2 * (B ^ 3 * Real.exp (-(c * T))) := by ring
    _ ≤ (2 ^ K) ^ 2 * (T ^ (2 * K) * (((2 * K + 1).factorial : ℝ) / (c * T) ^ (2 * K + 1))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul hB3 hexp (Real.exp_pos _).le (by positivity)
    _ = (2 ^ K) ^ 2 * ((2 * K + 1).factorial : ℝ) / c ^ (2 * K + 1) * (1 / 4) ^ l := by
      have hP : T ^ (2 * K) ≠ 0 := (pow_pos hT0 _).ne'
      have h6 : (c * T) ^ (2 * K + 1) = T ^ (2 * K) * (c ^ (2 * K + 1) * T) := by ring
      have h7 : T ^ (2 * K) * (((2 * K + 1).factorial : ℝ) / (T ^ (2 * K) * (c ^ (2 * K + 1) * T))) =
          ((2 * K + 1).factorial : ℝ) / (c ^ (2 * K + 1) * T) := by
        rw [← mul_div_assoc, mul_div_mul_left _ _ hP]
      rw [h6, h7, one_div_pow, ← hT]
      ring

/-- **Almost every point has a level.** -/
theorem ae_good (hU : O.IsUniform μ) (hres : ∀ m, Measurable (O.res m))
    (hpres : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) (r : ℕ) {d : ℕ} (q : Fin d → Γ)
    {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hsep : ∀ (i j : Fin d) (n : ℤ), (k₀ : ℤ) ∣ n → q i * g ^ n * (q j)⁻¹ ∈ Subgroup.zpowers g →
      i = j ∧ n = 0) :
    ∀ᵐ x ∂μ, O.good (d + 2) r q x := by
  obtain ⟨c, hc, l₁, hbad⟩ := exists_real_bad_le hU r q hk₀ hsep
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 ^ (d + 2)) ^ 2 * ((2 * (d + 2) + 1).factorial : ℝ) /
      c ^ (2 * (d + 2) + 1) := ⟨_, rfl⟩
  have hact : ∀ l ≥ l₁, μ.real {x | O.act (d + 2) r q l x} ≤ (1 / 2 : ℝ) ^ (l + 1) + C * (1 / 4) ^ l := by
    intro l hl
    have hsub : {x | O.act (d + 2) r q l x} ⊆ {x | O.mark (d + 2) (l + 1) x} ∪
        ⋃ i ∈ Finset.range (2 ^ ((d + 2) * (l + 1))), ⋃ ρ ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
          (fun x : X => g ^ ((i : ℤ) - (ρ : ℤ)) • x) ⁻¹' {x | O.bad (d + 2) r q l x} := by
      rintro x (hx | ⟨i, hi, hx⟩)
      · exact Or.inl hx
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, Set.mem_iUnion₂.2
          ⟨O.res ((d + 2) * (l + 1)) x, Finset.mem_range.2 (O.res_lt _ _), hx⟩⟩)
    have hm : NullMeasurableSet {x | O.bad (d + 2) r q l x} μ :=
      (measurableSet_setOfPred.2 (measurable_bad hres (fun γ => (hpres γ).measurable)
        (d + 2) r q l)).nullMeasurableSet
    have h2 : ∀ i ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
        μ.real (⋃ ρ ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
          (fun x : X => g ^ ((i : ℤ) - (ρ : ℤ)) • x) ⁻¹' {x | O.bad (d + 2) r q l x}) ≤
        2 ^ ((d + 2) * (l + 1)) * μ.real {x | O.bad (d + 2) r q l x} := by
      intro i _
      have h4 : ∀ ρ ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
          μ.real ((fun x : X => g ^ ((i : ℤ) - (ρ : ℤ)) • x) ⁻¹' {x | O.bad (d + 2) r q l x}) =
            μ.real {x | O.bad (d + 2) r q l x} := fun ρ _ =>
        (hpres (g ^ ((i : ℤ) - (ρ : ℤ)))).measureReal_preimage hm
      refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : μ.real (⋃ i ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
        ⋃ ρ ∈ Finset.range (2 ^ ((d + 2) * (l + 1))),
          (fun x : X => g ^ ((i : ℤ) - (ρ : ℤ)) • x) ⁻¹' {x | O.bad (d + 2) r q l x}) ≤
        2 ^ ((d + 2) * (l + 1)) * (2 ^ ((d + 2) * (l + 1)) * μ.real {x | O.bad (d + 2) r q l x}) := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · exact (real_mark hU (d + 2) (l + 1)).le
    · refine h3.trans (le_trans ?_ ((exp_bound hc (d + 2) l).trans (le_of_eq (by rw [hC]))))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbad l hl) (by positivity))
        (by positivity)
  have hsum : ∑' l, μ {x | O.act (d + 2) r q (l + l₁) x} ≠ ⊤ := by
    have h1 : Summable fun l : ℕ => (1 / 2 : ℝ) ^ (l + (l₁ + 1)) + C * (1 / 4) ^ (l + l₁) :=
      ((summable_nat_add_iff (l₁ + 1)).2
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).add
      (((summable_nat_add_iff l₁).2
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))).mul_left C)
    refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (_root_.tsum_le_tsum fun l => ?_)
    rw [← ofReal_measureReal (measure_ne_top μ {x | O.act (d + 2) r q (l + l₁) x})]
    exact ENNReal.ofReal_le_ofReal (hact (l + l₁) (Nat.le_add_left _ _))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hx
  refine ⟨a + l₁, fun l' hl' hact' => ha (l' - l₁) (by omega) ?_⟩
  have h1 : l' - l₁ + l₁ = l' := by omega
  show O.act (d + 2) r q (l' - l₁ + l₁) x
  rw [h1]
  exact hact'

end Odometer

end CyclicMeasureFreeFactors
