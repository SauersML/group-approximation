/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Decay
public import FiniteRangeExclusion.Tasep.WalkTail

/-!
# A uniform bound for the walk side of the kernel

The stopped walk expectation decays exponentially in the second variable of the kernel and in
the starting point far below the boundary, uniformly in the mesh.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

/-- The values beyond the range of the formula with a nonnegative power. -/
theorem abs_Bfun_far {t : ℝ} (ht : 0 ≤ t) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ)
    (hk : v' - w + (m' - j : ℕ) < 0) : |Bfun t m' v' j w|
      ≤ (4 / 3 : ℝ) ^ (v' - w + (m' - j : ℕ)) * (3 / 2) ^ (m' - j) * Real.exp (-t / 6) := by
  set k := m' - j with hkd
  set N : ℤ := v' - w + k with hN
  have h := Sbar_eq_zero_circle (r := 1 / 3) (by norm_num) (by norm_num) t k w v'
  have hS : |Sbar t k w v'| ≤ (3 / 2 : ℝ) ^ (-N) * 3 ^ k * Real.exp (t / 3) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    refine norm_avg_le fun θ => ?_
    have hω : ‖circleMap 0 (1 / 3) θ‖ = 1 / 3 := by
      rw [norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have h1 : 2 / 3 ≤ ‖1 - circleMap 0 (1 / 3) θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (circleMap 0 (1 / 3) θ)
      rw [norm_one, hω] at this
      linarith
    have hre : (circleMap 0 (1 / 3) θ).re ≤ 1 / 3 := by
      have := Complex.re_le_norm (circleMap 0 (1 / 3) θ)
      rwa [hω] at this
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, hω, Complex.norm_exp, ← hN]
    refine mul_le_mul (mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity))
      (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, N = -(n : ℤ) := ⟨(-N).toNat, by omega⟩
      rw [hn, neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) ?_ _
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) h1
      rwa [inv_div] at this
    · rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    · rw [Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left hre ht
      linarith
  unfold Bfun
  rw [← hkd, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.abs_exp, abs_of_pos (zpow_pos two_pos _)]
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  have e1 : (2 : ℝ) ^ (v' - w) = 2 ^ N * (2 ^ k)⁻¹ := by
    rw [← zpow_natCast (2 : ℝ) k, ← zpow_neg, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have e2 : Real.exp (-t / 2) * Real.exp (t / 3) = Real.exp (-t / 6) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : (4 / 3 : ℝ) ^ N = 2 ^ N * ((3 / 2) ^ N)⁻¹ := by
    rw [← inv_zpow, ← mul_zpow]
    norm_num
  have e4 : (3 / 2 : ℝ) ^ k = 3 ^ k * (2 ^ k)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
  rw [← e2, e1, e3, e4, zpow_neg]
  ring

/-- `|Bfun|` is the norm of the circle integral. -/
theorem abs_Bfun_eq {r : ℝ} (h0 : 0 < r) (h2 : r < 2) (t : ℝ) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ)
    (hk : 0 ≤ v' - w + (m' - j : ℕ)) :
    |Bfun t m' v' j w|
      = ‖core (v' - w + (m' - j : ℕ)).toNat (-((m' - j : ℕ) : ℤ)) t r‖ := by
  rw [← Bfun_eq_core h0 h2 t m' v' j w hk, Complex.norm_real, Real.norm_eq_abs]

variable {α : Type*} {l : Filter α}

/-- The number of levels in the scaling limit. -/
theorem tendsto_levels {δ t : α → ℝ} {m : α → ℕ} {e : α → ℝ} {T X D : ℝ}
    (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hX : Tendsto (fun i => δ i ^ 2 * (t i / 4 - e i - m i)) l (𝓝 X))
    (hD : Tendsto (fun i => δ i * (t i / 2 - e i - 2 * m i)) l (𝓝 D)) :
    Tendsto (fun i => δ i ^ 3 * m i) l (𝓝 (T / 2)) := by
  have h := ((htime.div_const 4).sub ((h0.pow 2).mul hD)).add (h0.mul hX)
  have e0 : 2 * T / 4 - 0 ^ 2 * D + 0 * X = T / 2 := by ring
  rw [e0] at h
  exact h.congr fun i => by ring

set_option maxHeartbeats 1600000 in
/-- **The uniform bound for the walk side.** -/
theorem exists_walk_bound {δ t : α → ℝ} {m' : α → ℕ} {v' c : α → ℤ} {y : α → ℕ → ℤ}
    {T X D C L μ : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hδ : ∀ i, 0 < δ i) (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hX : Tendsto (fun i => δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i)) l (𝓝 X))
    (hD : Tendsto (fun i => δ i * (t i / 2 - (v' i - c i) - 2 * m' i)) l (𝓝 D))
    (hyb : ∀ᶠ i in l, ∀ j ≤ m' i, |δ i * (y i j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ k : ℤ, -L ≤ δ i * k → ∀ w : ℤ,
      |(δ i)⁻¹ * walkSum (y i) (Bfun (t i) (m' i) (v' i - k)) (m' i + 1) 0 w|
        ≤ K * Real.exp (-(δ i * k) / 2) * Real.exp (μ * min (δ i * (w - c i)) 0) := by
  set Kd : ℝ := |X| + |D| + C + C * T + L + 3 with hKd
  have hCT : 0 ≤ C * T := mul_nonneg hC hT.le
  have hKd0 : 0 ≤ Kd := by positivity
  obtain ⟨M, κ, δ₀, hM, hκ, hδ₀, hdec⟩ := exists_decay (K := Kd) (C := C) hT hKd0 hC
  set κ2 : ℝ := min (κ / 2) (T / (40 * (51 / 100 * T) ^ 3)) with hκ2
  have hκ20 : 0 < κ2 := lt_min (half_pos hκ) (by positivity)
  set M2 : ℝ := max (M * Real.exp (C + C * Real.sqrt (C / (κ / 2)))) (40 / T) with hM2
  have hM20 : 0 ≤ M2 := le_max_of_le_left (mul_nonneg hM.le (Real.exp_nonneg _))
  set A : ℝ := μ * C + μ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set K : ℝ := M2 * Real.exp (μ * C + A * Real.sqrt (A / κ2) + μ * C) with hK
  have hMK : M2 * Real.exp (μ * C) ≤ K := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM20
    have h1 : 0 ≤ A * Real.sqrt (A / κ2) := mul_nonneg hA0 (Real.sqrt_nonneg _)
    have h2 : 0 ≤ μ * C := mul_nonneg hμ hC
    linarith
  refine ⟨K, mul_nonneg hM20 (Real.exp_nonneg _), ?_⟩
  set δ₁ : ℝ := min δ₀ (min (1 / 80) (T / (4 * (Kd + 2)))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (lt_min (by norm_num) (div_pos hT (by positivity)))
  have hm3 := tendsto_levels (e := fun i => (v' i : ℝ) - c i) h0 htime hX hD
  have near1 : ∀ (f : α → ℝ) (x : ℝ), Tendsto f l (𝓝 x) → ∀ᶠ i in l, |f i - x| ≤ 1 := by
    intro f x hf
    filter_upwards [Metric.tendsto_nhds.1 hf 1 one_pos] with i hi
    exact (Real.dist_eq (f i) x ▸ hi).le
  have htime' : Tendsto (fun i => δ i ^ 3 * t i / 2) l (𝓝 T) := by
    have := htime.div_const 2
    rwa [mul_div_cancel_left₀ T two_ne_zero] at this
  have hμδ : ∀ᶠ i in l, μ * δ i ≤ 1 := by
    have := h0.const_mul μ
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [h0.eventually_le_const hδ₁0,
    htime'.eventually_const_le (show 99 / 100 * T < T by linarith),
    htime'.eventually_le_const (show T < 101 / 100 * T by linarith),
    near1 _ _ hX, near1 _ _ hD,
    hm3.eventually_le_const (show T / 2 < 51 / 100 * T by linarith),
    hyb, hμδ] with i a1 a2 a3 a4 a5 a6 a8 a9 k hk w
  have hd := hδ i
  have hd80 : δ i ≤ 1 / 80 := a1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : δ i ≤ 1 := hd80.trans (by norm_num)
  have hd2 : δ i * (4 * (Kd + 2)) ≤ T := by
    have := a1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the kernel estimate at every point beyond the boundary
  have hest : ∀ (j : ℕ) (v : ℤ), j ≤ m' i → y i j < v →
      |(δ i)⁻¹ * Bfun (t i) (m' i) (v' i - k) j v|
        ≤ M2 * Real.exp (-(δ i * k) / 2) * Real.exp (-(κ2 * (δ i ^ 2 * j) ^ 3)) := by
    intro j v hj hv
    set σ : ℝ := δ i ^ 2 * j with hσ
    set u : ℝ := δ i * (v + 2 * j - c i) with hu
    have hσ0 : 0 ≤ σ := by positivity
    have hjm : (j : ℝ) ≤ m' i := by exact_mod_cast hj
    have hσδ : σ * δ i ≤ 51 / 100 * T := by
      refine le_trans ?_ a6
      have e : σ * δ i = δ i ^ 3 * j := by rw [hσ]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hjm (pow_nonneg hd.le 3)
    have hul : -(C * (1 + σ)) ≤ u := by
      refine (neg_le_of_abs_le (a8 j hj)).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
      have : (y i j : ℝ) ≤ v := by exact_mod_cast hv.le
      linarith
    have hCσ : δ i * (C * (1 + σ)) ≤ C + C * T := by
      have h1 : C * (δ i + σ * δ i) ≤ C * (1 + T) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      have e1 : δ i * (C * (1 + σ)) = C * (δ i + σ * δ i) := by ring
      rw [e1]
      linarith
    have hD1 := abs_le.1 a5
    have hX1 := abs_le.1 a4
    have hXa := le_abs_self X
    have hXb := neg_abs_le X
    have hDa := le_abs_self D
    have hDb := neg_abs_le D
    have hD0 := abs_nonneg D
    have hX0 := abs_nonneg X
    by_cases hp : 0 ≤ v' i - k - v + (m' i - j : ℕ)
    · set e : ℝ := max (u + δ i * k - C * (1 + σ)) 0 with he
      have he0 : 0 ≤ e := le_max_right _ _
      have hue : u + δ i * k ≤ C * (1 + σ) + e := by
        have := le_max_left (u + δ i * k - C * (1 + σ)) 0
        linarith
      have hle : -(C * (1 + σ)) - L + e ≤ u + δ i * k := by
        have hCσ0 : 0 ≤ C * (1 + σ) := mul_nonneg hC (by linarith)
        rcases le_total (u + δ i * k - C * (1 + σ)) 0 with h1 | h1
        · rw [he, max_eq_right h1]; linarith
        · rw [he, max_eq_left h1]; linarith
      set p : ℕ := (v' i - k - v + (m' i - j : ℕ)).toNat with hpd
      set q : ℕ := m' i - j with hqd
      have hpR : (p : ℝ) = v' i - k - v + (m' i - j) := by
        have : (p : ℤ) = v' i - k - v + (m' i - j : ℕ) := Int.toNat_of_nonneg hp
        rw [← Int.cast_natCast p, this]
        push_cast [Nat.cast_sub hj]
        ring
      have hqR : (q : ℝ) = m' i - j := by rw [hqd, Nat.cast_sub hj]
      have hqδ : δ i ^ 3 * q ≤ 51 / 100 * T := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd.le 3)) a6
        rw [hqR]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      have hE : δ i ^ 2 * (t i / 4 - p)
          = δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - σ + δ i * (u + δ i * k) := by
        rw [hpR, hσ, hu]; ring
      have hF : δ i * (t i / 2 - p - q)
          = δ i * (t i / 2 - (v' i - c i) - 2 * m' i) + (u + δ i * k) := by
        rw [hpR, hqR, hu]; ring
      have h1 := mul_le_mul_of_nonneg_left hue hd.le
      have h2 := mul_le_mul_of_nonneg_left (show -(C * (1 + σ)) - L ≤ u + δ i * k by linarith)
        hd.le
      have h3 : δ i * L ≤ L := mul_le_of_le_one_left hL hd1
      rw [mul_add] at h1
      rw [mul_sub, mul_neg] at h2
      have hCσ0 : 0 ≤ C * (1 + σ) := mul_nonneg hC (by linarith)
      obtain ⟨r, hr0, hr2, hb⟩ := hdec p q (t i) (δ i) σ (δ i ^ 2 * (t i / 4 - p))
        (δ i * (t i / 2 - p - q)) e he0 hd (a1.trans (min_le_left _ _)) a2 a3
        (by field_simp; ring) (by field_simp; ring) hσ0 hσδ hqδ
        (by rw [hE, hKd]; linarith) (by rw [hE, hKd]; linarith) (by rw [hF, hKd]; linarith)
      rw [abs_mul, abs_inv, abs_of_pos hd, abs_Bfun_eq hr0 hr2 _ _ _ _ _ hp]
      refine hb.trans ?_
      have h4 := linear_sub_cubic_le hC (half_pos hκ) hσ0
      have h5 : δ i * k - 2 * (C * (1 + σ)) ≤ e := by
        have := le_max_left (u + δ i * k - C * (1 + σ)) 0
        linarith
      have h6 : κ2 * σ ^ 3 ≤ κ / 2 * σ ^ 3 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hσ0 3)
      have h7 : M * Real.exp (-(κ * σ ^ 3) - e / 2)
          ≤ M * Real.exp (C + C * Real.sqrt (C / (κ / 2))) * Real.exp (-(δ i * k) / 2)
            * Real.exp (-(κ2 * σ ^ 3)) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM.le
        linarith
      refine h7.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    · have hp' : v' i - k - v + (m' i - j : ℕ) < 0 := not_le.1 hp
      have ht0 : 0 ≤ t i := by
        have h1 : 0 < δ i ^ 3 * t i / 2 := lt_of_lt_of_le (by positivity) a2
        exact (pos_of_mul_pos_right (by linarith : 0 < δ i ^ 3 * t i) (by positivity)).le
      have hd3 : 0 < δ i ^ 3 := pow_pos hd 3
      set N : ℤ := v' i - k - v + (m' i - j : ℕ) with hN
      have hNR : (N : ℝ) = v' i - k - v + (m' i - j) := by
        rw [hN]
        push_cast [Nat.cast_sub hj]
        ring
      have hN0 : (N : ℝ) ≤ 0 := by exact_mod_cast hp'.le
      -- the two powers
      have h43 : (4 / 3 : ℝ) ^ N ≤ Real.exp (N / 4) := by
        obtain ⟨n, hn⟩ : ∃ n : ℕ, N = -(n : ℤ) := ⟨(-N).toNat, by omega⟩
        have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ))
          linarith
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h1 n
        rw [← Real.exp_nat_mul] at h2
        rw [hn, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        refine h2.trans_eq ?_
        congr 1
        push_cast
        ring
      have h32 : (3 / 2 : ℝ) ^ (m' i - j) ≤ Real.exp (m' i / 2) := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          have := Real.add_one_le_exp (1 / 2 : ℝ)
          linarith
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h1 (m' i - j)
        rw [← Real.exp_nat_mul] at h2
        refine h2.trans (Real.exp_le_exp.2 ?_)
        have : ((m' i - j : ℕ) : ℝ) ≤ m' i := by exact_mod_cast Nat.sub_le _ _
        linarith
      set Q : ℝ := T / δ i ^ 3 with hQ
      have hQ0 : 0 < Q := div_pos hT hd3
      have hm : (m' i : ℝ) ≤ 51 / 100 * Q := by
        rw [hQ, ← mul_div_assoc, le_div_iff₀ hd3, mul_comm]
        exact a6
      have htl : 198 / 100 * Q ≤ t i := by
        rw [hQ, ← mul_div_assoc, div_le_iff₀ hd3, mul_comm (t i)]
        linarith
      have htu : t i ≤ 202 / 100 * Q := by
        rw [hQ, ← mul_div_assoc, le_div_iff₀ hd3, mul_comm]
        linarith
      have hσQ : κ2 * σ ^ 3 ≤ Q / 40 := by
        have h1 : σ ≤ 51 / 100 * T / δ i := (le_div_iff₀ hd).2 hσδ
        have h2 := pow_le_pow_left₀ hσ0 h1 3
        refine (mul_le_mul (min_le_right _ _) h2 (pow_nonneg hσ0 3)
          (by positivity)).trans_eq ?_
        rw [hQ, div_pow]
        field_simp
      have hδk : N / 4 + δ i * k / 2 ≤ Q / 40 := by
        rcases le_total (δ i * k / 2) (Q / 40) with h | h
        · linarith
        have hk0 : 0 ≤ (k : ℝ) := by
          have : 0 < δ i * k := by linarith
          exact (pos_of_mul_pos_right this hd.le).le
        have h1 : δ i * k / 2 ≤ (k : ℝ) / 8 := by
          have := mul_le_mul_of_nonneg_right hd80 hk0
          linarith
        have h2 : (v' i : ℝ) - v + (m' i - j) ≤ 2 * Q := by
          have h3 : δ i ^ 3 * ((v' i : ℝ) - v + (m' i - j)) ≤ 2 * T := by
            have e : δ i ^ 3 * ((v' i : ℝ) - v + (m' i - j))
                = δ i ^ 3 * t i / 2 - δ i ^ 3 * m' i + δ i * σ
                  - δ i ^ 2 * (δ i * (t i / 2 - (v' i - c i) - 2 * m' i)) - δ i ^ 2 * u := by
              rw [hσ, hu]; ring
            have h4 : -(δ i ^ 2 * (δ i * (t i / 2 - (v' i - c i) - 2 * m' i)))
                ≤ δ i ^ 2 * (|D| + 1) := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have h5 : -(δ i ^ 2 * u) ≤ δ i ^ 2 * (C * (1 + σ)) := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have h6 : δ i ^ 2 * (|D| + 1 + C * (1 + σ)) ≤ δ i * (Kd + 1) := by
              have h7 : δ i * (|D| + 1 + C * (1 + σ)) ≤ Kd + 1 := by
                have e1 : δ i * (|D| + 1 + C * (1 + σ))
                    = δ i * (|D| + 1) + δ i * (C * (1 + σ)) := by ring
                have h8 : δ i * (|D| + 1) ≤ |D| + 1 :=
                  mul_le_of_le_one_left (by positivity) hd1
                rw [e1, hKd]
                linarith
              rw [sq, mul_assoc]
              exact mul_le_mul_of_nonneg_left h7 hd.le
            have h9 : δ i * σ ≤ 51 / 100 * T := by rw [mul_comm]; exact hσδ
            have h10 : 0 ≤ δ i ^ 3 * (m' i : ℝ) :=
              mul_nonneg hd3.le (Nat.cast_nonneg _)
            rw [e]
            have e2 : δ i ^ 2 * (|D| + 1) + δ i ^ 2 * (C * (1 + σ))
                = δ i ^ 2 * (|D| + 1 + C * (1 + σ)) := by ring
            have e3 : δ i * (4 * (Kd + 2)) = 4 * (δ i * (Kd + 1)) + 4 * δ i := by ring
            linarith
          rw [hQ, ← mul_div_assoc, le_div_iff₀ hd3, mul_comm]
          exact h3
        have h11 : 160 * Q ≤ Q / (20 * δ i) * 40 := by
          have : 80 * Q ≤ Q / δ i := by
            rw [le_div_iff₀ hd]
            have := mul_le_mul_of_nonneg_left hd80 hQ0.le
            linarith
          have e : Q / (20 * δ i) * 40 = 2 * (Q / δ i) := by
            field_simp
            ring
          linarith
        have h12 : Q / (20 * δ i) ≤ k := by
          rw [div_le_iff₀ (by positivity)]
          have e : (k : ℝ) * (20 * δ i) = 20 * (δ i * k) := by ring
          linarith
        rw [hNR]
        linarith
      have hδinv : (δ i)⁻¹ * Real.exp (-(Q / 40)) ≤ 40 / T := by
        have h1 : Real.exp (-(Q / 40)) ≤ (Q / 40)⁻¹ := by
          rw [Real.exp_neg]
          refine inv_anti₀ (by positivity) ?_
          have := Real.add_one_le_exp (Q / 40)
          linarith
        refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hd.le)).trans ?_
        have e : (δ i)⁻¹ * (Q / 40)⁻¹ = 40 / T * δ i ^ 2 := by
          rw [hQ]
          field_simp
        rw [e]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd1)
      have hfar := abs_Bfun_far ht0 (m' i) (v' i - k) j v hp'
      rw [← hN] at hfar
      rw [abs_mul, abs_inv, abs_of_pos hd]
      have h13 : |Bfun (t i) (m' i) (v' i - k) j v|
          ≤ Real.exp (-(Q / 40)) * Real.exp (-(δ i * k) / 2) * Real.exp (-(κ2 * σ ^ 3)) := by
        refine hfar.trans ?_
        refine (mul_le_mul_of_nonneg_right (mul_le_mul h43 h32 (by positivity)
          (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        linarith
      refine (mul_le_mul_of_nonneg_left h13 (inv_nonneg.2 hd.le)).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hδinv.trans (le_max_right _ _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  -- the majorant
  set Bt : ℕ → ℤ → ℝ := fun j v =>
    if j ≤ m' i ∧ y i j < v then (δ i)⁻¹ * Bfun (t i) (m' i) (v' i - k) j v else 0 with hBt
  set P : ℝ := M2 * Real.exp (-(δ i * k) / 2) with hP
  have hP0 : 0 ≤ P := mul_nonneg hM20 (Real.exp_nonneg _)
  have hBtb : ∀ j v, |Bt j v| ≤ P * Real.exp (-(κ2 * (δ i ^ 2 * j) ^ 3)) := by
    intro j v
    simp only [hBt]
    split_ifs with h
    · exact hest j v h.1 h.2
    · rw [abs_zero]
      exact mul_nonneg hP0 (Real.exp_nonneg _)
  have hcongr : walkSum (y i) (fun j v => (δ i)⁻¹ * Bfun (t i) (m' i) (v' i - k) j v)
      (m' i + 1) 0 w = walkSum (y i) Bt (m' i + 1) 0 w := by
    refine walkSum_congr (y i) (m' i + 1) 0 (fun j v _ hj hv _ => ?_) (m' i + 1) 0 le_rfl
      (by omega) w (fun h => absurd h (lt_irrefl _))
    simp only [hBt]
    rw [if_pos ⟨by omega, hv⟩]
  rw [← walkSum_const_mul, hcongr]
  set z : ℝ := δ i * (w - c i) with hz
  have hy0 := abs_le.1 (a8 0 (Nat.zero_le _))
  rw [Nat.cast_zero, mul_zero, add_zero, mul_one, mul_zero, add_zero] at hy0
  have hfin : ∀ E : ℝ, E ≤ μ * C + A * Real.sqrt (A / κ2) + μ * C + μ * min z 0 →
      P * Real.exp E ≤ K * Real.exp (-(δ i * k) / 2) * Real.exp (μ * min z 0) := by
    intro E hE
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hE) hP0).trans_eq ?_
    rw [hP, hK, Real.exp_add _ (μ * min z 0)]
    ring
  by_cases hw0 : y i 0 < w
  · rw [walkSum, if_pos hw0]
    have h1 := hBtb 0 w
    rw [Nat.cast_zero, mul_zero, zero_pow three_ne_zero, mul_zero, neg_zero] at h1
    refine h1.trans (hfin 0 ?_)
    have hzC : -C ≤ z := by
      have h2 : (y i 0 : ℝ) ≤ w := by exact_mod_cast hw0.le
      exact hy0.1.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
    have h3 : 0 ≤ μ * C + μ * min z 0 := by
      rw [← mul_add]
      refine mul_nonneg hμ ?_
      rcases le_total z 0 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have h4 : 0 ≤ A * Real.sqrt (A / κ2) := mul_nonneg hA0 (Real.sqrt_nonneg _)
    have h5 : 0 ≤ μ * C := mul_nonneg hμ hC
    linarith
  · have hzC : z ≤ C := by
      have h1 : (w : ℝ) ≤ y i 0 := by exact_mod_cast not_lt.1 hw0
      exact (mul_le_mul_of_nonneg_left (by linarith) hd.le).trans hy0.2
    have hc := abs_walkSum_le_of_cubic (y i) Bt (m' i + 1) (c i) (δ := δ i) (μ := μ)
      (K := P) (κ := κ2) (C := C) hd hμ a9 hP0 hκ20 hC
      (fun j hj => neg_le_of_abs_le (a8 j (by omega))) (fun j v _ _ _ => hBtb j v) w
    refine hc.trans (hfin _ ?_)
    rw [← hA, ← hz]
    have h2 : μ * z ≤ μ * min z 0 + μ * C := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hμ
      rcases le_total z 0 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    linarith

end FiniteRangeExclusion.Tasep
