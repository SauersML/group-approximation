/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Decay
public import FiniteRangeExclusion.Tasep.WalkTail
public import FiniteRangeExclusion.Tasep.WalkLimit

/-!
# The scaling limit of the walk side of the kernel

For boundary data converging to `h`, the rescaled expectation of the stopped kernel converges to
the expectation of `S` at the hitting point of `h` by Brownian motion.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace FiniteRangeExclusion.Tasep

open Donsker Airy

/-- Truncation to `[-M, M]`. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min x M)

theorem abs_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_of_abs_le {M x : ℝ} (h : |x| ≤ M) : clip M x = x := by
  rw [abs_le] at h
  rw [clip, min_eq_left h.2, max_eq_right h.1]

theorem continuous_clip (M : ℝ) : Continuous (clip M) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `|Bfun|` is the norm of the circle integral. -/
theorem abs_Bfun_eq {r : ℝ} (h0 : 0 < r) (h2 : r < 2) (t : ℝ) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ)
    (hk : 0 ≤ v' - w + (m' - j : ℕ)) :
    |Bfun t m' v' j w|
      = ‖core (v' - w + (m' - j : ℕ)).toNat (-((m' - j : ℕ) : ℤ)) t r‖ := by
  rw [← Bfun_eq_core h0 h2 t m' v' j w hk, Complex.norm_real, Real.norm_eq_abs]

/-- Beyond the range of the circle formula the values are at most `1`. -/
theorem abs_Bfun_le_one {t : ℝ} (ht : 0 ≤ t) (m' : ℕ) (v' : ℤ) (j : ℕ) (w : ℤ)
    (hk : v' - w + (m' - j : ℕ) < 0) : |Bfun t m' v' j w| ≤ 1 := by
  set k := m' - j with hkd
  set N : ℤ := v' - w + k with hN
  have h := Sbar_eq_zero_circle (r := 1 / 2) (by norm_num) (by norm_num) t k w v'
  have hS : |Sbar t k w v'| ≤ (2 : ℝ) ^ (-N) * 2 ^ k * Real.exp (t / 2) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    refine norm_avg_le fun θ => ?_
    have hω : ‖circleMap 0 (1 / 2) θ‖ = 1 / 2 := by
      rw [norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : 1 / 2 ≤ ‖1 - circleMap 0 (1 / 2) θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (circleMap 0 (1 / 2) θ)
      rw [norm_one, hω] at this
      linarith
    have hre : (circleMap 0 (1 / 2) θ).re ≤ 1 / 2 := by
      have := Complex.re_le_norm (circleMap 0 (1 / 2) θ)
      rwa [hω] at this
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, hω, Complex.norm_exp, ← hN]
    refine mul_le_mul (mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity))
      (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
    · have e : N = -((-N).toNat : ℤ) := by omega
      have e' : -N = ((-N).toNat : ℤ) := by omega
      rw [e', zpow_natCast, e, zpow_neg, zpow_natCast, ← inv_pow]
      have : (- -((-N).toNat : ℤ)).toNat = (-N).toNat := by omega
      rw [this]
      refine pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) ?_ _
      exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact h1)
    · rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    · rw [Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left hre ht
      linarith
  unfold Bfun
  rw [← hkd, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.abs_exp, abs_of_pos (zpow_pos two_pos _)]
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  have e1 : (2 : ℝ) ^ (v' - w) * 2 ^ (-N) * 2 ^ k = 1 := by
    rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show v' - w + -N + (k : ℤ) = 0 by omega, zpow_zero]
  have e2 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  calc Real.exp (-t / 2) * 2 ^ (v' - w) * (2 ^ (-N) * 2 ^ k * Real.exp (t / 2))
      = (Real.exp (-t / 2) * Real.exp (t / 2)) * (2 ^ (v' - w) * 2 ^ (-N) * 2 ^ k) := by ring
    _ = 1 := by rw [e1, e2, one_mul]

variable {α : Type*} {l : Filter α}

/-- **The walk side.** A bound for all starting points, and the limit from almost every one. -/
theorem tendsto_walk_side [l.IsCountablyGenerated] {δ t : α → ℝ} {m' : α → ℕ} {v' c : α → ℤ}
    {y : α → ℕ → ℤ} {h : ℝ → ℝ} {T X D C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hδ : ∀ i, 0 < δ i) (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hX : Tendsto (fun i => δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i)) l (𝓝 X))
    (hD : Tendsto (fun i => δ i * (t i / 2 - (v' i - c i) - 2 * m' i)) l (𝓝 D))
    (hh : Continuous h)
    (hy : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
      |δ i * (y i j + 2 * j - c i) - h (δ i ^ 2 * j)| < e)
    (hyb : ∀ᶠ i in l, ∀ j ≤ m' i, |δ i * (y i j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j)) :
    (∀ μ : ℝ, 0 ≤ μ → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ w : ℤ,
      |(δ i)⁻¹ * walkSum (y i) (Bfun (t i) (m' i) (v' i)) (m' i + 1) 0 w|
        ≤ K * Real.exp (μ * min (δ i * (w - c i)) 0)
          + (if T / (8 * δ i ^ 2) < δ i * (w - c i) then (δ i)⁻¹ else 0)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (w : α → ℤ),
      Tendsto (fun i => δ i * (w i - c i)) l (𝓝 a) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : ℝ≥0 → Ω → ℝ}, StandardBM P W →
      (∀ᵐ ω ∂(P.prod P),
        ContinuousAt (hit fun σ : ℝ≥0 => twoSided (√2) W ω σ - h σ) (-a)) →
      Tendsto (fun i => (δ i)⁻¹ * walkSum (y i)
          (Bfun (t i) (m' i) (v' i)) (m' i + 1) 0 (w i)) l
        (𝓝 (∫ ω, limitVal h (fun σ z => clip M (S T (X - σ) (D + z))) a
          (twoSided (√2) W ω) ∂(P.prod P))) := by
  set K : ℝ := |X| + |D| + C + C * T + 3 with hK
  have hCT : 0 ≤ C * T := mul_nonneg hC hT.le
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨M, κ, δ₀, hM, hκ, hδ₀, hdec⟩ := exists_decay (K := K) (C := C) hT hK0 hC
  set δ₁ : ℝ := min δ₀ (min 1 (T / (4 * (K + 2)))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (lt_min one_pos (div_pos hT (by positivity)))
  set Good : α → Prop := fun i => δ i ≤ δ₁ ∧ 99 / 100 * T ≤ δ i ^ 3 * t i / 2 ∧
    δ i ^ 3 * t i / 2 ≤ 101 / 100 * T ∧
    |δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - X| ≤ 1 ∧
    |δ i * (t i / 2 - (v' i - c i) - 2 * m' i) - D| ≤ 1 ∧
    δ i ^ 3 * m' i ≤ 51 / 100 * T ∧
    (∀ j ≤ m' i, |δ i * (y i j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j)) with hGood
  -- the number of levels
  have hm3 : Tendsto (fun i => δ i ^ 3 * m' i) l (𝓝 (T / 2)) := by
    have h1 := ((htime.div_const 4).sub (h0.mul hD)).add (h0.mul (h0.mul hX) |>.congr
      fun i => rfl)
    have e : 2 * T / 4 - 0 * D + 0 * (0 * X) = T / 2 := by ring
    rw [e] at h1
    have h2 := ((htime.div_const 4).sub (h0.mul hD)).add ((h0.mul hX))
    have e2 : 2 * T / 4 - 0 * D + 0 * X = T / 2 := by ring
    rw [e2] at h2
    refine h2.congr fun i => ?_
    ring
  have hgood : ∀ᶠ i in l, Good i := by
    have htime' : Tendsto (fun i => δ i ^ 3 * t i / 2) l (𝓝 T) := by
      have := htime.div_const 2
      rwa [mul_div_cancel_left₀ T two_ne_zero] at this
    have near1 : ∀ (f : α → ℝ) (x : ℝ), Tendsto f l (𝓝 x) → ∀ᶠ i in l, |f i - x| ≤ 1 := by
      intro f x hf
      filter_upwards [Metric.tendsto_nhds.1 hf 1 one_pos] with i hi
      exact (Real.dist_eq (f i) x ▸ hi).le
    filter_upwards [h0.eventually_le_const hδ₁0,
      htime'.eventually_const_le (show 99 / 100 * T < T by linarith),
      htime'.eventually_le_const (show T < 101 / 100 * T by linarith),
      near1 _ _ hX, near1 _ _ hD,
      hm3.eventually_le_const (show T / 2 < 51 / 100 * T by linarith),
      hyb] with i a1 a2 a3 a4 a5 a6 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a8⟩
  -- the kernel estimate
  have hest : ∀ i, Good i → ∀ (j : ℕ) (v : ℤ), j ≤ m' i → y i j < v →
      0 ≤ v' i - v + (m' i - j : ℕ) →
      |(δ i)⁻¹ * Bfun (t i) (m' i) (v' i) j v| ≤ M * Real.exp (-(κ * (δ i ^ 2 * j) ^ 3)) := by
    intro i hi j v hj hv hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a8⟩ := hi
    have hd := hδ i
    have hd1 : δ i ≤ 1 := a1.trans ((min_le_right _ _).trans (min_le_left _ _))
    set σ : ℝ := δ i ^ 2 * j with hσ
    set u : ℝ := δ i * (v + 2 * j - c i) with hu
    set p : ℕ := (v' i - v + (m' i - j : ℕ)).toNat with hpd
    set k : ℕ := m' i - j with hkd
    have hpR : (p : ℝ) = v' i - v + (m' i - j) := by
      have : (p : ℤ) = v' i - v + (m' i - j : ℕ) := Int.toNat_of_nonneg hp
      rw [← Int.cast_natCast p, this]
      push_cast [Nat.cast_sub hj]
      ring
    have hkR : (k : ℝ) = m' i - j := by rw [hkd, Nat.cast_sub hj]
    have hσ0 : 0 ≤ σ := by positivity
    have hjm : (j : ℝ) ≤ m' i := by exact_mod_cast hj
    have hσδ : σ * δ i ≤ 51 / 100 * T := by
      refine le_trans ?_ a6
      have e : σ * δ i = δ i ^ 3 * j := by rw [hσ]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hjm (pow_nonneg hd.le 3)
    have hkδ : δ i ^ 3 * k ≤ 51 / 100 * T := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd.le 3)) a6
      rw [hkR]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have hul : -(C * (1 + σ)) ≤ u := by
      refine (neg_le_of_abs_le (a8 j hj)).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
      have : (y i j : ℝ) ≤ v := by exact_mod_cast hv.le
      linarith
    set e : ℝ := max (u - C * (1 + σ)) 0 with he
    have he0 : 0 ≤ e := le_max_right _ _
    have hue : u ≤ C * (1 + σ) + e := by
      have := le_max_left (u - C * (1 + σ)) 0
      linarith
    have hle : -(C * (1 + σ)) + e ≤ u := by
      have hCσ : 0 ≤ C * (1 + σ) := mul_nonneg hC (by linarith)
      rcases le_total (u - C * (1 + σ)) 0 with h1 | h1
      · rw [he, max_eq_right h1]; linarith
      · rw [he, max_eq_left h1]; linarith
    have hCσ : δ i * (C * (1 + σ)) ≤ C + C * T := by
      have h1 : C * (δ i + σ * δ i) ≤ C * (1 + T) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      have e1 : δ i * (C * (1 + σ)) = C * (δ i + σ * δ i) := by ring
      rw [e1]
      linarith
    have hE : δ i ^ 2 * (t i / 4 - p)
        = δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - σ + δ i * u := by
      rw [hpR, hσ, hu]; ring
    have hF : δ i * (t i / 2 - p - k)
        = δ i * (t i / 2 - (v' i - c i) - 2 * m' i) + u := by
      rw [hpR, hkR, hu]; ring
    have hX1 := abs_le.1 a4
    have hD1 := abs_le.1 a5
    have hXa := le_abs_self X
    have hXb := neg_abs_le X
    have hDb := neg_abs_le D
    have hD0 := abs_nonneg D
    have hX0 := abs_nonneg X
    have h1 := mul_le_mul_of_nonneg_left hue hd.le
    have h2 := mul_le_mul_of_nonneg_left hul hd.le
    rw [mul_add] at h1
    rw [mul_neg] at h2
    obtain ⟨r, hr0, hr2, hb⟩ := hdec p k (t i) (δ i) σ (δ i ^ 2 * (t i / 4 - p))
      (δ i * (t i / 2 - p - k)) e he0 hd (a1.trans (min_le_left _ _)) a2 a3
      (by field_simp; ring) (by field_simp; ring) hσ0 hσδ hkδ
      (by rw [hE, hK]; linarith) (by rw [hE, hK]; linarith) (by rw [hF, hK]; linarith)
    rw [abs_mul, abs_inv, abs_of_pos hd, abs_Bfun_eq hr0 hr2 _ _ _ _ _ hp]
    exact hb
  -- positivity of the exponent at the points that the walk can reach
  have hpos : ∀ i, Good i → ∀ (j : ℕ) (v : ℤ), j ≤ m' i →
      δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8 → 0 ≤ v' i - v + (m' i - j : ℕ) := by
    intro i hi j v hj hub
    obtain ⟨a1, a2, -, a4, -, a6, -⟩ := hi
    have hd := hδ i
    have hd2 : δ i * (4 * (K + 2)) ≤ T := by
      have := a1.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity)] at this
    set σ : ℝ := δ i ^ 2 * j with hσ
    set u : ℝ := δ i * (v + 2 * j - c i) with hu
    have hσ0 : 0 ≤ σ := by positivity
    have hpR : ((v' i - v + (m' i - j : ℕ) : ℤ) : ℝ) = v' i - v + (m' i - j) := by
      push_cast [Nat.cast_sub hj]
      ring
    have hE : δ i ^ 2 * (t i / 4 - (v' i - v + (m' i - j)))
        = δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - σ + δ i * u := by
      rw [hσ, hu]; ring
    have hq : 0 ≤ δ i ^ 2 * (v' i - v + (m' i - j)) := by
      have h6 : 99 / 200 * T ≤ δ i * (δ i ^ 2 * (t i / 4)) := by
        have e1 : δ i * (δ i ^ 2 * (t i / 4)) = δ i ^ 3 * t i / 2 / 2 := by ring
        rw [e1]
        linarith
      have h7 : δ i * (δ i * u) ≤ T / 8 := le_trans (le_of_eq (by ring)) hub
      have h8 : δ i * (δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - σ + δ i * u)
          ≤ δ i * (|X| + 1) + T / 8 := by
        have h9 : δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i) - σ ≤ |X| + 1 := by
          have := (abs_le.1 a4).2
          have := le_abs_self X
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9 hd.le
        rw [mul_add]
        linarith
      have h11 : δ i * (|X| + 1) ≤ T / 4 := by
        have h12 : |X| + 1 ≤ K + 2 := by
          have := abs_nonneg D
          rw [hK]
          linarith
        have := mul_le_mul_of_nonneg_left h12 hd.le
        linarith
      have h13 : 0 ≤ δ i * (δ i ^ 2 * (v' i - v + (m' i - j))) := by
        have e1 : δ i * (δ i ^ 2 * (v' i - v + (m' i - j)))
            = δ i * (δ i ^ 2 * (t i / 4))
              - δ i * (δ i ^ 2 * (t i / 4 - (v' i - v + (m' i - j)))) := by ring
        rw [e1, hE]
        linarith
      exact nonneg_of_mul_nonneg_right h13 hd
    have := nonneg_of_mul_nonneg_right hq (pow_pos hd 2)
    rw [← hpR] at this
    exact_mod_cast this
  -- the truncated data
  set Bt : α → ℕ → ℤ → ℝ := fun i j v =>
    if Good i ∧ j ≤ m' i ∧ 0 ≤ v' i - v + (m' i - j : ℕ) ∧ y i j < v then
      (δ i)⁻¹ * Bfun (t i) (m' i) (v' i) j v else 0 with hBt
  set Bl : ℝ → ℝ → ℝ := fun σ z => clip M (S T (X - σ) (D + z)) with hBl
  have hBtM : ∀ i j v, |Bt i j v| ≤ M * Real.exp (-(κ * (δ i ^ 2 * j) ^ 3)) := by
    intro i j v
    simp only [hBt]
    split_ifs with hc
    · exact hest i hc.1 j v hc.2.1 hc.2.2.2 hc.2.2.1
    · rw [abs_zero]; positivity
  -- at the first passage the truncated data are the true ones
  have hat : ∀ i, Good i → ∀ (j : ℕ) (v : ℤ), j ≤ m' i → y i j < v →
      δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8 →
      Bt i j v = (δ i)⁻¹ * Bfun (t i) (m' i) (v' i) j v := by
    intro i hi j v hj hv hub
    simp only [hBt]
    rw [if_pos ⟨hi, hj, hpos i hi j v hj hub, hv⟩]
  have hsmall : ∀ B : ℝ, 0 ≤ B → ∀ᶠ i in l, ∀ (j : ℕ) (v : ℤ), j ≤ m' i → Good i →
      δ i * (v + 2 * j - c i) ≤ C * (1 + δ i ^ 2 * j) + B →
      δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8 := by
    intro B hB
    have h1 := h0.mul_const (C + C * T + B)
    rw [zero_mul] at h1
    filter_upwards [h1.eventually_le_const (show 0 < T / 8 by linarith)] with i hi j v hj hg hu
    have hd := hδ i
    have hd1 : δ i ≤ 1 := hg.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : δ i ^ 3 * j ≤ 51 / 100 * T :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (pow_nonneg hd.le 3)).trans
        hg.2.2.2.2.2.1
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (le_trans ?_ hi)
    have e1 : δ i ^ 2 * (C * (1 + δ i ^ 2 * j) + B)
        = δ i * (C * δ i + C * (δ i ^ 3 * j) + B * δ i) := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    have h2 : C * δ i ≤ C := mul_le_of_le_one_right hC hd1
    have h3 : C * (δ i ^ 3 * j) ≤ C * T := mul_le_mul_of_nonneg_left (by linarith) hC
    have h4 : B * δ i ≤ B := mul_le_of_le_one_right hB hd1
    linarith
  have hhit : ∀ i, Good i → (∀ (j : ℕ) (v : ℤ), j ≤ m' i → Good i →
        δ i * (v + 2 * j - c i) ≤ C * (1 + δ i ^ 2 * j) + 1 →
        δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8) →
      ∀ (j : ℕ) (v : ℤ), 1 ≤ j → j < m' i + 1 → y i j < v → (0 < j → v < y i (j - 1)) →
      Bt i j v = (δ i)⁻¹ * Bfun (t i) (m' i) (v' i) j v := by
    intro i hi hs j v hj1 hj hv hv'
    refine hat i hi j v (by omega) hv (hs j v (by omega) hi ?_)
    have hd := hδ i
    have hd1 : δ i ≤ 1 := hi.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := hv' (by omega)
    have h2 := (abs_le.1 (hi.2.2.2.2.2.2 (j - 1) (by omega))).2
    have h3 : (v : ℝ) + 1 ≤ y i (j - 1) := by exact_mod_cast h1
    have h4 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    rw [h4] at h2
    have h5 : δ i * (v + 2 * j - c i) ≤ δ i * (y i (j - 1) + 2 * ((j : ℝ) - 1) - c i) + δ i := by
      have := mul_le_mul_of_nonneg_left
        (show (v : ℝ) + 2 * j - c i ≤ (y i (j - 1) + 2 * ((j : ℝ) - 1) - c i) + 1 by linarith)
        hd.le
      linarith
    have h6 : C * (1 + δ i ^ 2 * ((j : ℝ) - 1)) ≤ C * (1 + δ i ^ 2 * j) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ i)]) hC
    linarith
  -- below the boundary at level `0` the walk only sees the first passage
  have heq : ∀ i, Good i → (∀ (j : ℕ) (v : ℤ), j ≤ m' i → Good i →
        δ i * (v + 2 * j - c i) ≤ C * (1 + δ i ^ 2 * j) + 1 →
        δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8) → ∀ w : ℤ, ¬ y i 0 < w →
      walkSum (y i) (Bt i) (m' i + 1) 0 w
        = walkSum (y i) (fun j v => (δ i)⁻¹ * Bfun (t i) (m' i) (v' i) j v) (m' i + 1) 0 w := by
    intro i hi hs w hw0
    rw [walkSum, walkSum, if_neg hw0, if_neg hw0]
    refine tsum_congr fun q => ?_
    rw [walkSum_congr (y i) (m' i + 1) 1 (hhit i hi hs) (m' i) (0 + 1) (by omega) (by omega) _
      fun _ => ?_]
    simp only [zero_add, Nat.sub_self]
    omega
  have hBtM' : ∀ i j v, |Bt i j v| ≤ M := by
    intro i j v
    refine (hBtM i j v).trans (mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.2 ?_))
    exact neg_nonpos.2 (mul_nonneg hκ.le (pow_nonneg (by positivity) 3))
  have hm2 : Tendsto (fun i => δ i ^ 2 * ((m' i + 1 : ℕ) : ℝ)) l atTop := by
    have h1 : Tendsto (fun i => (δ i)⁻¹) l atTop :=
      (tendsto_nhdsWithin_iff.2 ⟨h0, .of_forall hδ⟩ : Tendsto δ l (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
    refine tendsto_atTop_mono (fun i => ?_) (h1.atTop_mul_pos (half_pos hT) hm3)
    have hd := hδ i
    have e : (δ i)⁻¹ * (δ i ^ 3 * m' i) = δ i ^ 2 * m' i := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    push_cast
    linarith
  refine ⟨fun μ hμ => ?_, M, hM.le, fun a w hw => ?_⟩
  · set A : ℝ := μ * C + μ ^ 2 with hA
    set K' : ℝ := M * Real.exp (μ * C + A * Real.sqrt (A / κ) + μ * C) with hK'
    have hA0 : 0 ≤ A := by positivity
    have hMK : M * Real.exp (μ * C) ≤ K' := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM.le
      have h1 : 0 ≤ A * Real.sqrt (A / κ) := mul_nonneg hA0 (Real.sqrt_nonneg _)
      have h2 : 0 ≤ μ * C := mul_nonneg hμ hC
      linarith
    have hμδ : ∀ᶠ i in l, μ * δ i ≤ 1 := by
      have := h0.const_mul μ
      rw [mul_zero] at this
      exact this.eventually_le_const one_pos
    refine ⟨K', mul_nonneg hM.le (Real.exp_nonneg _), ?_⟩
    filter_upwards [hgood, hμδ, hsmall 1 zero_le_one] with i hi hμi hs w
    have hd := hδ i
    set z : ℝ := δ i * (w - c i) with hz
    have hy0 := abs_le.1 (hi.2.2.2.2.2.2 0 (Nat.zero_le _))
    rw [Nat.cast_zero, mul_zero, add_zero, mul_one, mul_zero, add_zero] at hy0
    rw [← walkSum_const_mul]
    have hite : (0 : ℝ) ≤ if T / (8 * δ i ^ 2) < z then (δ i)⁻¹ else 0 := by
      split_ifs
      · exact inv_nonneg.2 hd.le
      · exact le_rfl
    by_cases hw0 : y i 0 < w
    swap
    · rw [← heq i hi hs w hw0]
      have hzC : z ≤ C := by
        have h1 : (w : ℝ) ≤ y i 0 := by exact_mod_cast not_lt.1 hw0
        exact (mul_le_mul_of_nonneg_left (by linarith) hd.le).trans hy0.2
      have hc := abs_walkSum_le_of_cubic (y i) (Bt i) (m' i + 1) (c i) (δ := δ i) (μ := μ)
        (K := M) (κ := κ) (C := C) hd hμ hμi hM.le hκ hC
        (fun j hj => neg_le_of_abs_le (hi.2.2.2.2.2.2 j (by omega)))
        (fun j v _ _ _ => hBtM i j v) w
      refine hc.trans (le_add_of_le_of_nonneg ?_ hite)
      rw [← hA, ← hz, hK', mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM.le
      have h2 : μ * z ≤ μ * min z 0 + μ * C := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hμ
        rcases le_total z 0 with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      linarith
    · rw [walkSum, if_pos hw0]
      have hzC : -C ≤ z := by
        have h1 : (y i 0 : ℝ) ≤ w := by exact_mod_cast hw0.le
        exact hy0.1.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
      by_cases hp : 0 ≤ v' i - w + (m' i - 0 : ℕ)
      · have h1 := hest i hi 0 w (Nat.zero_le _) hw0 hp
        rw [Nat.cast_zero, mul_zero, zero_pow three_ne_zero, mul_zero, neg_zero, Real.exp_zero,
          mul_one] at h1
        refine h1.trans (le_add_of_le_of_nonneg ?_ hite)
        have h2 : M ≤ M * Real.exp (μ * C) * Real.exp (μ * min z 0) := by
          rw [mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_right hM.le (Real.one_le_exp ?_)
          rw [← mul_add]
          refine mul_nonneg hμ ?_
          rcases le_total z 0 with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith
        exact h2.trans (mul_le_mul_of_nonneg_right hMK (Real.exp_nonneg _))
      · have hfar : T / (8 * δ i ^ 2) < z := by
          by_contra hcon
          refine hp (hpos i hi 0 w (Nat.zero_le _) ?_)
          rw [Nat.cast_zero, mul_zero, add_zero, ← hz]
          refine (mul_le_mul_of_nonneg_left (not_lt.1 hcon) (sq_nonneg _)).trans_eq ?_
          field_simp
        have ht0 : 0 ≤ t i := by
          have h1 : 0 < δ i ^ 3 * t i / 2 := lt_of_lt_of_le (by positivity) hi.2.1
          exact (pos_of_mul_pos_right (by linarith : 0 < δ i ^ 3 * t i) (by positivity)).le
        rw [if_pos hfar, abs_mul, abs_inv, abs_of_pos hd]
        refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hM.le (Real.exp_nonneg _))
          (Real.exp_nonneg _)) (mul_le_of_le_one_right (inv_nonneg.2 hd.le) ?_)
        exact abs_Bfun_le_one ht0 _ _ _ _ (not_le.1 hp)
  intro Ω _ P _ W hW hcont
  have H : WalkScaling l δ (fun i => m' i + 1) y w c Bt h Bl a M := by
    refine ⟨hδ, h0, hm2, hw, hy, hBtM', ?_, ?_, hh, ?_, fun σ z => abs_clip_le hM.le _⟩
    rotate_left
    · intro e he
      set L : ℝ := max 1 (M / (e * κ)) with hL
      refine ⟨L, .of_forall fun i j v _ _ hLj => (hBtM i j v).trans ?_⟩
      have hL1 : 1 ≤ L := le_max_left _ _
      have h1 : M ≤ e * (κ * L) := by
        have := le_max_right 1 (M / (e * κ))
        rw [← hL, div_le_iff₀ (mul_pos he hκ)] at this
        linarith
      have h2 : κ * L ≤ κ * (δ i ^ 2 * j) ^ 3 :=
        mul_le_mul_of_nonneg_left (hLj.trans (le_self_pow₀ (hL1.trans hLj) three_ne_zero)) hκ.le
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ he.le)
      have := Real.add_one_le_exp (κ * (δ i ^ 2 * j) ^ 3)
      linarith
    · exact (continuous_clip M).comp ((continuous_S hT).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.add continuous_snd)))
    intro σ z e he
    set g₁ : α × ℕ × ℤ → ℝ := fun q => δ q.1 ^ 2 * q.2.1 with hg₁
    set g₂ : α × ℕ × ℤ → ℝ := fun q => δ q.1 * (q.2.2 + 2 * q.2.1 - c q.1) with hg₂
    set s : Set (α × ℕ × ℤ) := {q | y q.1 q.2.1 < q.2.2} with hs
    set F : Filter (α × ℕ × ℤ) :=
      comap Prod.fst l ⊓ comap g₁ (𝓝 σ) ⊓ comap g₂ (𝓝 z) ⊓ 𝓟 s with hF
    have f1 : Tendsto Prod.fst F l :=
      tendsto_comap.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_left))
    have f2 : Tendsto g₁ F (𝓝 σ) :=
      tendsto_comap.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_right))
    have f3 : Tendsto g₂ F (𝓝 z) := tendsto_comap.mono_left (inf_le_left.trans inf_le_right)
    have f4 : ∀ᶠ q in F, q ∈ s := mem_inf_of_right (mem_principal_self s)
    have hδF := h0.comp f1
    have hG : ∀ᶠ q in F, Good q.1 := f1.eventually hgood
    have hjm : ∀ᶠ q in F, q.2.1 ≤ m' q.1 := by
      have h1 := f1.eventually (hm2.eventually_ge_atTop (σ + 2))
      filter_upwards [h1, f2.eventually_le_const (lt_add_one σ), hG] with q a1 a2 a3
      have hd := hδ q.1
      have hd1 : δ q.1 ≤ 1 := a3.1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : δ q.1 ^ 2 * q.2.1 + 1 ≤ δ q.1 ^ 2 * (m' q.1 + 1) := by
        push_cast at a1
        simp only [hg₁] at a2
        linarith
      have h4 : δ q.1 ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
      have h5 : δ q.1 ^ 2 * q.2.1 ≤ δ q.1 ^ 2 * m' q.1 := by
        rw [mul_add, mul_one] at h3
        linarith
      exact_mod_cast le_of_mul_le_mul_left h5 (pow_pos hd 2)
    have hp0 : ∀ᶠ q in F, 0 ≤ v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ) := by
      filter_upwards [hG, hjm,
        (hδF.mul f3).eventually_le_const (show 0 * z < 2 by rw [zero_mul]; norm_num)]
        with q a1 a2 a4
      refine hpos q.1 a1 q.2.1 (g₂ q) q.2.2 a2 rfl ?_
      have := abs_nonneg a
      simp only [Function.comp] at a4
      linarith
    have hsc : Scaling F (fun q => δ q.1) (fun q => (v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ)).toNat)
        (fun q => -((m' q.1 - q.2.1 : ℕ) : ℤ)) (fun q => t q.1) T (X - σ) (D + z) := by
      have e1 : ∀ᶠ q in F, (((v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ)).toNat : ℕ) : ℝ)
          = v' q.1 - q.2.2 + (m' q.1 - q.2.1) := by
        filter_upwards [hp0, hjm] with q a1 a2
        have : (((v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ)).toNat : ℕ) : ℤ)
            = v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ) := Int.toNat_of_nonneg a1
        rw [← Int.cast_natCast (R := ℝ), this]
        push_cast [Nat.cast_sub a2]
        ring
      have htwo : Tendsto (fun q => δ q.1 ^ 2 * (t q.1 / 4
          - ((v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ)).toNat : ℝ))) F (𝓝 (X - σ)) := by
        have h1 := ((hX.comp f1).sub f2).add (hδF.mul f3)
        rw [zero_mul, add_zero] at h1
        refine h1.congr' (e1.mono fun q hq => ?_)
        simp only [Function.comp, hg₁, hg₂]
        rw [hq]; ring
      refine ⟨.of_forall fun q => hδ q.1, hδF, htime.comp f1, ?_, htwo, ?_⟩
      · have h1 := (((htime.comp f1).div_const 4).sub (hδF.mul htwo))
        have e : 2 * T / 4 - 0 * (X - σ) = T / 2 := by ring
        rw [e] at h1
        refine h1.congr fun q => ?_
        simp only [Function.comp]
        ring
      · have h1 := (hD.comp f1).add f3
        refine h1.congr' ?_
        filter_upwards [e1, hjm] with q hq a2
        simp only [Function.comp, hg₂]
        rw [hq]
        push_cast [Nat.cast_sub a2]
        ring
    have hlim : Tendsto (fun q => Bt q.1 q.2.1 q.2.2) F (𝓝 (Bl σ z)) := by
      have hS := hsc.tendsto_core_S hT
      have hev : ∀ᶠ q in F, Bt q.1 q.2.1 q.2.2 = (((δ q.1 : ℝ) : ℂ)⁻¹
          * core (v' q.1 - q.2.2 + (m' q.1 - q.2.1 : ℕ)).toNat (-((m' q.1 - q.2.1 : ℕ) : ℤ))
            (t q.1) (1 - line T (X - σ) * δ q.1)).re := by
        have h1 : ∀ᶠ q in F, line T (X - σ) * δ q.1 < 1 := by
          have := hδF.const_mul (line T (X - σ))
          rw [mul_zero] at this
          exact this.eventually_lt_const one_pos
        filter_upwards [h1, hG, hjm, hp0, f4] with q a1 a2 a3 a4 a5
        have hline : 0 ≤ line T (X - σ) := by
          rw [line, if_neg hT.ne']
          positivity
        have hr0 : 0 < 1 - line T (X - σ) * δ q.1 := by linarith
        have hr2 : 1 - line T (X - σ) * δ q.1 < 2 := by
          have := mul_nonneg hline (hδ q.1).le
          linarith
        simp only [hBt]
        rw [if_pos ⟨a2, a3, a4, a5⟩, ← Bfun_eq_core hr0 hr2 _ _ _ _ _ a4, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      have h2 : Tendsto (fun q => Bt q.1 q.2.1 q.2.2) F (𝓝 (S T (X - σ) (D + z))) :=
        hS.congr' (hev.mono fun q hq => hq.symm)
      rcases eq_or_neBot F with hbot | hne
      · rw [hbot]; exact tendsto_bot
      have hle : |S T (X - σ) (D + z)| ≤ M :=
        le_of_tendsto h2.abs (.of_forall fun q => hBtM' _ _ _)
      simp only [hBl]
      rwa [clip_of_abs_le hle]
    have h5 : ∀ᶠ q in F, |Bt q.1 q.2.1 q.2.2 - Bl σ z| ≤ e := by
      filter_upwards [Metric.tendsto_nhds.1 hlim e he] with q hq
      exact (Real.dist_eq (Bt q.1 q.2.1 q.2.2) (Bl σ z) ▸ hq).le
    rw [hF, eventually_inf_principal] at h5
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff_superset.1 h5
    obtain ⟨U1, hU1, V1, hV1, hUV1⟩ := mem_inf_iff_superset.1 hU
    obtain ⟨A, hA, hAU⟩ := mem_comap.1 hU1
    obtain ⟨B1, hB1, hBV⟩ := mem_comap.1 hV1
    obtain ⟨B2, hB2, hB2V⟩ := mem_comap.1 hV
    obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.1 hB1
    obtain ⟨r2, hr2, hb2⟩ := Metric.mem_nhds_iff.1 hB2
    refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
    filter_upwards [hA] with i hi j v hv hj1 hj2
    have q1 : ((i, j, v) : α × ℕ × ℤ) ∈ U := by
      refine hUV1 ⟨hAU hi, hBV (hb1 ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact hj1.trans_le (min_le_left _ _)
    have q2 : ((i, j, v) : α × ℕ × ℤ) ∈ V := by
      refine hB2V (hb2 ?_)
      rw [Metric.mem_ball, Real.dist_eq]
      exact hj2.trans_le (min_le_right _ _)
    exact hUV ⟨q1, q2⟩ hv
  refine (tendsto_walkSum H hW hcont).congr' ?_
  have hw1 : ∀ᶠ i in l, |δ i * (w i - c i) - a| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hw 1 one_pos] with i hi
    exact (Real.dist_eq (δ i * (w i - c i)) a ▸ hi).le
  filter_upwards [hgood, hw1, hsmall (|a| + 1) (by positivity)] with i hi hwi hs
  rw [← walkSum_const_mul]
  have hs1 : ∀ (j : ℕ) (v : ℤ), j ≤ m' i → Good i →
      δ i * (v + 2 * j - c i) ≤ C * (1 + δ i ^ 2 * j) + 1 →
      δ i ^ 2 * (δ i * (v + 2 * j - c i)) ≤ T / 8 := by
    intro j v hj hg hu
    have := abs_nonneg a
    exact hs j v hj hg (by linarith)
  by_cases hw0 : y i 0 < w i
  · change walkSum (y i) (Bt i) (m' i + 1) 0 (w i) = _
    rw [walkSum, walkSum, if_pos hw0, if_pos hw0]
    refine hat i hi 0 (w i) (Nat.zero_le _) hw0 (hs 0 (w i) (Nat.zero_le _) hi ?_)
    have h1 := (abs_le.1 hwi).2
    have h2 := le_abs_self a
    rw [Nat.cast_zero, mul_zero, add_zero, mul_zero, add_zero, mul_one]
    linarith
  · exact heq i hi hs1 (w i) hw0

end FiniteRangeExclusion.Tasep
