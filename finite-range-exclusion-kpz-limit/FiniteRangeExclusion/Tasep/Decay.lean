/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Uniform

/-!
# Cubic decay of the kernel in the level

The bound that dominates the walk side of the kernel: with a radius that follows the level,
the rescaled integral decays like `exp (-κ σ³)` uniformly in the mesh.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Tasep

/-- A cubic with negative leading coefficient is bounded above. -/
theorem quad_add_lin_sub_cubic_le {A B d c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d)
    (hc : 0 ≤ c) : A * c ^ 2 + B * c - d * c ^ 3 ≤ (A + B) * ((A + B) / d + 1) ^ 2 := by
  set c1 := (A + B) / d + 1 with hc1
  have h1 : 1 ≤ c1 := by
    have : 0 ≤ (A + B) / d := div_nonneg (add_nonneg hA hB) hd.le
    linarith
  rcases le_total c c1 with h | h
  · have h2 : c ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ hc h 2
    have h3 : c ≤ c1 ^ 2 := h.trans (le_self_pow₀ h1 two_ne_zero)
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    have h5 := mul_le_mul_of_nonneg_left h3 hB
    have h6 : 0 ≤ d * c ^ 3 := mul_nonneg hd.le (pow_nonneg hc 3)
    nlinarith
  · have h2 : A + B ≤ d * c := by
      have : (A + B) / d ≤ c := by linarith
      rwa [div_le_iff₀ hd, mul_comm] at this
    have h3 : 1 ≤ c := h1.trans h
    have h4 : c ≤ c ^ 2 := le_self_pow₀ h3 two_ne_zero
    have h5 := mul_le_mul_of_nonneg_left h4 hB
    have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg c)
    have h7 : 0 ≤ (A + B) * c1 ^ 2 := mul_nonneg (add_nonneg hA hB) (sq_nonneg _)
    nlinarith

/-- The exponent at the radius `1 - c δ`, in scaled variables. -/
theorem exponent_eq {p k : ℕ} {t c δ E F : ℝ} (hδ : δ ≠ 0) (hp : (p : ℝ) = t / 4 - E / δ ^ 2)
    (hk : (k : ℝ) = t / 2 - p - F / δ) :
    -(c * δ) * (t / 2 - p - k) - (c * δ) ^ 2 * ((p : ℝ) - k) / 2
        + (c * δ) ^ 3 * ((p : ℝ) + k) / 3 + k * (c * δ) ^ 4 / 2
      = -F * (c * (1 + c * δ / 2 + (c * δ) ^ 2 / 3)) + c ^ 2 * E
        + c ^ 3 * (δ ^ 3 * t / 2 / 3 + δ ^ 3 * k * (c * δ) / 2) := by
  have e1 : t / 2 - p - k = F / δ := by rw [hk]; ring
  have e2 : (p : ℝ) - k = -2 * E / δ ^ 2 + F / δ := by
    rw [hk, hp]
    field_simp
    ring
  have e3 : (p : ℝ) + k = t / 2 - F / δ := by rw [hk]; ring
  rw [e1, e2, e3]
  field_simp
  ring

set_option maxHeartbeats 6000000 in
/-- **Cubic decay.** The constants depend only on the time and on the bounds for the data. -/
theorem exists_decay {T K C : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ M κ δ₀ : ℝ, 0 < M ∧ 0 < κ ∧ 0 < δ₀ ∧ ∀ (p k : ℕ) (t δ σ E F e : ℝ), 0 ≤ e →
      0 < δ → δ ≤ δ₀ → 99 / 100 * T ≤ δ ^ 3 * t / 2 → δ ^ 3 * t / 2 ≤ 101 / 100 * T →
      (p : ℝ) = t / 4 - E / δ ^ 2 → (k : ℝ) = t / 2 - p - F / δ → 0 ≤ σ →
      σ * δ ≤ 51 / 100 * T → δ ^ 3 * k ≤ 51 / 100 * T → E ≤ -σ + K + δ * e →
      -σ - K ≤ E → -(C * (1 + σ)) - K + e ≤ F →
      ∃ r : ℝ, 0 < r ∧ r < 2 ∧
        δ⁻¹ * ‖core p (-(k : ℤ)) t r‖ ≤ M * Real.exp (-(κ * σ ^ 3) - e / 2) := by
  set c0 : ℝ := 3 * K / T + 1 with hc0
  have hc01 : 1 ≤ c0 := by
    have : 0 ≤ 3 * K / T := div_nonneg (by linarith) hT.le
    linarith
  have hc0T : c0 * T = 3 * K + T := by
    rw [hc0]
    field_simp
  set A : ℝ := 5 / 6 * T * c0 + K + 8 / 5 * C * T with hA
  set B : ℝ := 7 / 5 * (C + K) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set d : ℝ := 26 / 100 * T with hd
  have hd0 : 0 < d := by positivity
  set M0 : ℝ := (A + B) * ((A + B) / d + 1) ^ 2 with hM0
  set g : ℝ := 2 / 5 * T with hg
  have hg0 : 0 < g := by positivity
  refine ⟨Real.sqrt (Real.pi / g) / 2 * Real.exp M0, T / 10 / (114 / 100 * T) ^ 3,
    min (1 / (20 * c0)) (min (T / (100 * (K + 1))) (1 / 100)), ?_, by positivity, ?_, ?_⟩
  · have : 0 < Real.sqrt (Real.pi / g) := Real.sqrt_pos.2 (div_pos Real.pi_pos hg0)
    positivity
  · exact lt_min (div_pos one_pos (by linarith))
      (lt_min (div_pos hT (by linarith)) (by norm_num))
  intro p k t δ σ E F e he hδ hδ0 ht1 ht2 hp hk hσ hσδ hkδ hE1 hE2 hF
  set s : ℝ := min σ (3 * T / (8 * δ)) with hs
  set c : ℝ := 6 / 5 * s / T + c0 with hc
  set x : ℝ := c * δ with hx
  set τ : ℝ := δ ^ 3 * t / 2 with hτ
  have hs0 : 0 ≤ s := le_min hσ (div_nonneg (by linarith) (by linarith))
  have hsσ : s ≤ σ := min_le_left _ _
  have hsδ : s * δ ≤ 3 * T / 8 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right σ (3 * T / (8 * δ))) hδ.le
    refine h.trans_eq ?_
    field_simp
  have hcT : c * T = 6 / 5 * s + (3 * K + T) := by
    rw [hc, add_mul, hc0T, div_mul_cancel₀ _ hT.ne']
  have hc00 : c0 ≤ c := by
    have : 0 ≤ 6 / 5 * s / T := div_nonneg (by linarith) hT.le
    linarith
  have hc1 : 1 ≤ c := hc01.trans hc00
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) hδ.le
  have hc0δ : c0 * δ ≤ 1 / 20 := by
    have h := mul_le_mul_of_nonneg_left (hδ0.trans (min_le_left _ _)) (by linarith : 0 ≤ c0)
    refine h.trans_eq ?_
    field_simp
  have hKδ : δ * (K + 1) ≤ T / 100 := by
    have h := mul_le_mul_of_nonneg_right (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith : 0 ≤ K + 1)
    refine h.trans_eq ?_
    field_simp
  have hxT : x * T = 6 / 5 * (s * δ) + (3 * (K * δ) + T * δ) := by
    rw [hx, mul_right_comm, hcT]
    ring
  have hxle : x ≤ 1 / 2 := by
    have h1 : x * T = 6 / 5 * (s * δ) + (c0 * δ) * T := by
      rw [hxT]
      linear_combination -δ * hc0T
    have h2 : x * T ≤ 1 / 2 * T := by
      rw [h1]
      have := mul_le_mul_of_nonneg_right hc0δ hT.le
      linarith
    exact le_of_mul_le_mul_right h2 hT
  -- the gap
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) ht1
  have hgap : g ≤ δ ^ 2 * (t / 2 - 2 * p / (1 + x) ^ 2) := by
    have h1x : (0 : ℝ) < 1 + x := by linarith
    have e' : δ ^ 2 * (t / 2 - 2 * p / (1 + x) ^ 2)
        = (τ / δ * ((1 + x) ^ 2 - 1) + 2 * E) / (1 + x) ^ 2 := by
      have ht : t = 2 * τ / δ ^ 3 := by
        rw [hτ]
        field_simp
      rw [hp, ht]
      field_simp
      ring
    rw [e', le_div_iff₀ (pow_pos h1x 2)]
    have hsq : (1 + x) ^ 2 ≤ 9 / 4 := by nlinarith
    have hg9 : g * (1 + x) ^ 2 ≤ 9 / 10 * T := by
      have := mul_le_mul_of_nonneg_left hsq hg0.le
      rw [hg] at this ⊢
      linarith
    refine hg9.trans ?_
    have key : δ * (9 / 10 * T - 2 * E) ≤ τ * ((1 + x) ^ 2 - 1) := by
      have h2 : (1 + x) ^ 2 - 1 = 2 * x + x ^ 2 := by ring
      rcases le_total σ (3 * T / (8 * δ)) with h | h
      · have hsσ' : s = σ := min_eq_left h
        have h3 : 2 * x ≤ (1 + x) ^ 2 - 1 := by rw [h2]; nlinarith
        have h4 : 99 / 100 * (2 * (x * T)) ≤ τ * ((1 + x) ^ 2 - 1) := by
          have := mul_le_mul ht1 h3 (by linarith) hτ0.le
          refine le_trans (le_of_eq ?_) this
          ring
        refine le_trans ?_ h4
        rw [hxT, hsσ']
        have h5 : δ * -E ≤ δ * (σ + K) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        have h6 : 0 ≤ σ * δ := mul_nonneg hσ hδ.le
        have h7 : 0 ≤ K * δ := mul_nonneg hK hδ.le
        have h8 : 0 ≤ T * δ := mul_nonneg hT.le hδ.le
        linarith
      · have hsσ' : s = 3 * T / (8 * δ) := min_eq_right h
        have h3 : 45 / 100 ≤ x := by
          have h4 : s * δ = 3 * T / 8 := by
            rw [hsσ']
            field_simp
          have h5 : 45 / 100 * T ≤ x * T := by
            rw [hxT, h4]
            have h7 : 0 ≤ K * δ := mul_nonneg hK hδ.le
            have h8 : 0 ≤ T * δ := mul_nonneg hT.le hδ.le
            linarith
          exact le_of_mul_le_mul_right h5 hT
        have h6 : 11 / 10 ≤ (1 + x) ^ 2 - 1 := by rw [h2]; nlinarith
        have h7 : 99 / 100 * T * (11 / 10) ≤ τ * ((1 + x) ^ 2 - 1) :=
          mul_le_mul ht1 h6 (by norm_num) hτ0.le
        refine le_trans ?_ h7
        have h5 : δ * -E ≤ δ * (σ + K) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        have h8 : δ * (9 / 10 * T + 2 * K) ≤ 3 / 100 * T := by
          have hδ100 : δ ≤ 1 / 100 :=
            hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
          have h9 : δ * K ≤ T / 100 := by
            have := hKδ
            linarith
          have h10 := mul_le_mul_of_nonneg_right hδ100 (by positivity : (0 : ℝ) ≤ 9 / 10 * T)
          linarith
        linarith
    have h9 := div_le_div_of_nonneg_right key hδ.le
    rw [mul_div_cancel_left₀ _ hδ.ne'] at h9
    have e9 : τ * ((1 + x) ^ 2 - 1) / δ = τ / δ * ((1 + x) ^ 2 - 1) := by ring
    linarith
  -- the exponent
  have hexp : -x * (t / 2 - p - k) - x ^ 2 * ((p : ℝ) - k) / 2 + x ^ 3 * ((p : ℝ) + k) / 3
      + k * x ^ 4 / 2 ≤ M0 - T / 10 / (114 / 100 * T) ^ 3 * σ ^ 3 - e / 2 := by
    rw [hx, exponent_eq hδ.ne' hp hk, ← hx, ← hτ]
    have hc0' : 0 ≤ c := by linarith
    have hσc : σ ≤ 114 / 100 * T * c := by
      have h1 : σ ≤ 136 / 100 * s := by
        rcases le_total σ (3 * T / (8 * δ)) with h | h
        · have : s = σ := min_eq_left h
          rw [this]; linarith
        · have : s = 3 * T / (8 * δ) := min_eq_right h
          have h2 : s * δ = 3 * T / 8 := by rw [this]; field_simp
          have h3 : σ * δ ≤ 136 / 100 * s * δ := by
            rw [mul_assoc, h2]; linarith
          exact le_of_mul_le_mul_right h3 hδ
      have h2 : 114 / 100 * T * c = 114 / 100 * (6 / 5 * s + (3 * K + T)) := by
        rw [mul_assoc, mul_comm T c, hcT]
      rw [h2]
      linarith
    have h1 : -F * (c * (1 + x / 2 + x ^ 2 / 3))
        ≤ (C * (1 + σ) + K) * (7 / 5 * c) - e * (c * (1 + x / 2 + x ^ 2 / 3)) := by
      have h2 : 1 + x / 2 + x ^ 2 / 3 ≤ 7 / 5 := by nlinarith
      have h3 : 0 ≤ c * (1 + x / 2 + x ^ 2 / 3) := mul_nonneg hc0' (by positivity)
      have h4 : -F ≤ C * (1 + σ) + K - e := by linarith
      have h18 : (C * (1 + σ) + K - e) * (c * (1 + x / 2 + x ^ 2 / 3))
          = (C * (1 + σ) + K) * (c * (1 + x / 2 + x ^ 2 / 3))
            - e * (c * (1 + x / 2 + x ^ 2 / 3)) := by ring
      have h5 : 0 ≤ C * (1 + σ) + K := by positivity
      refine (mul_le_mul_of_nonneg_right h4 h3).trans (h18.le.trans (sub_le_sub_right
        (mul_le_mul_of_nonneg_left ?_ h5) _))
      have := mul_le_mul_of_nonneg_left h2 hc0'
      linarith
    have h6 : c ^ 2 * E ≤ c ^ 2 * (K - s) + e * (c * x) := by
      have := mul_le_mul_of_nonneg_left (show E ≤ K - s + δ * e by linarith) (sq_nonneg c)
      refine this.trans_eq ?_
      rw [hx]; ring
    have h19 : e * (c * x) ≤ e * (c * (1 + x / 2 + x ^ 2 / 3)) - e / 2 := by
      have h20 : 1 / 2 ≤ c * (1 + x / 2 + x ^ 2 / 3 - x) := by
        have h21 : 1 / 2 ≤ 1 + x / 2 + x ^ 2 / 3 - x := by
          have := sq_nonneg x
          linarith
        have h22 := mul_le_mul hc1 h21 (by norm_num) hc0'
        rwa [one_mul] at h22
      have h23 := mul_le_mul_of_nonneg_left h20 he
      have e23 : e * (c * (1 + x / 2 + x ^ 2 / 3 - x))
          = e * (c * (1 + x / 2 + x ^ 2 / 3)) - e * (c * x) := by ring
      linarith
    have h7 : c ^ 3 * (τ / 3 + δ ^ 3 * k * x / 2) ≤ c ^ 3 * (47 / 100 * T) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0' 3)
      have h8 : δ ^ 3 * k * x ≤ 51 / 100 * T * (1 / 2) :=
        mul_le_mul hkδ hxle hx0 (by positivity)
      linarith
    have es : s = 5 / 6 * (c * T) - 5 / 6 * (c0 * T) := by
      rw [hcT, hc0T]; ring
    have h9 : c ^ 2 * (K - s) = -(5 / 6 * T) * c ^ 3 + (5 / 6 * T * c0 + K) * c ^ 2 := by
      rw [es]; ring
    have h10 : (C * (1 + σ) + K) * (7 / 5 * c) ≤ 8 / 5 * C * T * c ^ 2 + B * c := by
      have h11 : C * σ * (7 / 5 * c) ≤ C * (114 / 100 * T * c) * (7 / 5 * c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσc hC) (by linarith)
      have h12 : 0 ≤ C * T * c ^ 2 := mul_nonneg (mul_nonneg hC hT.le) (sq_nonneg c)
      rw [hB]
      nlinarith
    have h13 := quad_add_lin_sub_cubic_le hA0 hB0 hd0 hc0'
    have h14 : T / 10 / (114 / 100 * T) ^ 3 * σ ^ 3 ≤ T / 10 * c ^ 3 := by
      have h15 := pow_le_pow_left₀ hσ hσc 3
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left h15 (by positivity)).trans_eq ?_
      ring
    rw [← hM0, hd] at h13
    rw [h9] at h6
    have h16 : A * c ^ 2 = (5 / 6 * T * c0 + K) * c ^ 2 + 8 / 5 * C * T * c ^ 2 := by
      rw [hA]; ring
    have h17 : c ^ 3 * (47 / 100 * T) - 5 / 6 * T * c ^ 3
        ≤ -(26 / 100 * T * c ^ 3) - T / 10 * c ^ 3 := by
      have : 0 ≤ T * c ^ 3 := mul_nonneg hT.le (pow_nonneg hc0' 3)
      linarith
    linarith
  refine ⟨1 - x, by linarith, by linarith, ?_⟩
  have h := inv_mul_norm_core_le p k (t := t) (x := x) (δ := δ) (g := g) hx0 hxle hδ hg0 hgap
  refine h.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  linarith

end FiniteRangeExclusion.Tasep
