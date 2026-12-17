import GroupApproximation.Stirring.Close.Statement

/-!
# Endless loops: the choice of constants

(7.24) and (7.25) of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
(24 September 2026): with `s = p ^ (-11/10)` and `R = ⌈Cst s⌉` every error in the expected leakage is
at most a constant times `p ^ (1089/1000)`, so the whole error is at most `p` for all small `p`.
-/

set_option autoImplicit false

namespace GroupApproximation.Stirring.Close

private theorem errors_aux {C₁ C₂ C₃ E E₁ E₂ ρ X δ t m : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (h₃ : 0 ≤ C₃) (hE : 0 ≤ E) (hE₁ : E₁ ≤ E) (hE₂ : E₂ ≤ E) (hρ : 1 ≤ ρ) (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hm : 0 ≤ m) :
    m * (1 - (C₂ + 2 * C₁ + 2 * C₃ + 2) * (E + ρ * (X + δ + t))) ≤
      m * (1 - (C₂ * (E₂ + ρ * (X + δ)) + 2 * (C₁ * E₁) + 2 * δ)) - 2 * (C₃ * m * ρ) * t := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hY : δ ≤ ρ * (X + δ) := by
    have h := mul_nonneg hρ0 hX
    have h' := mul_nonneg (sub_nonneg.2 hρ) hδ
    nlinarith
  have hY0 : 0 ≤ ρ * (X + δ) := hδ.trans hY
  have hZ0 : 0 ≤ ρ * t := mul_nonneg hρ0 ht
  have key : C₂ * (E₂ + ρ * (X + δ)) + 2 * (C₁ * E₁) + 2 * δ + 2 * C₃ * (ρ * t) ≤
      (C₂ + 2 * C₁ + 2 * C₃ + 2) * (E + ρ * (X + δ) + ρ * t) := by
    generalize ρ * (X + δ) = Y at hY hY0 ⊢
    generalize ρ * t = Z at hZ0 ⊢
    have a1 := mul_le_mul_of_nonneg_left hE₂ h₂
    have a2 := mul_le_mul_of_nonneg_left hE₁ h₁
    have a3 := mul_nonneg h₂ hZ0
    have a4 := mul_nonneg h₁ hY0
    have a5 := mul_nonneg h₁ hZ0
    have a6 := mul_nonneg h₃ hE
    have a7 := mul_nonneg h₃ hY0
    nlinarith
  have key' := mul_le_mul_of_nonneg_left key hm
  have e : E + ρ * (X + δ + t) = E + ρ * (X + δ) + ρ * t := by ring
  rw [e]
  have e' : 2 * (C₃ * m * ρ) * t = m * (2 * C₃ * (ρ * t)) := by ring
  rw [e']
  linarith

/-- The four errors of the expected leakage fit into one. -/
theorem errors_fit (d : ℕ) : ErrorsFit d := by
  intro C₁ C₂ C₃ c c₁ c₂ s δ m R h₁ h₂ h₃ hc₁ hc₂ hs hδ hm hR
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have e₁ : Real.exp (-(c₁ * s)) ≤ Real.exp (-(c * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc₁ hs.le))
  have e₂ : Real.exp (-(c₂ * s)) ≤ Real.exp (-(c * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc₂ hs.le))
  have h := errors_aux (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) h₁ h₂ h₃ (Real.exp_pos (-(c * s))).le e₁ e₂
    (Real.one_le_rpow hR' (by norm_num : (0 : ℝ) ≤ 1 / 100))
    (Real.rpow_nonneg hs.le (-(d : ℝ) / 2)) hδ (inv_pos.2 hs).le hm.le
  rw [div_eq_mul_inv]
  exact h

/-- Every error is at most a constant times `p ^ (1089/1000)`. -/
theorem leakageAt_le {d : ℕ} (hd : 3 ≤ d) {C c ξ Cst : ℝ} (hC : 0 < C) (hc : 0 < c) (hξ : 0 < ξ)
    (hCst : 1 ≤ Cst) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      leakageAt d C c ξ Cst p ≤ K * p ^ (1089 / 1000 : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ξ)
  have hn' : 2 ≤ ξ * n := by
    have h := (div_le_iff₀ hξ).1 hn
    rwa [mul_comm] at h
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 / c ^ 2 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = Cst + 1 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = n.factorial / c ^ n := ⟨_, rfl⟩
  have hCst0 : 0 < Cst := by linarith
  have h1K₁ : 1 ≤ K₁ := by linarith
  have h0K₀ : 0 < K₀ := by rw [hK₀]; positivity
  have h0K₁ : 0 < K₁ := by linarith
  have h0K₂ : 0 < K₂ := by rw [hK₂]; positivity
  refine ⟨C * (K₀ + 2 * K₁ + C * K₁ ^ (d + 1) + C * K₂), by positivity, ?_⟩
  intro p hp hp1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = timeScale p := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hp1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hsp : ∀ t : ℝ, s ^ t = p ^ (-(11 / 10) * t) := fun t => by
    rw [hsdef, timeScale, ← Real.rpow_mul hp.le]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = p ^ (1089 / 1000 : ℝ) := ⟨_, rfl⟩
  have hle : ∀ t : ℝ, 1089 / 1000 ≤ t → p ^ t ≤ q := fun t ht => by
    rw [hq]
    exact Real.rpow_le_rpow_of_exponent_ge hp hp1 ht
  have hsinv : s⁻¹ ≤ q := by
    rw [← Real.rpow_neg_one s, hsp]
    exact hle _ (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ballRadius Cst p := ⟨_, rfl⟩
  have hRlow : Cst * s ≤ R := by
    rw [hR, hsdef]
    exact Nat.le_ceil _
  have hsR : s ≤ R := by
    have h := mul_nonneg (sub_nonneg.2 hCst) hs0.le
    linarith
  have hRup : (R : ℝ) ≤ K₁ * s := by
    have h : (⌈Cst * s⌉₊ : ℝ) < Cst * s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' : (R : ℝ) < Cst * s + 1 := by
      rw [hR, ballRadius, ← hsdef]
      exact h
    rw [hK₁, add_mul, one_mul]
    linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRα : (R : ℝ) ^ (1 / 100 : ℝ) ≤ K₁ * s ^ (1 / 100 : ℝ) := by
    calc (R : ℝ) ^ (1 / 100 : ℝ) ≤ (K₁ * s) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow hR0.le hRup (by norm_num)
      _ = K₁ ^ (1 / 100 : ℝ) * s ^ (1 / 100 : ℝ) := Real.mul_rpow h0K₁.le hs0.le
      _ ≤ K₁ * s ^ (1 / 100 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs0.le _)
          calc K₁ ^ (1 / 100 : ℝ) ≤ K₁ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1K₁ (by norm_num)
            _ = K₁ := Real.rpow_one _
  have hρ0 : 0 ≤ (R : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg hR0.le _
  -- the flow energy `R ^ α / s`
  have hsα : s ^ (1 / 100 : ℝ) * s⁻¹ ≤ q := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs0, hsp]
    exact hle _ (by norm_num)
  have hT1 : (R : ℝ) ^ (1 / 100 : ℝ) * s⁻¹ ≤ K₁ * q := by
    calc (R : ℝ) ^ (1 / 100 : ℝ) * s⁻¹ ≤ (K₁ * s ^ (1 / 100 : ℝ)) * s⁻¹ :=
          mul_le_mul_of_nonneg_right hRα (inv_pos.2 hs0).le
      _ = K₁ * (s ^ (1 / 100 : ℝ) * s⁻¹) := by ring
      _ ≤ K₁ * q := mul_le_mul_of_nonneg_left hsα h0K₁.le
  -- the diffusion term `R ^ α * s ^ (-d/2)`
  have hsd : s ^ (-(d : ℝ) / 2) ≤ s⁻¹ := by
    rw [← Real.rpow_neg_one s]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have hT2 : (R : ℝ) ^ (1 / 100 : ℝ) * s ^ (-(d : ℝ) / 2) ≤ K₁ * q :=
    (mul_le_mul_of_nonneg_left hsd hρ0).trans hT1
  -- the first part of `δ`
  have hT3 : (R : ℝ) ^ (1 / 100 : ℝ) * ((R : ℝ) ^ d * p ^ (2 * d)) ≤ K₁ ^ (d + 1) * q := by
    have h1 : (R : ℝ) ^ d ≤ K₁ ^ d * s ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hR0.le hRup d
    have h2 : s ^ (1 / 100 : ℝ) * (s ^ d * p ^ (2 * d)) ≤ q := by
      rw [← Real.rpow_natCast s d, ← Real.rpow_natCast p (2 * d), hsp, hsp, ← Real.rpow_add hp,
        ← Real.rpow_add hp]
      apply hle
      push_cast
      linarith
    calc (R : ℝ) ^ (1 / 100 : ℝ) * ((R : ℝ) ^ d * p ^ (2 * d))
        ≤ (K₁ * s ^ (1 / 100 : ℝ)) * ((K₁ ^ d * s ^ d) * p ^ (2 * d)) :=
          mul_le_mul hRα (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
            (by positivity)
      _ = K₁ ^ (d + 1) * (s ^ (1 / 100 : ℝ) * (s ^ d * p ^ (2 * d))) := by ring
      _ ≤ K₁ ^ (d + 1) * q := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the second part of `δ`
  have hkey : (R : ℝ) ^ 2 ≤ K₂ * Real.exp (c * (R : ℝ) ^ ξ) := by
    have h1 : (R : ℝ) ^ 2 ≤ ((R : ℝ) ^ ξ) ^ n := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ ξ) n, ← Real.rpow_mul hR0.le,
        ← Real.rpow_natCast (R : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by exact_mod_cast hn')
    have h2 := Real.pow_div_factorial_le_exp (show 0 ≤ c * (R : ℝ) ^ ξ by positivity) n
    have h3 : (0 : ℝ) < n.factorial := by positivity
    rw [div_le_iff₀ h3, mul_pow] at h2
    rw [hK₂, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (R : ℝ) ^ 2 * c ^ n ≤ ((R : ℝ) ^ ξ) ^ n * c ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ n * ((R : ℝ) ^ ξ) ^ n := mul_comm _ _
      _ ≤ Real.exp (c * (R : ℝ) ^ ξ) * n.factorial := h2
      _ = n.factorial * Real.exp (c * (R : ℝ) ^ ξ) := mul_comm _ _
  have hT4 : (R : ℝ) ^ (1 / 100 : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ)) ≤ K₂ * q := by
    have h1 : (R : ℝ) ^ (1 / 100 : ℝ) ≤ R := by
      calc (R : ℝ) ^ (1 / 100 : ℝ) ≤ (R : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = R := Real.rpow_one _
    have h2 : (R : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ)) ≤ K₂ * (R : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hR0,
        ← pow_two]
      exact hkey
    calc (R : ℝ) ^ (1 / 100 : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ))
        ≤ (R : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ K₂ * (R : ℝ)⁻¹ := h2
      _ ≤ K₂ * q := mul_le_mul_of_nonneg_left ((inv_anti₀ hs0 hsR).trans hsinv) h0K₂.le
  -- the localization error
  have hT0 : Real.exp (-(c * s)) ≤ K₀ * q := by
    have h := Real.pow_div_factorial_le_exp (show 0 ≤ c * s by positivity) 2
    have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h2, div_le_iff₀ (by norm_num)] at h
    have h3 : c ^ 2 * s ≤ (c * s) ^ 2 := by
      have h4 := mul_nonneg (mul_nonneg (sq_nonneg c) hs0.le) (sub_nonneg.2 hs1)
      nlinarith
    have h5 : Real.exp (-(c * s)) ≤ K₀ * s⁻¹ := by
      rw [hK₀, Real.exp_neg, ← div_eq_mul_inv, div_div, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    exact h5.trans (mul_le_mul_of_nonneg_left hsinv h0K₀.le)
  have hsplit : leakageAt d C c ξ Cst p =
      C * (Real.exp (-(c * s)) + (R : ℝ) ^ (1 / 100 : ℝ) * s ^ (-(d : ℝ) / 2)
        + C * ((R : ℝ) ^ (1 / 100 : ℝ) * ((R : ℝ) ^ d * p ^ (2 * d)))
        + C * ((R : ℝ) ^ (1 / 100 : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ)))
        + (R : ℝ) ^ (1 / 100 : ℝ) * s⁻¹) := by
    rw [leakageAt, leakage, irregularity, ← hR, ← hsdef]
    ring
  have hsum : Real.exp (-(c * s)) + (R : ℝ) ^ (1 / 100 : ℝ) * s ^ (-(d : ℝ) / 2)
        + C * ((R : ℝ) ^ (1 / 100 : ℝ) * ((R : ℝ) ^ d * p ^ (2 * d)))
        + C * ((R : ℝ) ^ (1 / 100 : ℝ) * Real.exp (-(c * (R : ℝ) ^ ξ)))
        + (R : ℝ) ^ (1 / 100 : ℝ) * s⁻¹
      ≤ K₀ * q + K₁ * q + C * (K₁ ^ (d + 1) * q) + C * (K₂ * q) + K₁ * q :=
    add_le_add (add_le_add (add_le_add (add_le_add hT0 hT2) (mul_le_mul_of_nonneg_left hT3 hC.le))
      (mul_le_mul_of_nonneg_left hT4 hC.le)) hT1
  rw [hsplit]
  calc _ ≤ C * (K₀ * q + K₁ * q + C * (K₁ ^ (d + 1) * q) + C * (K₂ * q) + K₁ * q) :=
        mul_le_mul_of_nonneg_left hsum hC.le
    _ = C * (K₀ + 2 * K₁ + C * K₁ ^ (d + 1) + C * K₂) * p ^ (1089 / 1000 : ℝ) := by
        rw [← hq]
        ring

/-- (7.25) as it is used: the error is at most `p`, and the radius is large, for all small `p`. -/
theorem small_error {d : ℕ} (hd : 3 ≤ d) : SmallError d := by
  intro C c ξ Cst R₀ hC hc hξ hCst
  obtain ⟨K, hK, hbound⟩ := leakageAt_le hd hC hc hξ hCst
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  have hR₀ : (0 : ℝ) < (R₀ : ℝ) + 1 := by positivity
  refine ⟨min (min 1 (K⁻¹ ^ (1000 / 89 : ℝ))) (1 / ((R₀ : ℝ) + 1)),
    lt_min (lt_min one_pos (Real.rpow_pos_of_pos hKi _)) (one_div_pos.2 hR₀), ?_⟩
  intro p hp hple
  have h1 : p ≤ 1 := hple.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : p ≤ K⁻¹ ^ (1000 / 89 : ℝ) := hple.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : p ≤ 1 / ((R₀ : ℝ) + 1) := hple.trans (min_le_right _ _)
  constructor
  · have h4 : p ^ (89 / 1000 : ℝ) ≤ K⁻¹ := by
      calc p ^ (89 / 1000 : ℝ) ≤ (K⁻¹ ^ (1000 / 89 : ℝ)) ^ (89 / 1000 : ℝ) :=
            Real.rpow_le_rpow hp.le h2 (by norm_num)
        _ = K⁻¹ := by
            rw [← Real.rpow_mul hKi.le, show (1000 / 89 : ℝ) * (89 / 1000) = 1 by norm_num,
              Real.rpow_one]
    have h5 : p ^ (1089 / 1000 : ℝ) = p ^ (89 / 1000 : ℝ) * p := by
      rw [show (1089 / 1000 : ℝ) = 89 / 1000 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]
    calc leakageAt d C c ξ Cst p ≤ K * p ^ (1089 / 1000 : ℝ) := hbound p hp h1
      _ = (K * p ^ (89 / 1000 : ℝ)) * p := by rw [h5]; ring
      _ ≤ 1 * p := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          calc K * p ^ (89 / 1000 : ℝ) ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left h4 hK.le
            _ = 1 := mul_inv_cancel₀ hK.ne'
      _ = p := one_mul p
  · have h6 : (R₀ : ℝ) + 1 ≤ timeScale p := by
      have h7 : (R₀ : ℝ) + 1 ≤ p⁻¹ := by
        rw [le_inv_comm₀ hR₀ hp, ← one_div]
        exact h3
      calc (R₀ : ℝ) + 1 ≤ p⁻¹ := h7
        _ = p ^ (-1 : ℝ) := (Real.rpow_neg_one p).symm
        _ ≤ timeScale p := Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num)
    have h8 : Cst * timeScale p ≤ ballRadius Cst p := Nat.le_ceil _
    have h9 := mul_nonneg (sub_nonneg.2 hCst) (hR₀.le.trans h6)
    have h10 : (R₀ : ℝ) ≤ ballRadius Cst p := by linarith
    exact_mod_cast h10

end GroupApproximation.Stirring.Close
