/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-!
# The sizes in the proof that the meeting place is typical

Real numbers only.  `eventually_sizes` chooses, for all large `L`, the size `t` of the box, the time
`R`, the width `w`, the distance `S` and the bound `M` for the rings.  `error_sum_le` adds up the
probabilities of all that can go wrong.  Both are used in `typicalMeeting`.
-/

@[expose] public section

open Filter

namespace KExclusionFlux.KExclusion.Price

/-! ### Powers and logarithms -/

/-- Logarithms are smaller than powers. -/
theorem eventually_log_le (α β : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ L : ℕ in atTop, α * Real.log L + β ≤ (L : ℝ) ^ r := by
  have h1 : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 1, h1.eventually_ge_atTop (2 * (|α| + |β|) / r ^ 2),
    eventually_gt_atTop 0] with L h2 h3 h4
  have h5 : (0 : ℝ) < L := Nat.cast_pos.2 h4
  have h6 : 0 ≤ Real.log L := zero_le_one.trans h2
  rw [div_le_iff₀ (pow_pos hr 2)] at h3
  rw [Real.rpow_def_of_pos h5]
  have h7 := Real.quadratic_le_exp_of_nonneg (mul_nonneg h6 hr.le)
  have h8 := mul_le_mul_of_nonneg_left h3 h6
  have h9 := mul_le_mul_of_nonneg_right (le_abs_self α) h6
  have h10 : β ≤ |β| * Real.log L :=
    (le_abs_self β).trans (le_mul_of_one_le_right (abs_nonneg β) h2)
  have h11 := mul_nonneg h6 hr.le
  linarith

theorem div_le_abs_div {C b c : ℝ} (hb : 0 < b) (h : b ≤ c) : C / c ≤ |C| / b :=
  (div_le_div_of_nonneg_right (le_abs_self C) (hb.le.trans h)).trans
    (div_le_div_of_nonneg_left (abs_nonneg C) hb h)

theorem pow_le_pow_of_rpow_le {L R r : ℝ} {n a : ℕ} (hL : 1 ≤ L) (hR : L ^ r ≤ R)
    (h : (n : ℝ) ≤ r * a) : L ^ n ≤ R ^ a := by
  have hL0 : 0 < L := one_pos.trans_le hL
  calc L ^ n = L ^ (n : ℝ) := (Real.rpow_natCast L n).symm
    _ ≤ L ^ (r * a) := Real.rpow_le_rpow_of_exponent_le hL h
    _ = (L ^ r) ^ a := by rw [Real.rpow_mul hL0.le, Real.rpow_natCast]
    _ ≤ R ^ a := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le r) hR a

theorem exp_sub_le_one_div_pow {L u M : ℝ} {n : ℕ} (hL : 0 < L) (h : u + n * Real.log L ≤ M) :
    Real.exp (u - M) ≤ 1 / L ^ n := by
  have h1 : Real.exp (n * Real.log L) = L ^ n := by rw [Real.exp_nat_mul, Real.exp_log hL]
  rw [← h1, one_div, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by linarith)

/-! ### The choice of the sizes -/

theorem exists_width {K d J κ C₀ x L : ℝ} {t : ℕ} (hK : 0 ≤ K) (hd : 0 < d) (hJ : 0 ≤ J)
    (hκx : 0 ≤ κ * x) (ht : (t : ℝ) ≤ C₀ * (κ * x) + 2)
    (hL : ((J * κ + 2 * K * (C₀ * κ)) / d + C₀ * κ) * x + ((J + 4 * K + 1) / d + 3) ≤ L) :
    ∃ w : ℕ, J * (κ * x + 1) + 2 * K * t + 1 ≤ d * (w - t) ∧ (w : ℝ) ≤ L := by
  have h1 : 2 * K * (t : ℝ) ≤ 2 * K * (C₀ * (κ * x) + 2) :=
    mul_le_mul_of_nonneg_left ht (by linarith)
  have h2 : 0 ≤ 2 * K * (t : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg t)
  have h3 : 0 ≤ J * (κ * x + 1) := mul_nonneg hJ (by linarith)
  have h4 : 0 ≤ (J * (κ * x + 1) + 2 * K * t + 1) / d := div_nonneg (by linarith) hd.le
  refine ⟨⌈(J * (κ * x + 1) + 2 * K * t + 1) / d⌉₊ + t, ?_, ?_⟩
  · rw [Nat.cast_add, add_sub_cancel_right]
    exact (div_le_iff₀' hd).1 (Nat.le_ceil _)
  · have g1 : J * (κ * x + 1) + 2 * K * t + 1 ≤
        (J * κ + 2 * K * (C₀ * κ)) * x + (J + 4 * K + 1) := by linarith
    have g2 := div_le_div_of_nonneg_right g1 hd.le
    have g3 := (Nat.ceil_lt_add_one h4).le
    have g4 : ((J * κ + 2 * K * (C₀ * κ)) * x + (J + 4 * K + 1)) / d =
        (J * κ + 2 * K * (C₀ * κ)) / d * x + (J + 4 * K + 1) / d := by ring
    rw [g4] at g2
    rw [Nat.cast_add]
    linarith

/-- The bound `J * (κ * x + 1)` for the rings. -/
theorem sizes_rings_le {g C₀ κ J x h₁ : ℝ} {A t : ℕ} (hg : 0 ≤ g) (hκx : 0 ≤ κ * x) (hx : 0 ≤ x)
    (hJ : 0 < J) (hJg : 5 * g ≤ J) (hJκ : 2 * (g * C₀) * κ + (2 * A + 3) ≤ J * κ)
    (ht : (t : ℝ) ≤ C₀ * (κ * x) + 2) (hJx : 3 * J + 2 ≤ x) (hh : h₁ ≤ J * κ * x) :
    g * ((2 * t + 1 : ℕ) : ℝ) + (2 * A + 3) * x ≤ J * (κ * x + 1) ∧
      J * (κ * x + 1) + 1 + J * (κ * x + 1) + (g * ((2 * t + 1 : ℕ) : ℝ) + 1) ≤
        (3 * (J * κ) + 1) * x ∧
      h₁ ≤ J * (κ * x + 1) + 1 + J * (κ * x + 1) + (g * ((2 * t + 1 : ℕ) : ℝ) + 1) := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h1 : ((2 * t + 1 : ℕ) : ℝ) ≤ 2 * (C₀ * κ) * x + 5 := by
    push_cast
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hg
  have h3 : 0 ≤ g * ((2 * t + 1 : ℕ) : ℝ) := mul_nonneg hg (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right hJκ hx
  have h5 : 0 ≤ (2 * (A : ℝ) + 3) * x := mul_nonneg (by linarith) hx
  have h6 : 0 ≤ J * (κ * x) := mul_nonneg hJ.le hκx
  have h7 : g * ((2 * t + 1 : ℕ) : ℝ) + (2 * A + 3) * x ≤ J * (κ * x + 1) := by linarith
  exact ⟨h7, by linarith, by linarith⟩

/-- **The sizes.** -/
theorem eventually_sizes {K d J κ C₀ g Y r : ℝ} {A : ℕ} (hK : 0 ≤ K) (hd : 0 < d) (hC₀ : 0 < C₀)
    (hκ : 0 < κ) (hg : 0 ≤ g) (hY : 0 ≤ Y) (hr : 0 < r) (hr1 : r ≤ 1) (hJ : 0 < J)
    (hJg : 5 * g ≤ J) (hJκ : 2 * (g * C₀) * κ + (2 * A + 3) ≤ J * κ) (h₁ : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ (t R w S : ℕ) (M : ℝ),
      (1 ≤ t ∧ t ≤ R ∧ R ≤ L ∧ 2 * t + 1 ≤ L) ∧
      (C₀ * (κ * Real.log L) ≤ t ∧ 0 ≤ M ∧ M + 2 * K * t + 1 ≤ d * (w - t) ∧ (w : ℝ) ≤ L) ∧
      ((L : ℝ) ^ r ≤ R ∧ (R : ℝ) ≤ 2 * (L : ℝ) ^ r ∧ Y * R ≤ S ∧ (S : ℝ) ≤ Y * R + 1) ∧
      g * ((2 * t + 1 : ℕ) : ℝ) + (2 * A + 3) * Real.log L ≤ M ∧
      M + 1 + M + (g * ((2 * t + 1 : ℕ) : ℝ) + 1) ≤ (3 * (J * κ) + 1) * Real.log L ∧
      h₁ ≤ M + 1 + M + (g * ((2 * t + 1 : ℕ) : ℝ) + 1) := by
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJκ0 : 0 < J * κ := mul_pos hJ hκ
  filter_upwards [eventually_ge_atTop 1, eventually_log_le (C₀ * κ) 2 hr,
    eventually_log_le (2 * (C₀ * κ)) 5 one_pos,
    eventually_log_le ((J * κ + 2 * K * (C₀ * κ)) / d + C₀ * κ) ((J + 4 * K + 1) / d + 3) one_pos,
    hlog.eventually_ge_atTop (3 * J + 2), hlog.eventually_ge_atTop (h₁ / (J * κ))]
    with L e1 e2 e3 e4 e5 e6
  rw [Real.rpow_one] at e3 e4
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 e1
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log L := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact Real.log_nonneg hL1
  rw [← hx] at e2 e3 e4 e5 e6 ⊢
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have hLr1 : 1 ≤ (L : ℝ) ^ r := Real.one_le_rpow hL1 hr.le
  have hLrL : (L : ℝ) ^ r ≤ L := by
    have g1 := Real.rpow_le_rpow_of_exponent_le hL1 hr1
    rwa [Real.rpow_one] at g1
  -- the box
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈C₀ * (κ * x)⌉₊ + 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  have ht2 : C₀ * (κ * x) ≤ t := by
    have g1 := Nat.le_ceil (C₀ * (κ * x))
    rw [ht]
    push_cast
    linarith
  have ht3 : (t : ℝ) ≤ C₀ * (κ * x) + 2 := by
    have g1 := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le hκx)).le
    rw [ht]
    push_cast
    linarith
  have ht4 : 2 * t + 1 ≤ L := by
    have g1 : ((2 * t + 1 : ℕ) : ℝ) ≤ L := by
      push_cast
      linarith
    exact Nat.cast_le.1 g1
  -- the time
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(L : ℝ) ^ r⌉₊ := ⟨_, rfl⟩
  have hR1 : (L : ℝ) ^ r ≤ R := by
    rw [hR]
    exact Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * (L : ℝ) ^ r := by
    have g1 := (Nat.ceil_lt_add_one (zero_le_one.trans hLr1)).le
    rw [hR]
    linarith
  have hR3 : R ≤ L := by
    rw [hR]
    exact Nat.ceil_le.2 hLrL
  have hR4 : t ≤ R := by
    have g1 : (t : ℝ) ≤ R := by linarith
    exact Nat.cast_le.1 g1
  obtain ⟨w, hw1, hw2⟩ := exists_width hK hd hJ.le hκx ht3 e4
  obtain ⟨m1, m2, m3⟩ := sizes_rings_le hg hκx hx0 hJ hJg hJκ ht3 e5 ((div_le_iff₀' hJκ0).1 e6)
  exact ⟨t, R, w, ⌈Y * R⌉₊, J * (κ * x + 1), ⟨ht1, hR4, hR3, ht4⟩,
    ⟨ht2, mul_nonneg hJ.le (by linarith), hw1, hw2⟩, ⟨hR1, hR2, Nat.le_ceil _,
      (Nat.ceil_lt_add_one (mul_nonneg hY (Nat.cast_nonneg R))).le⟩, m1, m2, m3⟩

theorem far_places_le {L T R l w Y X X' : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y) (hT : L ≤ T) (hR : R ≤ L)
    (hl : l ≤ L) (hw : w ≤ L) (hYL : Y + 2 ≤ L) (hX : X = T * L) (hX' : X' = X * L) :
    Y * T + l ≤ X ∧ X + Y * R + w ≤ X' := by
  have h1 : T * (Y + 2) ≤ T * L := mul_le_mul_of_nonneg_left hYL (by linarith)
  have h2 : L ≤ X := by
    rw [hX]
    exact le_mul_of_one_le_left (zero_le_one.trans hL) (hL.trans hT)
  have h3 : X * (Y + 2) ≤ X * L := mul_le_mul_of_nonneg_left hYL (by linarith)
  have h4 : Y * R ≤ Y * X := mul_le_mul_of_nonneg_left (hR.trans h2) hY
  constructor
  · rw [hX]
    linarith
  · rw [hX']
    linarith

theorem two_mul_lt_of_le {Y R u v l : ℝ} (hY : 0 ≤ Y) (hR : R ≤ 2 * u) (hu : 1 ≤ u)
    (hYu : 4 * Y + 1 ≤ u) (huv : u * u ≤ v) (hv : v ≤ l) : 2 * (Y * R) < l := by
  have h1 : Y * R ≤ Y * (2 * u) := mul_le_mul_of_nonneg_left hR hY
  have h2 := mul_le_mul_of_nonneg_right hYu (zero_le_one.trans hu)
  linarith

/-! ### The sum of the errors -/

theorem pow_error_le {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (n m : ℕ) :
    (L ^ n + 1) * (2 * L ^ m + 1) * (D / L ^ (n + m + 1)) ≤ 6 * D / L := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have h1 : 1 ≤ L ^ n := one_le_pow₀ hL
  have h2 : 1 ≤ L ^ m := one_le_pow₀ hL
  have h3 : (L ^ n + 1) * (2 * L ^ m + 1) ≤ 2 * L ^ n * (3 * L ^ m) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 : 0 ≤ D / L ^ (n + m + 1) := div_nonneg hD (pow_pos hL0 _).le
  refine (mul_le_mul_of_nonneg_right h3 h4).trans (le_of_eq ?_)
  rw [pow_add, pow_add, pow_one, ← mul_div_assoc, div_eq_div_iff
    (mul_pos (mul_pos (pow_pos hL0 n) (pow_pos hL0 m)) hL0).ne' hL0.ne']
  ring

theorem cross_error_le {x ν Y C F u v s : ℝ} (hx : 0 ≤ x) (hν : 0 ≤ ν) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hF : 0 ≤ F) (hs : s ≤ (4 * Y + 3) * u) (hu0 : 0 ≤ u) (hu : u ≤ Real.exp (ν / 8 * x))
    (hv0 : 0 ≤ v) (hv : v ≤ Real.exp (ν / 8 * x)) :
    s * (2 * (C * Real.exp (-(ν * x)))) * (F * u * v) ≤
      (4 * Y + 3) * (2 * C) * F * Real.exp (-(ν / 2 * x)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (ν / 8 * x) := ⟨_, rfl⟩
  rw [← hE] at hu hv
  have hE0 : 0 ≤ E := hu0.trans hu
  have h1 : 0 ≤ 4 * Y + 3 := by linarith
  have h2 : 0 ≤ 2 * (C * Real.exp (-(ν * x))) :=
    mul_nonneg zero_le_two (mul_nonneg hC (Real.exp_pos _).le)
  have h3 : s ≤ (4 * Y + 3) * E := hs.trans (mul_le_mul_of_nonneg_left hu h1)
  have h4 : F * u * v ≤ F * E * E :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu hF) hv hv0 (mul_nonneg hF hE0)
  have h5 : E * E * E * Real.exp (-(ν * x)) ≤ Real.exp (-(ν / 2 * x)) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have g1 := mul_nonneg hν hx
    linarith
  have h6 : 0 ≤ (4 * Y + 3) * (2 * C) * F :=
    mul_nonneg (mul_nonneg h1 (mul_nonneg zero_le_two hC)) hF
  calc s * (2 * (C * Real.exp (-(ν * x)))) * (F * u * v) ≤
        (4 * Y + 3) * E * (2 * (C * Real.exp (-(ν * x)))) * (F * E * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 h2) h4
          (mul_nonneg (mul_nonneg hF hu0) hv0) (mul_nonneg (mul_nonneg h1 hE0) h2)
    _ = (4 * Y + 3) * (2 * C) * F * (E * E * E * Real.exp (-(ν * x))) := by ring
    _ ≤ (4 * Y + 3) * (2 * C) * F * Real.exp (-(ν / 2 * x)) := mul_le_mul_of_nonneg_left h5 h6

/-- **All errors together are small.** -/
theorem error_sum_le {A : ℕ} {L T X X' R S c κ r Y C C₂ C₄ F G b B₀ h η : ℝ} (hL : 1 ≤ L)
    (hT : T = L ^ A) (hX : X = L ^ (A + 1)) (hX' : X' = L ^ (A + 2)) (hcκ : 0 < c * κ)
    (hY : 0 ≤ Y) (hC : 0 ≤ C) (hη : 0 < η) (hr : r ≤ c * κ / 8) (hr0 : 0 ≤ r)
    (hR : R ≤ 2 * L ^ r) (hS : S ≤ Y * R + 1) (hb : 0 ≤ b) (hh : h ≤ B₀ * Real.log L)
    (hbB : b * B₀ = c * κ / 8) (hG : G = (4 * Y + 3) * (2 * C) * |F|)
    (e1 : (6 * |C₂| + 6 + 2 * |C₄|) / (η / 4) ≤ L) (e2 : G / (η / 4) ≤ L ^ (c * κ / 2)) :
    η / 2 + (T + 1) * (2 * X + 1) * (|C₂| / L ^ (A + (A + 1) + 1)) +
      (T + 1) * (2 * X' + 1) * (1 / L ^ (A + (A + 2) + 1)) + 2 * (|C₄| / L) +
        (2 * S + 1) * (2 * (C * Real.exp (-(c * (κ * Real.log L))))) *
          (|F| * L ^ r * Real.exp (b * h)) ≤ η := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hx0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLr1 : 1 ≤ L ^ r := Real.one_le_rpow hL hr0
  have hη4 : 0 < η / 4 := by linarith
  have f2 := pow_error_le hL (abs_nonneg C₂) A (A + 1)
  have f3 := pow_error_le hL zero_le_one A (A + 2)
  rw [← hT, ← hX] at f2
  rw [← hT, ← hX'] at f3
  have f5 : (2 * S + 1) * (2 * (C * Real.exp (-(c * (κ * Real.log L))))) *
      (|F| * L ^ r * Real.exp (b * h)) ≤ G * Real.exp (-(c * κ / 2 * Real.log L)) := by
    rw [← mul_assoc c κ, hG]
    refine cross_error_le hx0 hcκ.le hY hC (abs_nonneg F) ?_ (zero_le_one.trans hLr1) ?_
      (Real.exp_pos _).le ?_
    · have g2 : Y * R ≤ Y * (2 * L ^ r) := mul_le_mul_of_nonneg_left hR hY
      linarith
    · rw [Real.rpow_def_of_pos hL0, mul_comm (Real.log L) r]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr hx0)
    · refine Real.exp_le_exp.2 ?_
      have g2 := mul_le_mul_of_nonneg_left hh hb
      rw [← mul_assoc, hbB] at g2
      exact g2
  have f6 : (6 * |C₂| + 6 + 2 * |C₄|) / L ≤ η / 4 := by
    rw [div_le_iff₀ hL0]
    have g1 := (div_le_iff₀ hη4).1 e1
    linarith
  have f7 : G * Real.exp (-(c * κ / 2 * Real.log L)) ≤ η / 4 := by
    have g1 := (div_le_iff₀ hη4).1 e2
    have g2 := mul_le_mul_of_nonneg_right g1 (Real.exp_pos (-(c * κ / 2 * Real.log L))).le
    have g3 : L ^ (c * κ / 2) * Real.exp (-(c * κ / 2 * Real.log L)) = 1 := by
      rw [Real.rpow_def_of_pos hL0, ← Real.exp_add, mul_comm (Real.log L), add_neg_cancel,
        Real.exp_zero]
    have g4 : L ^ (c * κ / 2) * (η / 4) * Real.exp (-(c * κ / 2 * Real.log L)) = η / 4 := by
      rw [mul_right_comm, g3, one_mul]
    rwa [g4] at g2
  have f8 : 6 * |C₂| / L + 6 * 1 / L + 2 * (|C₄| / L) = (6 * |C₂| + 6 + 2 * |C₄|) / L := by ring
  refine (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (η / 2)) f2) f3)
    (le_refl (2 * (|C₄| / L)))) (f5.trans f7)).trans ?_
  linarith

end KExclusionFlux.KExclusion.Price
