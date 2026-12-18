import GroupApproximation.KExclusion.Apart.PlaceBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-!
# The place where two families meet is typical

`typicalMeeting`: if two families meet early (`EarlyMeeting`), have few contacts (`FewContacts`),
if prices are close to their means (`TypicalPrices`) and nearly best ways are short
(`NearlyShortWays`), then the place where two families meet first is typical (`TypicalMeeting`).

*The numbers.*  Let `x = log L` and `Q = κ * x`.  The box has the size `t`, about `C₀ * Q`.  In the
wide box no clock rings more than `M = J * (Q + 1)` times, where `J` is so large that this holds at
all `L ^ (2 * A + 2)` places and times that matter.  A given box is untypical with the probability
`C * exp (-(c * Q))`, a small power of `L`.  In `R = L ^ r` units of time ways don't go farther than
`Y * R`, where the power `r` is much smaller than `c * κ`.  The number of contacts is at most
`L ^ r * exp (b * h)` with `h` about `3 * M`.  Here `b` is chosen last, so small that this is a
much smaller power of `L` too.  So untypical boxes at a crossing have a small probability.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace GroupApproximation.KExclusion.Price

/-! ### Real numbers -/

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
    (hF : 0 ≤ F) (hs0 : 0 ≤ s) (hs : s ≤ (4 * Y + 3) * u) (hu0 : 0 ≤ u)
    (hu : u ≤ Real.exp (ν / 8 * x)) (hv0 : 0 ≤ v) (hv : v ≤ Real.exp (ν / 8 * x)) :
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

/-! ### The theorem -/

/-- A place rings at most a little more than its mean with probability at least one half. -/
theorem half_le_of_tail {g : ℝ} (h : ∀ (z : ℤ) (m n : ℕ) (s : ℝ),
    blockLaw.real {ω | s ≤ heard ω z m n} ≤ Real.exp (g * n - s)) (n k : ℕ) (z : ℤ) :
    1 / 2 ≤ blockLaw.real {ω | heard ω z k n ≤ g * n + 1} := by
  have h1 := h z k n (g * n + 1)
  have h2 : g * n - (g * n + 1) = -1 := by ring
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have g1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos g1
  rw [h2] at h1
  have h4 : (1 : ℝ) ≤ blockLaw.real {ω | heard ω z k n ≤ g * n + 1} +
      blockLaw.real {ω | g * n + 1 ≤ heard ω z k n} := by
    have g1 : blockLaw.real (Set.univ : Set Blocks) = 1 := probReal_univ
    exact g1.symm.le.trans ((measureReal_mono (fun ω _ ↦ le_total (heard ω z k n) (g * n + 1))
      (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  linarith

/-- **The place where two families meet is typical.** -/
theorem typicalMeeting {K : ℕ} {p : ℝ} (hp : 0 < p) (hpK : p < K) (hE : EarlyMeeting K p)
    (hF : FewContacts K p) (hT : TypicalPrices K p) (hS : NearlyShortWays K p) :
    TypicalMeeting K p := by
  have hK : (0 : ℝ) < K := hp.trans hpK
  have ha : 0 < (K : ℝ) - p := sub_pos.2 hpK
  have hX := ae_exchange ha hp
  have hW := ae_whole (a := (K : ℝ) - p) (b := p) (K := (K : ℤ))
    (by rw [sub_add_cancel, Int.cast_natCast]) ha hp
  obtain ⟨A, hA, hE⟩ := hE
  refine ⟨A, hA, fun ε κ δ C₀ η hε hκ hδ hC₀ hη ↦ ?_⟩
  obtain ⟨c, C, hc, hC, hbad⟩ := hT.typicalNear_compl_le (shape_speed K) ⟨hp.le, hpK.le⟩ hδ hC₀
  obtain ⟨g, hg, htail⟩ := exists_heard_tail
  obtain ⟨Y, hY, hstay⟩ := hS.stays_le hp hpK
  obtain ⟨d, hd⟩ : ∃ d, d = min ((K : ℝ) - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min ha hp
  have hcκ : 0 < c * κ := mul_pos hc hκ
  -- the constants
  obtain ⟨r, hr⟩ : ∃ r, r = min (min (ε / 2) (1 / 2)) (c * κ / 8) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (lt_min (half_pos hε) one_half_pos) (by linarith)
  have hr1 : r ≤ ε / 2 := hr.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / 2 := hr.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ c * κ / 8 := hr.le.trans (min_le_right _ _)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hgC : 0 ≤ g * C₀ := mul_nonneg hg hC₀.le
  have hAκ : 0 < (2 * (A : ℝ) + 3) / κ := div_pos (by linarith) hκ
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * (g * C₀) + (2 * (A : ℝ) + 3) / κ + 5 * g + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by linarith
  have hJg : 5 * g ≤ J := by linarith
  have hJκ : 0 < J * κ := mul_pos hJ0 hκ
  have hJ1 : J * κ = 2 * (g * C₀) * κ + (2 * (A : ℝ) + 3) + (5 * g + 1) * κ := by
    have g1 : (2 * (A : ℝ) + 3) / κ * κ = 2 * A + 3 := div_mul_cancel₀ _ hκ.ne'
    rw [hJ, add_mul, add_mul, add_mul, g1]
    ring
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = 3 * (J * κ) + 1 := ⟨_, rfl⟩
  have hB₀0 : 0 < B₀ := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = c * κ / 8 / B₀ := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (by linarith) hB₀0
  have hbB : b * B₀ = c * κ / 8 := by
    rw [hb]
    exact div_mul_cancel₀ _ hB₀0.ne'
  obtain ⟨F, h₁, hfew⟩ := hF A b r B₀ hb0 hr0
  obtain ⟨a, ha'⟩ : ∃ a : ℕ, a = ⌈((A + (A + 1) + 1 : ℕ) : ℝ) / r⌉₊ := ⟨_, rfl⟩
  have har : ((A + (A + 1) + 1 : ℕ) : ℝ) ≤ r * a := by
    rw [ha']
    exact (div_le_iff₀' hr0).1 (Nat.le_ceil _)
  obtain ⟨C₂, hC₂⟩ := hstay a
  obtain ⟨C₄, hC₄⟩ := hstay 1
  obtain ⟨G, hG⟩ : ∃ G, G = (4 * Y + 3) * (2 * C) * |F| := ⟨_, rfl⟩
  have hlog : Tendsto (fun L : ℕ ↦ Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hE (η / 2) (half_pos hη), hfew, eventually_ge_atTop 1,
    eventually_log_le (C₀ * κ) 2 hr0, eventually_log_le (2 * (C₀ * κ)) 5 one_pos,
    eventually_log_le 0 (Y + 2) one_pos, eventually_log_le 0 (4 * Y + 1) hr0,
    eventually_log_le ((J * κ + 2 * K * (C₀ * κ)) / d + C₀ * κ) ((J + 4 * K + 1) / d + 3) one_pos,
    hlog.eventually_ge_atTop (3 * J + 2), hlog.eventually_ge_atTop (h₁ / (J * κ)),
    eventually_log_le 0 ((6 * |C₂| + 6 + 2 * |C₄|) / (η / 4)) one_pos,
    eventually_log_le 0 (G / (η / 4)) (half_pos hcκ)] with L e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  intro l hlε hlL N hN
  have m1 := e0 l hlL N hN
  have m2 := e1 l hlL N hN
  rw [Real.rpow_one] at e4 e5 e7 e10
  rw [zero_mul, zero_add] at e5 e6 e10 e11
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log L := ⟨_, rfl⟩
  rw [← hx] at e3 e4 e7 e8 e9 m2 ⊢
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 e2
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact Real.log_nonneg hL1
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have hQ0 : 0 ≤ C₀ * (κ * x) := mul_nonneg hC₀.le hκx
  have hpow : ∀ s : ℝ, (L : ℝ) ^ s = Real.exp (x * s) := fun s ↦ by
    rw [hx]
    exact Real.rpow_def_of_pos hL0 s
  have hLr1 : 1 ≤ (L : ℝ) ^ r := Real.one_le_rpow hL1 hr0.le
  have hLrL : (L : ℝ) ^ r ≤ L := by
    have g1 := Real.rpow_le_rpow_of_exponent_le hL1 (show r ≤ 1 by linarith)
    rwa [Real.rpow_one] at g1
  have hLr2 : (L : ℝ) ^ r * (L : ℝ) ^ r ≤ (L : ℝ) ^ ε := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- the times and lengths
  obtain ⟨T, hT'⟩ : ∃ T : ℕ, T = L ^ A := ⟨_, rfl⟩
  have hTr : (T : ℝ) = (L : ℝ) ^ A := by rw [hT', Nat.cast_pow]
  have hLT : L ≤ T := by
    rw [hT']
    exact Nat.le_self_pow (by omega) L
  rw [← hT'] at m1 m2 hN ⊢
  have hT1 : 1 ≤ T := e2.trans hLT
  have hT1r : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT1
  have hLTr : (L : ℝ) ≤ T := Nat.cast_le.2 hLT
  have hlLr : (l : ℝ) ≤ L := Nat.cast_le.2 hlL
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈C₀ * (κ * x)⌉₊ + 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  have htQ : C₀ * (κ * x) ≤ t := by
    have g1 := Nat.le_ceil (C₀ * (κ * x))
    rw [ht]
    push_cast
    linarith
  have htQ' : (t : ℝ) ≤ C₀ * (κ * x) + 2 := by
    have g1 := (Nat.ceil_lt_add_one hQ0).le
    rw [ht]
    push_cast
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(L : ℝ) ^ r⌉₊ := ⟨_, rfl⟩
  have hR1 : (L : ℝ) ^ r ≤ R := by
    rw [hR]
    exact Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * (L : ℝ) ^ r := by
    have g1 := (Nat.ceil_lt_add_one (zero_le_one.trans hLr1)).le
    rw [hR]
    linarith
  have hRL : R ≤ L := by
    rw [hR]
    exact Nat.ceil_le.2 hLrL
  have hRLr : (R : ℝ) ≤ L := Nat.cast_le.2 hRL
  have htR : t ≤ R := by
    have g1 : (t : ℝ) ≤ R := by linarith
    exact Nat.cast_le.1 g1
  have h2t : ((2 * t + 1 : ℕ) : ℝ) ≤ 2 * (C₀ * κ) * x + 5 := by
    push_cast
    linarith
  have h2tL : 2 * t + 1 ≤ L := by
    have g1 : ((2 * t + 1 : ℕ) : ℝ) ≤ L := by linarith
    exact Nat.cast_le.1 g1
  have hRN : T + R ≤ N := by omega
  have htN : T + (2 * t + 1) ≤ N := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = J * (κ * x + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hJ0.le (by linarith)
  have hKt : 2 * (K : ℝ) * t ≤ 2 * K * (C₀ * (κ * x) + 2) :=
    mul_le_mul_of_nonneg_left htQ' (by linarith)
  have hKt0 : 0 ≤ 2 * (K : ℝ) * t := mul_nonneg (by linarith) (Nat.cast_nonneg t)
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌈(M + 2 * K * t + 1) / d⌉₊ + t := ⟨_, rfl⟩
  have hwd : M + 2 * K * t + 1 ≤ min ((K : ℝ) - p) p * (w - t) := by
    rw [← hd, hw]
    push_cast
    rw [add_sub_cancel_right]
    exact (div_le_iff₀' hd0).1 (Nat.le_ceil _)
  have hwL : (w : ℝ) ≤ L := by
    have g1 : M + 2 * K * t + 1 ≤ (J * κ + 2 * K * (C₀ * κ)) * x + (J + 4 * K + 1) := by
      rw [hM]
      linarith
    have g2 := div_le_div_of_nonneg_right g1 hd0.le
    have g3 := (Nat.ceil_lt_add_one (div_nonneg (by linarith) hd0.le :
      0 ≤ (M + 2 * K * t + 1) / d)).le
    have g4 : ((J * κ + 2 * K * (C₀ * κ)) * x + (J + 4 * K + 1)) / d =
        (J * κ + 2 * K * (C₀ * κ)) / d * x + (J + 4 * K + 1) / d := by ring
    rw [g4] at g2
    rw [hw]
    push_cast
    linarith
  obtain ⟨X, hX1⟩ : ∃ X : ℕ, X = L ^ (A + 1) := ⟨_, rfl⟩
  obtain ⟨X', hX1'⟩ : ∃ X' : ℕ, X' = L ^ (A + 2) := ⟨_, rfl⟩
  have hXr : (X : ℝ) = (L : ℝ) ^ (A + 1) := by rw [hX1, Nat.cast_pow]
  have hXr' : (X' : ℝ) = (L : ℝ) ^ (A + 2) := by rw [hX1', Nat.cast_pow]
  have hXT : (X : ℝ) = T * L := by rw [hXr, hTr, pow_succ]
  have hXX : (X' : ℝ) = X * L := by rw [hXr, hXr', ← pow_succ]
  have hLX : (L : ℝ) ≤ X := by
    rw [hXT]
    exact le_mul_of_one_le_left hL0.le hT1r
  have c1 : Y * T + l ≤ X := by
    have g1 : (T : ℝ) * (Y + 1) ≤ T * L :=
      mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hT1r)
    rw [hXT]
    linarith
  have c2 : (X : ℝ) + Y * R + w ≤ X' := by
    have g1 : (X : ℝ) * (Y + 2) ≤ X * L := mul_le_mul_of_nonneg_left e5 (hL0.le.trans hLX)
    have g2 : Y * R ≤ Y * X := mul_le_mul_of_nonneg_left (hRLr.trans hLX) hY.le
    rw [hXX]
    linarith
  have c3 : 2 * (Y * R) < l := by
    have g1 : Y * R ≤ Y * (2 * (L : ℝ) ^ r) := mul_le_mul_of_nonneg_left hR2 hY.le
    have g2 := mul_le_mul_of_nonneg_right e6 (zero_le_one.trans hLr1)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ⌈Y * R⌉₊ := ⟨_, rfl⟩
  have hYR0 : 0 ≤ Y * (R : ℝ) := mul_nonneg hY.le (Nat.cast_nonneg R)
  have hS1 : Y * R ≤ S := by
    rw [hS]
    exact Nat.le_ceil _
  have hS2 : (S : ℝ) ≤ Y * R + 1 := by
    rw [hS]
    exact (Nat.ceil_lt_add_one hYR0).le
  -- the rings
  have hgt : g * ((2 * t + 1 : ℕ) : ℝ) ≤ g * (2 * (C₀ * κ) * x + 5) :=
    mul_le_mul_of_nonneg_left h2t hg
  have hgt0 : 0 ≤ g * ((2 * t + 1 : ℕ) : ℝ) := mul_nonneg hg (Nat.cast_nonneg _)
  have hgM : g * ((2 * t + 1 : ℕ) : ℝ) + (2 * A + 3) * x ≤ M := by
    have g1 : J * κ * x = (2 * (g * C₀) * κ + (2 * (A : ℝ) + 3) + (5 * g + 1) * κ) * x := by
      rw [hJ1]
    have g2 : 0 ≤ (5 * g + 1) * (κ * x) := mul_nonneg (by linarith) hκx
    rw [hM]
    linarith
  have hAx : 0 ≤ (2 * (A : ℝ) + 3) * x := mul_nonneg (by linarith) hx0
  obtain ⟨h, hh⟩ : ∃ h, h = M + 1 + M + (g * ((2 * t + 1 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  have hhB : h ≤ B₀ * x := by
    have g1 : M = J * κ * x + J := by
      rw [hM]
      ring
    rw [hh, hB₀]
    linarith
  have hh1 : h₁ ≤ h := by
    have g1 : h₁ ≤ J * κ * x := (div_le_iff₀' hJκ).1 e9
    have g2 : M = J * κ * x + J := by
      rw [hM]
      ring
    rw [hh]
    linarith
  -- the errors
  have n2 : ∀ (k : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω k R (N - k - R) (Y * R) q} ≤
      |C₂| / (L : ℝ) ^ (A + (A + 1) + 1) := by
    intro k q
    have g1 : (L : ℝ) ^ (A + (A + 1) + 1) ≤ (R : ℝ) ^ a := by
      calc (L : ℝ) ^ (A + (A + 1) + 1) = (L : ℝ) ^ ((A + (A + 1) + 1 : ℕ) : ℝ) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (L : ℝ) ^ (r * a) := Real.rpow_le_rpow_of_exponent_le hL1 har
        _ = ((L : ℝ) ^ r) ^ a := by rw [Real.rpow_mul hL0.le, Real.rpow_natCast]
        _ ≤ (R : ℝ) ^ a := pow_le_pow_left₀ (zero_le_one.trans hLr1) hR1 a
    have g2 : (0 : ℝ) < (L : ℝ) ^ (A + (A + 1) + 1) := pow_pos hL0 _
    exact (hC₂ R (N - k - R) k q (ht1.trans htR)).trans
      ((div_le_div_of_nonneg_right (le_abs_self C₂) (g2.le.trans g1)).trans
        (div_le_div_of_nonneg_left (abs_nonneg C₂) g2 g1))
  have n3 : ∀ (k : ℕ) (u : ℤ), blockLaw.real {ω | M ≤ heard ω u k (2 * t + 1)} ≤
      1 / (L : ℝ) ^ (A + (A + 2) + 1) := by
    intro k u
    refine (htail u k (2 * t + 1) M).trans ?_
    have g1 : Real.exp (((A + (A + 2) + 1 : ℕ) : ℝ) * x) = (L : ℝ) ^ (A + (A + 2) + 1) := by
      rw [Real.exp_nat_mul, hx, Real.exp_log hL0]
    have g2 : ((A + (A + 2) + 1 : ℕ) : ℝ) = 2 * A + 3 := by
      push_cast
      ring
    rw [← g1, one_div, ← Real.exp_neg, g2]
    exact Real.exp_le_exp.2 (by linarith)
  have n4 : ∀ q : ℤ, blockLaw.real {ω | ¬ Stays K p ω 0 T (N - 0 - T) (Y * T) q} ≤
      |C₄| / L := by
    intro q
    have g1 := hC₄ T (N - 0 - T) 0 q hT1
    rw [pow_one] at g1
    exact g1.trans ((div_le_div_of_nonneg_right (le_abs_self C₄) (hL0.le.trans hLTr)).trans
      (div_le_div_of_nonneg_left (abs_nonneg C₄) hL0 hLTr))
  have hC0 : 0 ≤ C * Real.exp (-(c * (κ * x))) := mul_nonneg hC (Real.exp_pos _).le
  have hD0 : 0 ≤ |F| * (L : ℝ) ^ r * Real.exp (b * h) :=
    mul_nonneg (mul_nonneg (abs_nonneg F) (zero_le_one.trans hLr1)) (Real.exp_pos _).le
  have n5 := blockLaw_cross_untypical_le (l := l) (N := N) (S := S) hp hpK htN htQ hwd hM0 hC0 hD0
    (fun z s ↦ hbad (κ * x) hκx z s) (fun k z ↦ half_le_of_tail htail (2 * t + 1) k z) (by
      rw [← hh]
      refine (m2 h hh1 hhB).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self F)
        (zero_le_one.trans hLr1)) (Real.exp_pos _).le) hX
  have main := blockLaw_not_typical_meeting_le hp hpK hX hW ht1 htR hRN htN htQ hwd c1 c2 hS1 c3
    (div_nonneg (abs_nonneg C₂) (pow_pos hL0 _).le) (div_nonneg zero_le_one (pow_pos hL0 _).le)
    m1 n2 n3 n4 n5
  refine main.trans ?_
  -- their sum
  have f2 := pow_error_le hL1 (abs_nonneg C₂) A (A + 1)
  have f3 := pow_error_le hL1 zero_le_one A (A + 2)
  rw [← hTr, ← hXr] at f2
  rw [← hTr, ← hXr'] at f3
  have f5 : (2 * (S : ℝ) + 1) * (2 * (C * Real.exp (-(c * (κ * x))))) *
      (|F| * (L : ℝ) ^ r * Real.exp (b * h)) ≤ G * Real.exp (-(c * κ / 2 * x)) := by
    have g1 : c * (κ * x) = c * κ * x := (mul_assoc c κ x).symm
    rw [g1, hG]
    refine cross_error_le hx0 hcκ.le hY.le hC (abs_nonneg F) ?_ ?_ (zero_le_one.trans hLr1) ?_
      (Real.exp_pos _).le ?_
    · have g2 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
      linarith
    · have g2 : Y * R ≤ Y * (2 * (L : ℝ) ^ r) := mul_le_mul_of_nonneg_left hR2 hY.le
      linarith
    · rw [hpow, mul_comm x r]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr3 hx0)
    · refine Real.exp_le_exp.2 ?_
      have g2 := mul_le_mul_of_nonneg_left hhB hb0.le
      rw [← mul_assoc, hbB] at g2
      exact g2
  have f6 : (6 * |C₂| + 6 + 2 * |C₄|) / L ≤ η / 4 := by
    rw [div_le_iff₀ hL0]
    have g1 := (div_le_iff₀ (by linarith : 0 < η / 4)).1 e10
    linarith
  have f7 : G * Real.exp (-(c * κ / 2 * x)) ≤ η / 4 := by
    have g1 := (div_le_iff₀ (by linarith : 0 < η / 4)).1 e11
    have g2 := mul_le_mul_of_nonneg_right g1 (Real.exp_pos (-(c * κ / 2 * x))).le
    have g3 : (L : ℝ) ^ (c * κ / 2) * Real.exp (-(c * κ / 2 * x)) = 1 := by
      rw [hpow, ← Real.exp_add, mul_comm x, add_neg_cancel, Real.exp_zero]
    have g4 : (L : ℝ) ^ (c * κ / 2) * (η / 4) * Real.exp (-(c * κ / 2 * x)) = η / 4 := by
      rw [mul_right_comm, g3, one_mul]
    rwa [g4] at g2
  have f8 : 6 * |C₂| / L + 6 * 1 / L + 2 * (|C₄| / L) = (6 * |C₂| + 6 + 2 * |C₄|) / L := by ring
  linarith

end GroupApproximation.KExclusion.Price
