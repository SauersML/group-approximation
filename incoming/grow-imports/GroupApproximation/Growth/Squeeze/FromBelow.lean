import Mathlib.Analysis.Complex.ExponentialBounds
import GroupApproximation.Growth.Frame.Statement
import GroupApproximation.Growth.Frame.TailStatement
import GroupApproximation.Growth.Squeeze.Moment
import GroupApproximation.Growth.Squeeze.SizeBound
import GroupApproximation.Growth.Squeeze.Slopes

/-!
# The size of the fluctuations from below, if heights only rise

Let `θ = T ^ (-1 / 3)`, and let `Z` be the height at the origin at the time `T` minus `T / 2`.
Start with the slope `-tanh θ` on the left of the origin and `0` on its right.

1. By the exact exponential moment the mean of `W = exp (-θ * Z)` is `exp (T * (θ - tanh θ) / 2)`.
   This is at least `exp (1 / 12)`, so it exceeds `1` by a constant (`one_twelfth_le`).
2. The mean of `W ^ 2` is at most a constant.  This is the hypothesis `LowerTail`.  It is stated for
   the rates of equilibrium at the ends; here the left end rises faster, and this makes `W` smaller
   (`semi_left_le`).
3. So with a probability bounded from below `W` is at least the mean of `1` and `exp (1 / 12)`
   (`split_le`), and then `Z` is at most `-κ * T ^ (1 / 3)`.
4. In equilibrium the start is lower and the left end rises more slowly (`slope_le`).  So there this
   probability is at least as large.

`tasepFromBelow_of` is the statement `TasepFromBelow` of the frame.  The bound itself is known: it
follows from the limit law of P. L. Ferrari and H. Spohn, arXiv:math-ph/0504041, Theorem 1.2.  For
the passage time of the corner growth model in equilibrium, M. Balázs, E. Cator and T. Seppäläinen,
arXiv:math/0603306, Theorem 2.1, prove a lower bound of the same order for the variance, by
couplings.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Squeeze

open Corner Rings

/-! ### The function `tanh` -/

theorem cube_le {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ y * Real.cosh y - Real.sinh y - y ^ 3 / 3)
      (y * (Real.sinh y - y)) y := by
    intro y
    have h := (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).sub
      ((hasDerivAt_pow 3 y).div_const 3)
    refine HasDerivAt.congr_deriv h ?_
    change 1 * Real.cosh y + y * Real.sinh y - Real.cosh y - ((3 : ℕ) : ℝ) * y ^ 2 / 3 =
      y * (Real.sinh y - y)
    push_cast
    ring
  have mono : MonotoneOn (fun y ↦ y * Real.cosh y - Real.sinh y - y ^ 3 / 3) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hd y).deriv]
    exact mul_nonneg hy' (sub_nonneg.2 (Real.self_le_sinh_iff.2 hy'))
  have h : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 - 0 ^ 3 / 3 ≤
      x * Real.cosh x - Real.sinh x - x ^ 3 / 3 :=
    mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rw [Real.sinh_zero] at h
  linarith

theorem cosh_le_two {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : Real.cosh x ≤ 2 := by
  have h2 : Real.cosh x ≤ Real.exp (1 / 2) := by
    refine (Real.cosh_le_exp_half_sq x).trans (Real.exp_le_exp.2 ?_)
    have h3 := mul_le_mul h1 h1 hx zero_le_one
    linarith
  have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h4 := Real.exp_one_lt_three
  have h5 : Real.exp (1 / 2) ≤ 2 := by
    by_contra h6
    have h7 := mul_le_mul (not_le.1 h6).le (not_le.1 h6).le zero_le_two (Real.exp_pos _).le
    linarith
  exact h2.trans h5

theorem cube_le_sub_tanh {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : x ^ 3 / 6 ≤ x - Real.tanh x := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h2 := cube_le hx
  have h3 := mul_le_mul_of_nonneg_left (cosh_le_two hx h1) (pow_nonneg hx 3)
  have h4 : Real.tanh x ≤ x - x ^ 3 / 6 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hc]
    linarith
  linarith

/-- The exponent of the exact moment is at least `1 / 12`. -/
theorem one_twelfth_le {T θ : ℝ} (hT : 0 ≤ T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h : T * θ ^ 3 = 1) :
    1 / 12 ≤ T * (θ - Real.tanh θ) / 2 := by
  have h2 := mul_le_mul_of_nonneg_left (cube_le_sub_tanh h0 h1) hT
  linarith

/-! ### A probability from two moments -/

/-- For `W ≤ s` nothing is needed, and in general `W ≤ l * W ^ 2 + r` if `4 * l * r = 1`. -/
theorem split_le {W s l r i : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hr : 4 * l * r = 1)
    (h : i = 1 ∨ i = 0 ∧ W ≤ s) : W ≤ s + (l * W ^ 2 + r * i) := by
  rcases h with h | ⟨h, h'⟩
  · have h1 := mul_nonneg hl (sq_nonneg (W - 2 * r))
    have e : l * (W - 2 * r) ^ 2 = l * W ^ 2 - W + r := by linear_combination (r - W) * hr
    rw [h, mul_one]
    linarith
  · have h1 := mul_nonneg hl (sq_nonneg W)
    rw [h, mul_zero]
    linarith

variable {m L : ℕ} {a b p q k : ℝ}

/-- The mean of a combination of two functions and a constant. -/
theorem mean_combination {V F : Front → ℝ} (hV : (boxRule (L + 1) m a b p q k).Tame V)
    (hF : (boxRule (L + 1) m a b p q k).Tame F) (s l r t : ℝ) :
    cornerMean (L + 1) a b ((boxRule (L + 1) m a b p q k).semi t
      fun h ↦ s + (l * V h + r * F h)) =
        s + (l * cornerMean (L + 1) a b ((boxRule (L + 1) m a b p q k).semi t V) +
          r * cornerMean (L + 1) a b ((boxRule (L + 1) m a b p q k).semi t F)) := by
  have h1 := Variance.tame_mul_left hV l
  have h2 := Variance.tame_mul_left hF r
  have e : (boxRule (L + 1) m a b p q k).semi t (fun h ↦ s + (l * V h + r * F h)) = fun x ↦
      s + (l * (boxRule (L + 1) m a b p q k).semi t V x +
        r * (boxRule (L + 1) m a b p q k).semi t F x) := by
    funext x
    have h3 : (boxRule (L + 1) m a b p q k).semi t (fun h ↦ s + (l * V h + r * F h)) x =
        (boxRule (L + 1) m a b p q k).semi t (fun _ ↦ s) x +
          (boxRule (L + 1) m a b p q k).semi t (fun h ↦ l * V h + r * F h) x :=
      Variance.semi_add_fun (tame_const s) (Variance.tame_add h1 h2) t x
    have h4 : (boxRule (L + 1) m a b p q k).semi t (fun h ↦ l * V h + r * F h) x =
        (boxRule (L + 1) m a b p q k).semi t (fun h ↦ l * V h) x +
          (boxRule (L + 1) m a b p q k).semi t (fun h ↦ r * F h) x :=
      Variance.semi_add_fun h1 h2 t x
    rw [h3, h4, semi_const, Variance.semi_mul_left, Variance.semi_mul_left]
  rw [e, corner_add L a b (fun _ ↦ s), corner_const, corner_add, corner_mul_left, corner_mul_left]

/-! ### The lower bound -/

/-- The indicator that the height at the origin is at most `z`. -/
noncomputable def low (z : ℝ) (h : Front) : ℝ :=
  if ((h 0 : ℤ) : ℝ) ≤ z then 1 else 0

theorem low_mem (z : ℝ) (h : Front) : 0 ≤ low z h ∧ low z h ≤ 1 := by
  unfold low
  split_ifs <;> norm_num

/-- Exponential functions that decrease with the height at the origin. -/
theorem exp_antitone {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    Antitone fun h : Front ↦ Real.exp (-c * (((h 0 : ℤ) : ℝ) - d)) := by
  intro x y hxy
  have h1 : ((x 0 : ℤ) : ℝ) ≤ ((y 0 : ℤ) : ℝ) := by exact_mod_cast Front.le_iff.1 hxy 0
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  refine Real.exp_le_exp.2 ?_
  linarith

theorem abs_low_le (z : ℝ) (h : Front) : |low z h| ≤ 1 := by
  rw [abs_of_nonneg (low_mem z h).1]
  exact (low_mem z h).2

theorem low_antitone (z : ℝ) : Antitone (low z) := by
  intro x y hxy
  by_cases hy : ((y 0 : ℤ) : ℝ) ≤ z
  · have h1 : ((x 0 : ℤ) : ℝ) ≤ ((y 0 : ℤ) : ℝ) := by exact_mod_cast Front.le_iff.1 hxy 0
    rw [low, low, if_pos hy, if_pos (h1.trans hy)]
  · rw [low, if_neg hy]
    exact (low_mem z x).1

/-- The mean of `exp (-θ * Z)` is at least `exp (1 / 12)`. -/
theorem first_moment_le (hp : p = 1) {T θ : ℝ} (hT : 0 ≤ T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : T * θ ^ 3 = 1) : Real.exp (1 / 12) ≤
      cornerMean (L + 1) (-θ) 0 ((boxRule (L + 1) m (-θ) 0 p 0 0).semi T
        fun h ↦ Real.exp (-θ * (((h 0 : ℤ) : ℝ) - T / 2))) := by
  have h2 := exact_moment (N := L + 1) (m := m) (a := -θ) (b := 0) (p := p) (q := 0) (k := 0)
    (Nat.succ_pos L) (by linarith) le_rfl le_rfl hT
  have e : (boxRule (L + 1) m (-θ) 0 p 0 0).semi T
      (fun h ↦ Real.exp (-θ * (((h 0 : ℤ) : ℝ) - T / 2))) = fun x ↦ Real.exp (θ * T / 2) *
        (boxRule (L + 1) m (-θ) 0 p 0 0).semi T
          (fun h ↦ Real.exp ((-θ - 0) * ((h 0 : ℤ) : ℝ))) x := by
    funext x
    rw [← Variance.semi_mul_left]
    refine congrArg (fun f ↦ (boxRule (L + 1) m (-θ) 0 p 0 0).semi T f x) (funext fun h ↦ ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, corner_mul_left, h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((one_twelfth_le hT h0 h1 h).trans (le_of_eq ?_))
  rw [cornerRate, Real.tanh_neg, Real.tanh_zero, hp]
  ring

/-- **The lower bound for the process in which heights only rise**, from the bound for the lower
tail. -/
theorem tasepFromBelow_of (hT : LowerTail) : TasepFromBelow := by
  obtain ⟨K₀, hK₀⟩ := hT 2
  obtain ⟨K, hK1, hK0⟩ : ∃ K : ℝ, 1 ≤ K ∧ K₀ ≤ K := ⟨max 1 K₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.exp (1 / 12) - 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    have h := Real.one_lt_exp_iff.2 (by norm_num : (0 : ℝ) < 1 / 12)
    linarith
  have hKp : 0 < K := one_pos.trans_le hK1
  -- the inverses of `K` and of `d`
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ K * u = 1 := ⟨K⁻¹, inv_pos.2 hKp, mul_inv_cancel₀ hKp.ne'⟩
  obtain ⟨v, hv0, hv⟩ : ∃ v : ℝ, 0 < v ∧ d * v = 1 := ⟨d⁻¹, inv_pos.2 hd0, mul_inv_cancel₀ hd0.ne'⟩
  obtain ⟨κ, hκ, hκs⟩ : ∃ κ : ℝ, 0 < κ ∧ Real.exp κ = 1 + d / 2 :=
    ⟨Real.log (1 + d / 2), Real.log_pos (by linarith), Real.exp_log (by linarith)⟩
  refine ⟨κ * (d ^ 2 * u / 4), mul_pos hκ (by positivity), 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := hT
  have hT0 : 0 < T := one_pos.trans_le hT1
  obtain ⟨N₀, hN₀⟩ := hK₀ T hT1
  refine ⟨N₀ + 1, fun N hN m ↦ ?_⟩
  have hN1 : N₀ + 1 ≤ N := hN
  have h2 := hN₀ N (by omega) m
  rw [Real.rpow_neg hT0.le] at h2
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  -- the unit of height, and its inverse
  have hr1 : 1 ≤ T ^ (1 / 3 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hr3 : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    norm_num
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hr] at h2 hr1 hr3 ⊢
  have hr0 : 0 < r := one_pos.trans_le hr1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = r⁻¹ := ⟨_, rfl⟩
  rw [← hθ] at h2
  have hθr : θ * r = 1 := by rw [hθ, inv_mul_cancel₀ hr0.ne']
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact inv_pos.2 hr0
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact inv_le_one_of_one_le₀ hr1
  have hθ3 : T * θ ^ 3 = 1 := by
    rw [← hr3, ← mul_pow, mul_comm r θ, hθr, one_pow]
  -- steps up are less frequent for the slope `-tanh θ`
  have up : stepUp (-θ) ≤ stepUp 0 := by
    have h6 : 0 ≤ Real.tanh θ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 hθ0.le) (Real.cosh_pos θ).le
    rw [stepUp_eq, stepUp_eq, Real.tanh_neg, Real.tanh_zero]
    linarith
  -- the event that the height is at most `z`
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = T / 2 - κ * r := ⟨_, rfl⟩
  have tV := tame_exp (N := L + 1) (m := m) (a := -θ) (b := 0) (p := 1 + 0) (q := 0) (k := 0)
    (-(2 * θ)) (T / 2)
  have tW := tame_exp (N := L + 1) (m := m) (a := -θ) (b := 0) (p := 1 + 0) (q := 0) (k := 0)
    (-θ) (T / 2)
  have tF : (boxRule (L + 1) m (-θ) 0 (1 + 0) 0 0).Tame (low z) := tame_of_bounded (abs_low_le z)
  have tS : (boxRule (L + 1) m (-θ) 0 (1 + 0) 0 0).Tame fun h : Front ↦ 1 + d / 2 +
      (d * u / 4 * Real.exp (-(2 * θ) * (((h 0 : ℤ) : ℝ) - T / 2)) + K * v * low z h) :=
    Variance.tame_add (tame_const (1 + d / 2)) (Variance.tame_add
      (Variance.tame_mul_left tV (d * u / 4)) (Variance.tame_mul_left tF (K * v)))
  have hR : (boxRule (L + 1) m (-θ) 0 (1 + 0) 0 0).Nonneg :=
    boxRule_nonneg (by norm_num) le_rfl le_rfl
  have hR0 : (boxRule (L + 1) m 0 0 (1 + 0) 0 0).Nonneg :=
    boxRule_nonneg (by norm_num) le_rfl le_rfl
  have point : ∀ h : Front, Real.exp (-θ * (((h 0 : ℤ) : ℝ) - T / 2)) ≤ 1 + d / 2 +
      (d * u / 4 * Real.exp (-(2 * θ) * (((h 0 : ℤ) : ℝ) - T / 2)) + K * v * low z h) := by
    intro h
    have e : Real.exp (-(2 * θ) * (((h 0 : ℤ) : ℝ) - T / 2)) =
        Real.exp (-θ * (((h 0 : ℤ) : ℝ) - T / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    refine split_le (by linarith) (by positivity) (by linear_combination d * v * hu + hv) ?_
    by_cases h3 : ((h 0 : ℤ) : ℝ) ≤ z
    · exact Or.inl (if_pos h3)
    · refine Or.inr ⟨if_neg h3, ?_⟩
      have h4 := mul_lt_mul_of_pos_left (not_le.1 h3) hθ0
      have h5 : θ * z = θ * (T / 2) - κ := by
        rw [hz]
        linear_combination -κ * hθr
      have h6 : -θ * (((h 0 : ℤ) : ℝ) - T / 2) ≤ κ := by linarith
      rw [← hκs]
      exact Real.exp_le_exp.2 h6
  -- the two moments, and the probability `P` of the event for this start
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = cornerMean (L + 1) (-θ) 0
    ((boxRule (L + 1) m (-θ) 0 (1 + 0) 0 0).semi T
      fun h ↦ Real.exp (-(2 * θ) * (((h 0 : ℤ) : ℝ) - T / 2))) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = cornerMean (L + 1) (-θ) 0
    ((boxRule (L + 1) m (-θ) 0 (1 + 0) 0 0).semi T (low z)) := ⟨_, rfl⟩
  have h2' : V ≤ K := by
    have hθ2 : θ ≤ 2 * θ := by linarith
    have h3 := h2 (-θ) 0 (2 * θ) (by rwa [abs_neg, abs_of_pos hθ0])
      (by rw [abs_zero]; positivity) (by positivity) le_rfl
    have h4 := tame_exp (N := L + 1) (m := m) (a := 0) (b := 0) (p := 1 + 0) (q := 0) (k := 0)
      (-(2 * θ)) (T / 2)
    rw [hV]
    refine (corner_mono fun x hx ↦ ?_).trans (h3.trans hK0)
    exact semi_left_le (by omega) (by norm_num) up h4 (exp_antitone (by positivity) _) hT0.le hx
  have h3 : Real.exp (1 / 12) ≤ 1 + d / 2 + (d * u / 4 * V + K * v * P) := by
    refine (first_moment_le (m := m) (L := L) (p := 1 + 0) (add_zero 1) hT0.le hθ0.le hθ1
      hθ3).trans ?_
    rw [hV, hP]
    exact (corner_mono fun x _ ↦ semi_le_semi hR hT0.le tW tS point x).trans
      (le_of_eq (mean_combination tV tF (1 + d / 2) (d * u / 4) (K * v) T))
  have h4 : d ^ 2 * u / 4 ≤ P := by
    have h5 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ d * u / 4)
    have h6 : d * u / 4 * K = d / 4 := by linear_combination d / 4 * hu
    have h8 : d / 4 ≤ K * v * P := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ d * u)
    have h10 : d * u * (K * v * P) = P := by linear_combination d * v * P * hu + P * hv
    linarith
  -- the same event in equilibrium
  have h5 : P ≤ cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + 0) 0 0).semi T (low z)) := by
    rw [hP]
    exact slope_le (by norm_num) up (tame_of_bounded (abs_low_le z)) (low_antitone z) hT0.le
  -- the size of the fluctuations
  have hκr : 0 ≤ κ * r := (mul_pos hκ hr0).le
  have far : ∀ h : Front, κ * r * low z h ≤ |((h 0 : ℤ) : ℝ) - T / 2| := by
    intro h
    by_cases h7 : ((h 0 : ℤ) : ℝ) ≤ z
    · have e : low z h = 1 := if_pos h7
      rw [e, mul_one]
      refine le_trans ?_ (neg_le_abs _)
      linarith
    · have e : low z h = 0 := if_neg h7
      rw [e, mul_zero]
      exact abs_nonneg _
  have h6 : κ * r *
      cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + 0) 0 0).semi T (low z)) ≤
        boxSize (L + 1) (boxRule (L + 1) m 0 0 (1 + 0) 0 0) T := by
    rw [← corner_mul_left, boxSize]
    refine corner_mono fun x _ ↦ le_trans (le_of_eq
      (Variance.semi_mul_left (boxRule (L + 1) m 0 0 (1 + 0) 0 0) T (κ * r) (low z) x).symm) ?_
    exact semi_le_semi hR0 hT0.le (Variance.tame_mul_left (tame_of_bounded (abs_low_le z)) _)
      (tame_deviation (T / 2)) far x
  refine le_trans ?_ h6
  have h7 := mul_le_mul_of_nonneg_left (h4.trans h5) hκr
  linarith

end GroupApproximation.Growth.Squeeze
