import GroupApproximation.Growth.Exact.Masses
import GroupApproximation.Growth.Rings.Rising

/-!
# Ramps, and the exponential functions that cover them

`tier κ C` is `0` below `C - κ`, `1` above `C + κ`, and linear in between.  `tierAt κ C x` is this
function of the height at the site `x`; it is increasing and goes from `0` to `1` (`goes_tierAt`).

* `cover_tier`: a multiple of `cap d (C + κ)`, that is of `min (exp (2 d (u - C - κ))) 1`, minus the
  ramp is increasing.  The factor depends on `d * κ` only.
* `sinks_cap`: the increments of `cap d v` do not grow too fast (`Sinks`), if `d` is small.
* `tier_step`: `u / (2 κ)` minus the ramp is increasing as well.
* `tier_sub_le`: ramps of two heights `p` and `q` differ by at most a multiple of `|p - q|`, and not
  at all if both heights are below `C - κ`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Rings

variable {κ C d u v : ℝ}

/-! ### The ramp -/

/-- `0` below `C - κ`, `1` above `C + κ`, and linear in between. -/
noncomputable def tier (κ C u : ℝ) : ℝ :=
  (min (max u (C - κ)) (C + κ) - (C - κ)) / (2 * κ)

theorem two_mul_tier (hκ : 0 < κ) (C u : ℝ) :
    2 * κ * tier κ C u = min (max u (C - κ)) (C + κ) - (C - κ) := by
  have h : (2 * κ) ≠ 0 := by positivity
  unfold tier
  rw [mul_comm (2 * κ)]
  exact div_mul_cancel₀ _ h

theorem tier_cases (hκ : 0 < κ) (C u : ℝ) : (u ≤ C - κ ∧ 2 * κ * tier κ C u = 0) ∨
    (C - κ ≤ u ∧ u ≤ C + κ ∧ 2 * κ * tier κ C u = u - (C - κ)) ∨
      (C + κ ≤ u ∧ 2 * κ * tier κ C u = 2 * κ) := by
  rw [two_mul_tier hκ]
  rcases le_total u (C - κ) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [max_eq_right h, min_eq_left (by linarith), sub_self]
  · rcases le_total u (C + κ) with h1 | h1
    · refine Or.inr (Or.inl ⟨h, h1, ?_⟩)
      rw [max_eq_left h, min_eq_left h1]
    · refine Or.inr (Or.inr ⟨h1, ?_⟩)
      rw [max_eq_left h, min_eq_right h1]
      ring

theorem tier_zero (hκ : 0 < κ) (h : u ≤ C - κ) : tier κ C u = 0 := by
  unfold tier
  rw [max_eq_right h, min_eq_left (by linarith), sub_self, zero_div]

theorem tier_one (hκ : 0 < κ) (h : C + κ ≤ u) : tier κ C u = 1 := by
  have h1 : (2 * κ) ≠ 0 := by positivity
  have h2 : C + κ - (C - κ) = 2 * κ := by ring
  unfold tier
  rw [max_eq_left (by linarith), min_eq_right h, h2, div_self h1]

/-- The ramp is increasing, and it does not grow faster than `u / (2 κ)`. -/
theorem tier_step (hκ : 0 < κ) (C : ℝ) (h : u ≤ v) :
    tier κ C u ≤ tier κ C v ∧ 2 * κ * (tier κ C v - tier κ C u) ≤ v - u := by
  have h0 : 0 < 2 * κ := by positivity
  have h1 : 2 * κ * tier κ C u ≤ 2 * κ * tier κ C v ∧
      2 * κ * tier κ C v - 2 * κ * tier κ C u ≤ v - u := by
    rcases tier_cases hκ C u with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
      rcases tier_cases hκ C v with ⟨g1, e2⟩ | ⟨g1, g2, e2⟩ | ⟨g1, e2⟩ <;>
      rw [e1, e2] <;> constructor <;> linarith
  refine ⟨le_of_mul_le_mul_left h1.1 h0, ?_⟩
  rw [mul_sub]
  exact h1.2

theorem tier_nonneg (hκ : 0 < κ) (C u : ℝ) : 0 ≤ tier κ C u := by
  rw [← tier_zero (C := C) (u := min u (C - κ)) hκ (min_le_right _ _)]
  exact (tier_step hκ C (min_le_left _ _)).1

theorem tier_le_one (hκ : 0 < κ) (C u : ℝ) : tier κ C u ≤ 1 := by
  rw [← tier_one (C := C) (u := max u (C + κ)) hκ (le_max_right _ _)]
  exact (tier_step hκ C (le_max_left _ _)).1

/-- Upside down, a ramp is a ramp. -/
theorem one_sub_tier_neg (hκ : 0 < κ) (C u : ℝ) : 1 - tier κ C (-u) = tier κ (-C) u := by
  have h0 : (2 * κ) ≠ 0 := by positivity
  refine mul_left_cancel₀ h0 ?_
  rw [mul_sub, mul_one]
  rcases tier_cases hκ C (-u) with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
    rcases tier_cases hκ (-C) u with ⟨g1, e2⟩ | ⟨g1, g2, e2⟩ | ⟨g1, e2⟩ <;>
    rw [e1, e2] <;> linarith

/-! ### The exponential function that stops at one -/

theorem cap_pos (d v u : ℝ) : 0 < cap d v u :=
  Real.exp_pos _

theorem cap_one (h : v ≤ u) : cap d v u = 1 := by
  unfold cap
  rw [min_eq_right (sub_nonneg.2 h), mul_zero, Real.exp_zero]

theorem cap_exp (h : u ≤ v) : cap d v u = Real.exp (2 * d * (u - v)) := by
  unfold cap
  rw [min_eq_left (sub_nonpos.2 h)]

theorem cap_mono (hd : 0 ≤ d) (v : ℝ) {p q : ℝ} (h : p ≤ q) : cap d v p ≤ cap d v q :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_min_right _ (sub_le_sub_right h v))
    (mul_nonneg zero_le_two hd))

theorem cap_le_one (hd : 0 ≤ d) (v u : ℝ) : cap d v u ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hd)
    (min_le_right _ _))

theorem gentle_cap (hd : 0 ≤ d) (v : ℝ) : Gentle fun u : ℤ ↦ cap d v u := by
  refine ⟨1, 0, zero_le_one, le_rfl, fun u ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one, abs_of_pos (cap_pos _ _ _)]
  exact cap_le_one hd _ _

/-- The increments of `cap d v` do not grow too fast. -/
theorem sinks_cap {c : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : c * Real.exp (4 * d) ≤ 1 + c) (v : ℝ) :
    Sinks c fun u : ℤ ↦ cap d v u := by
  intro b
  have key : c * (cap d v ((b + 2 : ℤ) : ℝ) - cap d v (b : ℝ)) ≤
      (1 + c) * (cap d v (b : ℝ) - cap d v ((b - 2 : ℤ) : ℝ)) := by
    have c1 : ((b + 2 : ℤ) : ℝ) = (b : ℝ) + 2 := by push_cast; ring
    have c2 : ((b - 2 : ℤ) : ℝ) = (b : ℝ) - 2 := by push_cast; ring
    rw [c1, c2]
    rcases le_total v b with h | h
    · rw [cap_one h, cap_one (u := (b : ℝ) + 2) (by linarith), sub_self, mul_zero]
      exact mul_nonneg (by linarith) (sub_nonneg.2 (cap_le_one hd _ _))
    · obtain ⟨e, he⟩ : ∃ e, e = Real.exp (4 * d) := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p, p = cap d v ((b : ℝ) - 2) := ⟨_, rfl⟩
      have e1 : 1 ≤ e := by
        rw [he]
        exact Real.one_le_exp (by positivity)
      have p0 : 0 ≤ p := by
        rw [hp]
        exact (cap_pos _ _ _).le
      have h2 : cap d v (b : ℝ) = e * p := by
        rw [he, hp, cap_exp h, cap_exp (by linarith), ← Real.exp_add]
        congr 1
        ring
      have h3 : cap d v ((b : ℝ) + 2) ≤ e * cap d v (b : ℝ) := by
        rw [he, cap_exp h, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h4 := mul_le_mul_of_nonneg_left (min_le_left ((b : ℝ) + 2 - v) 0)
          (mul_nonneg zero_le_two hd)
        linarith
      rw [← he] at h1
      rw [← hp]
      have k1 := mul_le_mul_of_nonneg_left (sub_le_sub_right h3 (cap d v (b : ℝ))) hc
      have k2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.2 e1) p0)
      refine k1.trans ?_
      rw [h2]
      calc c * (e * (e * p) - e * p) = c * e * ((e - 1) * p) := by ring
        _ ≤ (1 + c) * ((e - 1) * p) := k2
        _ = (1 + c) * (e * p - p) := by ring
  exact key

/-! ### A multiple of the exponential function covers the ramp -/

theorem cap_gap (hd : 0 < d) {k k' : ℝ} (h1 : C - κ ≤ k) (h2 : k ≤ k')
    (h3 : k' ≤ C + κ) :
    2 * d * (k' - k) ≤ Real.exp (4 * d * κ) * (cap d (C + κ) k' - cap d (C + κ) k) := by
  rw [cap_exp h3, cap_exp (h2.trans h3)]
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * d * (k - (C + κ)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * d * (k' - k) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by
    rw [hr]
    exact mul_nonneg (by positivity) (sub_nonneg.2 h2)
  have e1 : 2 * d * (k' - (C + κ)) = y + r := by
    rw [hy, hr]
    ring
  have e2 : 1 ≤ Real.exp (4 * d * κ) * Real.exp y := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * d)
    rw [hy]
    linarith
  rw [e1, ← hy, ← hr, Real.exp_add]
  have h5 := Real.add_one_le_exp r
  calc r = 1 * r := (one_mul r).symm
    _ ≤ Real.exp (4 * d * κ) * Real.exp y * (Real.exp r - 1) :=
        mul_le_mul e2 (by linarith) r0 (zero_le_one.trans e2)
    _ = Real.exp (4 * d * κ) * (Real.exp y * Real.exp r - Real.exp y) := by ring

theorem cover_tier_step (hκ : 0 < κ) (hd : 0 < d) (C : ℝ) (h : u ≤ v) :
    4 * d * κ * (tier κ C v - tier κ C u) ≤
      Real.exp (4 * d * κ) * (cap d (C + κ) v - cap d (C + κ) u) := by
  have m1 := cap_mono hd.le (C + κ) h
  have E0 := (Real.exp_pos (4 * d * κ)).le
  have t1 := mul_le_mul_of_nonneg_left (tier_step hκ C h).1 (by positivity : 0 ≤ 2 * κ)
  have e : 4 * d * κ * (tier κ C v - tier κ C u) =
      2 * d * (2 * κ * tier κ C v - 2 * κ * tier κ C u) := by ring
  rw [e]
  rcases tier_cases hκ C v with ⟨g1, g2⟩ | g
  · rw [g2, tier_zero hκ (h.trans g1), mul_zero, sub_zero, mul_zero]
    exact mul_nonneg E0 (sub_nonneg.2 m1)
  · obtain ⟨k', e1, k1, k2, k3⟩ : ∃ k', 2 * κ * tier κ C v = k' - (C - κ) ∧ C - κ ≤ k' ∧
        k' ≤ C + κ ∧ cap d (C + κ) k' = cap d (C + κ) v := by
      rcases g with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      · exact ⟨v, g3, g1, g2, rfl⟩
      · exact ⟨C + κ, by rw [g2]; ring, by linarith, le_rfl, by rw [cap_one le_rfl, cap_one g1]⟩
    obtain ⟨k, e2, k4, k5⟩ : ∃ k, 2 * κ * tier κ C u = k - (C - κ) ∧ C - κ ≤ k ∧
        cap d (C + κ) u ≤ cap d (C + κ) k := by
      rcases tier_cases hκ C u with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
      · exact ⟨C - κ, by rw [g2, sub_self], le_rfl, cap_mono hd.le _ g1⟩
      · exact ⟨u, g3, g1, le_rfl⟩
      · refine ⟨C + κ, by rw [g2]; ring, by linarith, ?_⟩
        rw [cap_one (le_refl (C + κ))]
        exact cap_le_one hd.le _ _
    have h7 : k ≤ k' := by linarith
    have h8 := cap_gap hd k4 h7 k2
    have h9 := mul_le_mul_of_nonneg_left (sub_le_sub (le_of_eq k3) k5) E0
    have e3 : 2 * d * (2 * κ * tier κ C v - 2 * κ * tier κ C u) = 2 * d * (k' - k) := by
      rw [e1, e2]
      ring
    rw [e3]
    exact h8.trans h9

/-- The factor in `cover_tier`. -/
noncomputable def coverFactor (r : ℝ) : ℝ :=
  Real.exp (4 * r) / (4 * r)

theorem coverFactor_pos {r : ℝ} (hr : 0 < r) : 0 < coverFactor r :=
  div_pos (Real.exp_pos _) (by positivity)

/-- **A multiple of the exponential function covers the ramp.** -/
theorem cover_tier (hκ : 0 < κ) (hd : 0 < d) (C : ℝ) (h : u ≤ v) :
    tier κ C v - tier κ C u ≤
      coverFactor (d * κ) * (cap d (C + κ) v - cap d (C + κ) u) := by
  have h0 : 0 < 4 * (d * κ) := by positivity
  have h1 := cover_tier_step hκ hd C h
  have e : 4 * d * κ = 4 * (d * κ) := by ring
  rw [e] at h1
  unfold coverFactor
  rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
  exact h1

/-- The ramp itself is at most a multiple of the exponential function. -/
theorem tier_le_cap (hκ : 0 < κ) (hd : 0 ≤ d) (C u : ℝ) :
    tier κ C u ≤ Real.exp (4 * d * κ) * cap d (C + κ) u := by
  rcases le_total u (C - κ) with h | h
  · rw [tier_zero hκ h]
    exact (mul_pos (Real.exp_pos _) (cap_pos _ _ _)).le
  · refine (tier_le_one hκ C u).trans ?_
    unfold cap
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : -(2 * κ) ≤ min (u - (C + κ)) 0 := le_min (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * d)
    linarith

/-! ### Two heights -/

/-- Ramps of two heights `p` and `q`. -/
theorem tier_sub_le {μ : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d) (hμ : 0 < μ) (C p q : ℝ) :
    |tier κ C p - tier κ C q| ≤ Real.exp (2 * d * κ) / (2 * κ * μ) *
      (cap d C p * Real.exp ((2 * d + μ) * |q - p|)) := by
  have h2 : 0 < 2 * κ := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = |q - p| := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by
    rw [hr]
    exact abs_nonneg _
  have r1 := abs_le.1 (le_of_eq hr.symm)
  rw [← hr]
  by_cases h : p + r ≤ C - κ
  · rw [tier_zero hκ (by linarith), tier_zero hκ (by linarith [r1.2]), sub_self, abs_zero]
    exact (mul_pos (div_pos (Real.exp_pos _) (mul_pos h2 hμ))
      (mul_pos (cap_pos _ _ _) (Real.exp_pos _))).le
  · have h1 : 2 * κ * |tier κ C p - tier κ C q| ≤ r := by
      rcases le_total p q with h3 | h3
      · have h4 := tier_step hκ C h3
        rw [abs_sub_comm (tier κ C p), abs_of_nonneg (sub_nonneg.2 h4.1)]
        linarith [h4.2, r1.2]
      · have h4 := tier_step hκ C h3
        rw [abs_of_nonneg (sub_nonneg.2 h4.1)]
        linarith [h4.2, r1.1]
    have h5 : 1 ≤ Real.exp (2 * d * κ) * (cap d C p * Real.exp (2 * d * r)) := by
      unfold cap
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h6 : -(κ + r) ≤ min (p - C) 0 := le_min (by linarith) (by linarith)
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * d)
      linarith
    have h6 : μ * r ≤ Real.exp (μ * r) := by linarith [Real.add_one_le_exp (μ * r)]
    have h7 : Real.exp ((2 * d + μ) * r) = Real.exp (2 * d * r) * Real.exp (μ * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos h2 hμ), h7]
    calc |tier κ C p - tier κ C q| * (2 * κ * μ) = 2 * κ * |tier κ C p - tier κ C q| * μ := by ring
      _ ≤ r * μ := mul_le_mul_of_nonneg_right h1 hμ.le
      _ = 1 * (μ * r) := by ring
      _ ≤ Real.exp (2 * d * κ) * (cap d C p * Real.exp (2 * d * r)) * Real.exp (μ * r) :=
          mul_le_mul h5 h6 (mul_nonneg hμ.le r0) (zero_le_one.trans h5)
      _ = Real.exp (2 * d * κ) * (cap d C p * (Real.exp (2 * d * r) * Real.exp (μ * r))) := by ring

/-! ### The ramp of the height at a site -/

/-- The ramp as a function of the height at the site `x`. -/
noncomputable def tierAt (κ C : ℝ) (x : ℤ) (h : Front) : ℝ :=
  tier κ C (h x)

theorem goes_tierAt (hκ : 0 < κ) (C : ℝ) (x : ℤ) : Goes (tierAt κ C x) := by
  obtain ⟨D, hD⟩ := testRises {x} C κ
  refine ⟨D, hD _ ⟨fun h g hhg ↦ ?_, fun h ↦ tier_nonneg hκ _ _, fun h ↦ tier_le_one hκ _ _,
    fun h g hs ↦ ?_, fun h hs ↦ ?_, fun h hs ↦ ?_⟩⟩
  · exact (tier_step hκ C (Int.cast_le.2 (Front.le_iff.1 hhg x))).1
  · unfold tierAt
    rw [hs x (mem_singleton_self x)]
  · exact tier_one hκ (hs x (mem_singleton_self x))
  · exact tier_zero hκ (hs x (mem_singleton_self x))

/-! ### The slope of `tanh` -/

theorem tanh_sub_le {a b : ℝ} (h : b ≤ a) : Real.tanh a - Real.tanh b ≤ a - b := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y ↦ y - Real.sinh y / Real.cosh y)
      (1 - (Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s) / Real.cosh s ^ 2) s :=
    fun s ↦ (hasDerivAt_id' s).sub
      ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne')
  have h1 : Monotone fun y ↦ y - Real.sinh y / Real.cosh y := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
    rw [(hd s).deriv]
    have h2 := Real.cosh_sq s
    have h3 : Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 := by
      linarith [sq (Real.cosh s), sq (Real.sinh s)]
    rw [h3, sub_nonneg]
    exact div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh s)) (sq_nonneg _)
  have h4 : b - Real.sinh b / Real.cosh b ≤ a - Real.sinh a / Real.cosh a := h1 h
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  linarith

theorem tanh_mono {a b : ℝ} (h : b ≤ a) : Real.tanh b ≤ Real.tanh a := by
  have h1 : 0 ≤ Real.sinh (a - b) := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at h1
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos b) (Real.cosh_pos a)]
  linarith

end GroupApproximation.Growth.Exact
