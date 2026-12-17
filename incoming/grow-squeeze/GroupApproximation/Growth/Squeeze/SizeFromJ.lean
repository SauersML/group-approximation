import GroupApproximation.Growth.Squeeze.MeanHeight

/-!
# The size of the fluctuations is a value of `J`

For the two indicators `h_0(0) ≥ 0` and `h_T(0) ≥ T / 2` the quantity `J` is a sum over all starts.
Sort the starts by the front seen from the site `0`: what remains is a sum over the height `2 * u`
at the beginning, and it counts, with the sign minus, the `u ≥ 0` with `2 * u + z < 0`, where `z`
is the centred change of the height (`tsum_between`).  This number is `(|z| - z) / 4` up to `1`, and
the mean of `z` is `0` (`mean_height`).  So `J` is minus a quarter of the mean of `|z|`, up to `1`.

`sizeFromJ` proves the statement `SizeFromJ` of the frame.
-/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth.Squeeze

/-! ### The number of starts in between -/

/-- The number of integers `u ≥ 0` with `2 * u + (h 0 - T / 2) < 0`. -/
noncomputable def between (T : ℝ) (h : Front) : ℝ :=
  (⌈-((h 0 : ℝ) - T / 2) / 2⌉₊ : ℝ)

theorem ceil_low (z : ℝ) : (|z| - z) / 4 ≤ (⌈-z / 2⌉₊ : ℝ) := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, sub_self, zero_div]
    exact Nat.cast_nonneg _
  · rw [abs_of_nonpos h]
    have h1 := Nat.le_ceil (-z / 2)
    linarith

theorem ceil_high (z : ℝ) : (⌈-z / 2⌉₊ : ℝ) ≤ (|z| - z) / 4 + 1 := by
  rcases le_total 0 z with h | h
  · rw [Nat.ceil_eq_zero.2 (by linarith : -z / 2 ≤ 0), abs_of_nonneg h, sub_self]
    norm_num
  · rw [abs_of_nonpos h]
    have h1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ -z / 2)).le
    linarith

/-- The sum over all even starts `2 * u` for the two indicators. -/
theorem tsum_between (z : ℝ) :
    ∑' u : ℤ, ENNReal.ofReal
        ((if 0 ≤ u then (1 : ℝ) else 0) - if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then 1 else 0) =
      ENNReal.ofReal (⌈-z / 2⌉₊ : ℝ) := by
  have h1 : ∀ u : ℤ, u ∉ Finset.Ico (0 : ℤ) ⌈-z / 2⌉ → ENNReal.ofReal
      ((if 0 ≤ u then (1 : ℝ) else 0) - if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then 1 else 0) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ u
    · have h2 : ⌈-z / 2⌉ ≤ u := by
        by_contra h2
        exact hu (Finset.mem_Ico.2 ⟨h0, not_le.1 h2⟩)
      have h3 := Int.ceil_le.1 h2
      have h4 : 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z := ⟨h0, by linarith⟩
      rw [if_pos h0, if_pos h4, sub_self, ENNReal.ofReal_zero]
    · have h5 : ¬(0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z) := fun h ↦ h0 h.1
      rw [if_neg h0, if_neg h5, sub_self, ENNReal.ofReal_zero]
  have h2 : ∀ u ∈ Finset.Ico (0 : ℤ) ⌈-z / 2⌉, ENNReal.ofReal
      ((if 0 ≤ u then (1 : ℝ) else 0) - if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then 1 else 0) = 1 := by
    intro u hu
    obtain ⟨h0, h3⟩ := Finset.mem_Ico.1 hu
    have h4 := Int.lt_ceil.1 h3
    have h5 : ¬(0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z) := fun h ↦ by linarith [h.2]
    rw [if_pos h0, if_neg h5, sub_zero, ENNReal.ofReal_one]
  rw [tsum_eq_sum h1, Finset.sum_congr rfl h2, Finset.sum_const, Int.card_Ico, sub_zero,
    Int.ceil_toNat, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]

/-! ### The two indicators -/

theorem above_zero (h : Front) : above 0 h = isUp h := by
  rw [above, isUp]
  by_cases h0 : 0 ≤ h 0
  · have h1 : (0 : ℝ) ≤ (h 0 : ℝ) := by exact_mod_cast h0
    rw [if_pos h0, if_pos h1]
  · have h1 : ¬ (0 : ℝ) ≤ (h 0 : ℝ) := by exact_mod_cast h0
    rw [if_neg h0, if_neg h1]

theorem above_mem (z : ℝ) (h : Front) : 0 ≤ above z h ∧ above z h ≤ 1 := by
  rw [above]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem value_nonneg (h : Front) {s : ℝ} (hs : s ≤ 1) : 0 ≤ isUp h - above 0 h * s := by
  have h1 := (above_mem 0 h).1
  rw [above_zero] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left hs h1
  linarith

/-- The two indicators after all heights have been raised by `2 * u`. -/
theorem value_lift (T : ℝ) {x : Front} (hx : x 0 = 0) (y : Front) (u : ℤ) :
    isUp ((raise ^ u) x) - above 0 ((raise ^ u) x) * above (T / 2) ((raise ^ u) y) =
      (if 0 ≤ u then (1 : ℝ) else 0) -
        if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + ((y 0 : ℝ) - T / 2) then 1 else 0 := by
  have h0 : ∀ g : Front, ((raise ^ u) g) 0 = g 0 + 2 * u :=
    Energy.height_zpow (up := raise) (h := fun h : Front ↦ h 0) (fun h ↦ raise_apply h 0) u
  have h1 : ((raise ^ u) x) 0 = 2 * u := by
    rw [h0, hx, zero_add]
  have h2 : ((((raise ^ u) y) 0 : ℤ) : ℝ) = (y 0 : ℝ) + 2 * (u : ℝ) := by
    rw [h0, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [above_zero, isUp, above, h1, h2]
  by_cases hu : 0 ≤ u
  · have h3 : 0 ≤ 2 * u := by omega
    rw [if_pos h3, if_pos hu, one_mul]
    by_cases hz : T / 2 ≤ (y 0 : ℝ) + 2 * (u : ℝ)
    · have h4 : 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + ((y 0 : ℝ) - T / 2) := ⟨hu, by linarith⟩
      rw [if_pos hz, if_pos h4]
    · have h4 : ¬ (0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + ((y 0 : ℝ) - T / 2)) := fun e ↦
        hz (by linarith [e.2])
      rw [if_neg hz, if_neg h4]
  · have h3 : ¬ 0 ≤ 2 * u := by omega
    have h4 : ¬ (0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + ((y 0 : ℝ) - T / 2)) := fun e ↦ hu e.1
    rw [if_neg h3, if_neg hu, if_neg h4, zero_mul]

/-! ### The sum over all starts -/

section Sum

variable {I : Type*} [Fintype I] {R : Rings Front I} {N : ℕ}

/-- **The sum over all starts is a mean over the starts with height `0` at the site `0`.** -/
theorem tsum_value (hR : R.Nonneg)
    (hL : Energy.Lifts R (boxWeight N 0 0) (fun (x : ℤ) (h : Front) ↦ h x) raise 0) {T : ℝ}
    (hT : 0 ≤ T) :
    ∑' x : Front, ENNReal.ofReal
        (boxWeight N 0 0 x * (isUp x - above 0 x * R.semi T (above (T / 2)) x)) =
      Energy.pathMean R (boxWeight N 0 0) (fun h : Front ↦ h 0) T fun _ y ↦ between T y := by
  have hμ := Front.boxWeight_nonneg N 0 0
  have hG : R.Tame (above (T / 2)) := Rings.tame_of_bounded (M := 1) fun y ↦
    abs_le.2 ⟨by linarith [(above_mem (T / 2) y).1], (above_mem (T / 2) y).2⟩
  have h1 : ∀ x : Front, ENNReal.ofReal
      (boxWeight N 0 0 x * (isUp x - above 0 x * R.semi T (above (T / 2)) x)) =
      ∑' l : List I, ENNReal.ofReal (boxWeight N 0 0 x * R.weight T l *
        (isUp x - above 0 x * above (T / 2) (R.run x l))) := by
    intro x
    have s0 : HasSum (fun l ↦ R.weight T l * isUp x -
        above 0 x * (R.weight T l * above (T / 2) (R.run x l)))
        (1 * isUp x - above 0 x * R.semi T (above (T / 2)) x) :=
      ((Rings.hasSum_weight R T).mul_right (isUp x)).sub
        ((hG.summable T x).hasSum.mul_left (above 0 x))
    have s1 := s0.mul_left (boxWeight N 0 0 x)
    have e : ∀ l, boxWeight N 0 0 x * (R.weight T l * isUp x -
        above 0 x * (R.weight T l * above (T / 2) (R.run x l))) =
        boxWeight N 0 0 x * R.weight T l * (isUp x - above 0 x * above (T / 2) (R.run x l)) :=
      fun l ↦ by ring
    have h2 : ∀ l, 0 ≤ boxWeight N 0 0 x * (R.weight T l * isUp x -
        above 0 x * (R.weight T l * above (T / 2) (R.run x l))) := fun l ↦ by
      rw [e]
      exact mul_nonneg (mul_nonneg (hμ x) (Rings.weight_nonneg hR hT l))
        (value_nonneg x (above_mem _ _).2)
    rw [one_mul] at s1
    rw [← s1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h2 s1.summable]
    exact tsum_congr fun l ↦ by rw [e]
  rw [tsum_congr h1, ENNReal.tsum_comm, Energy.pathMean]
  refine tsum_congr fun l ↦ ?_
  rw [Energy.tsum_unfold (h := fun h : Front ↦ h 0) (hL.height 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x 0 = 0 ∨ x 0 = 1
  · simp only [if_pos hx]
    have h2 : 0 ≤ boxWeight N 0 0 x * R.weight T l :=
      mul_nonneg (hμ x) (Rings.weight_nonneg hR hT l)
    have e : ∀ u : ℤ, ENNReal.ofReal (boxWeight N 0 0 ((raise ^ u) x) * R.weight T l *
        (isUp ((raise ^ u) x) -
          above 0 ((raise ^ u) x) * above (T / 2) (R.run ((raise ^ u) x) l))) =
        ENNReal.ofReal (boxWeight N 0 0 x * R.weight T l) * ENNReal.ofReal
          ((if 0 ≤ u then (1 : ℝ) else 0) -
            if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + ((R.run x l 0 : ℝ) - T / 2) then 1 else 0) := by
      intro u
      rw [Energy.factor_zpow hL.weight u x, Energy.run_zpow hL.move u l x,
        value_lift T ((start_iff x).1 hx), mul_zero, neg_zero, zero_mul, Real.exp_zero, one_mul,
        ENNReal.ofReal_mul h2]
    rw [tsum_congr e, ENNReal.tsum_mul_left, tsum_between, ← ENNReal.ofReal_mul h2, between]
  · simp only [if_neg hx]

end Sum

/-! ### The statement -/

/-- For the two indicators `J` is minus the mean number of starts in between. -/
theorem boxJ_indicators {N m : ℕ} {c k T : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hT : 0 ≤ T)
    (hB : (grow N m 0 0 c k).Tame (between T)) :
    boxJ N 0 0 (grow N m 0 0 c k) [(above 0, T)] (above (T / 2)) =
      -cornerMean N 0 0 ((grow N m 0 0 c k).semi T (between T)) := by
  have hR : (grow N m 0 0 c k).Nonneg := boxRule_nonneg (by linarith) hc hk
  have hb : ∀ h, 0 ≤ between T h := fun h ↦ Nat.cast_nonneg _
  have h1 : ∀ h : Front, 0 ≤ boxWeight N 0 0 h *
      (isUp h - above 0 h * (grow N m 0 0 c k).semi T (above (T / 2)) h) := fun h ↦
    mul_nonneg (Front.boxWeight_nonneg N 0 0 h)
      (value_nonneg h (Rings.semi_mem hR hT (above_mem (T / 2)) h).2)
  have h3 : ∀ h : Front, ENNReal.ofReal (boxWeight N 0 0 h *
      (isUp h - above 0 h * (grow N m 0 0 c k).semi T (above (T / 2)) h)) ≠ ∞ := fun _ ↦
    ENNReal.ofReal_ne_top
  have h2 : ∑' h : Front, boxWeight N 0 0 h *
      (isUp h - above 0 h * (grow N m 0 0 c k).semi T (above (T / 2)) h) =
      cornerMean N 0 0 ((grow N m 0 0 c k).semi T (between T)) := by
    rw [cornerMean_eq_toReal N (semi_nonneg hR hT hb),
      startMean_semi hR (Front.boxWeight_nonneg N 0 0) _ hT hb hB,
      ← tsum_value hR (lifts_flat N m (1 + c) c k) hT,
      ENNReal.tsum_toReal_eq h3]
    exact tsum_congr fun h ↦ (ENNReal.toReal_ofReal (h1 h)).symm
  rw [← h2, ← tsum_neg, boxJ]
  refine tsum_congr fun h ↦ ?_
  change boxWeight N 0 0 h *
    (above 0 h * (grow N m 0 0 c k).semi T (above (T / 2)) h - isUp h) = _
  ring

/-- **The size of the fluctuations is a value of `J`.** -/
theorem sizeFromJ : SizeFromJ := by
  intro N m c k T hN hc hk hT
  have hR : (grow N m 0 0 c k).Nonneg := boxRule_nonneg (by linarith) hc hk
  have tame : ∀ f : Front → ℝ, (∀ h : Front, |f h| ≤ 1 + T + |(h 0 : ℝ)|) →
      (grow N m 0 0 c k).Tame f := fun f hf ↦
    tame_linear (C := 1 + T) (by linarith) fun h ↦ (hf h).trans (by
      nlinarith [mul_nonneg hT (abs_nonneg (h 0 : ℝ))])
  -- the height and the centred height
  have b1 : ∀ h : Front, |(h 0 : ℝ) - T / 2| ≤ |(h 0 : ℝ)| + T / 2 := fun h ↦
    abs_le.2 ⟨by linarith [neg_abs_le (h 0 : ℝ)], by linarith [le_abs_self (h 0 : ℝ)]⟩
  have t1 : (grow N m 0 0 c k).Tame fun h ↦ |(h 0 : ℝ) - T / 2| := tame _ fun h ↦ by
    rw [abs_abs]
    linarith [b1 h]
  have t2 : (grow N m 0 0 c k).Tame fun h ↦ (h 0 : ℝ) := tame _ fun h ↦ by linarith
  have t3 : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (grow N m 0 0 c k).Tame fun h ↦
      (T / 8 + r) + (1 / 4 * |(h 0 : ℝ) - T / 2| + -(1 / 4) * (h 0 : ℝ)) := fun r h1 h2 ↦
    tame _ fun h ↦ abs_le.2
      ⟨by linarith [abs_nonneg ((h 0 : ℝ) - T / 2), le_abs_self (h 0 : ℝ), abs_nonneg (h 0 : ℝ)],
        by linarith [b1 h, neg_abs_le (h 0 : ℝ), abs_nonneg (h 0 : ℝ)]⟩
  -- the number of starts in between
  have low : ∀ h : Front, (T / 8 + 0) + (1 / 4 * |(h 0 : ℝ) - T / 2| + -(1 / 4) * (h 0 : ℝ)) ≤
      between T h := fun h ↦ by
    have h1 := ceil_low ((h 0 : ℝ) - T / 2)
    rw [between]
    linarith
  have high : ∀ h : Front, between T h ≤
      (T / 8 + 1) + (1 / 4 * |(h 0 : ℝ) - T / 2| + -(1 / 4) * (h 0 : ℝ)) := fun h ↦ by
    have h1 := ceil_high ((h 0 : ℝ) - T / 2)
    rw [between]
    linarith
  have t4 : (grow N m 0 0 c k).Tame (between T) := tame _ fun h ↦ by
    have h1 : 0 ≤ between T h := Nat.cast_nonneg _
    rw [abs_of_nonneg h1]
    linarith [high h, b1 h, neg_abs_le (h 0 : ℝ), abs_nonneg (h 0 : ℝ)]
  -- the means
  have mean : ∀ r : ℝ, cornerMean N 0 0 ((grow N m 0 0 c k).semi T fun h ↦
      (T / 8 + r) + (1 / 4 * |(h 0 : ℝ) - T / 2| + -(1 / 4) * (h 0 : ℝ))) =
      r + boxSize N (grow N m 0 0 c k) T / 4 := by
    intro r
    have e : (grow N m 0 0 c k).semi T (fun h ↦
        (T / 8 + r) + (1 / 4 * |(h 0 : ℝ) - T / 2| + -(1 / 4) * (h 0 : ℝ))) = fun h ↦
        (T / 8 + r) + (1 / 4 * (grow N m 0 0 c k).semi T (fun g ↦ |(g 0 : ℝ) - T / 2|) h +
          -(1 / 4) * (grow N m 0 0 c k).semi T (fun g ↦ (g 0 : ℝ)) h) :=
      funext fun h ↦ semi_lin t1 t2 (T / 8 + r) (1 / 4) (-(1 / 4)) T h
    rw [e, cornerMean_lin hN, mean_height hN m hc hk hT, boxSize]
    ring
  have h1 := cornerMean_mono hN
    (Rings.semi_le_semi hR hT (t3 0 le_rfl zero_le_one) t4 low)
  have h2 := cornerMean_mono hN
    (Rings.semi_le_semi hR hT t4 (t3 1 zero_le_one le_rfl) high)
  rw [mean 0] at h1
  rw [mean 1] at h2
  rw [boxJ_indicators hc hk hT t4]
  constructor <;> linarith

end GroupApproximation.Growth.Squeeze
