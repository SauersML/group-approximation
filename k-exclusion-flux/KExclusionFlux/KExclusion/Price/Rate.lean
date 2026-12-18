/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Excess
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Regions
public import KExclusionFlux.KExclusion.Price.Starts
public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.IdentDistrib

/-!
# How rare a low price is

`rarity a b n y s` is minus the logarithm of the probability that the best way from the place `0` to
the place `y` in the time `n` costs less than `s`.  Two ways can be put one after the other, and the
clocks they listen to are independent.  So the rarity is subadditive in `(n, y, s)`
(`rarity_add_le`), and along the multiples of one triple it has a limit per multiple,
`rate a b n y s`.  In the same way the mean price has the limit `typical a b n y`.

Triples of numbers are used here instead of directions and speeds.  So no limit over real directions
is needed, and that the rate is convex and homogeneous becomes two short statements.

* `blockLaw_price_lt_le`: the best way from `(x, m)` to `(y, m + n)` costs less than `s` with
  probability at most `exp (-rate a b n (y - x) s)`, for all `n`.
* `rate_add_le`: the rate for two ways put together is at most the sum of the rates.
* `rate_mul`: the rate is homogeneous.
* `rate_eq_zero`: prices above the typical one are not rare.

In other coordinates the rate is the function `I` of Section 3 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository: if `G v` is the typical price for
a unit of time in the direction `v`, then `rate a b n y s = n * I (y / n, G (y / n) - s / n)`.  The
limits are those of Fekete's lemma.-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-! ### Subadditive sequences -/

section Limits

variable {u v w : ℕ → ℝ}

/-- The limit of `u k / k` for a subadditive sequence `u`. -/
noncomputable def limitRatio (u : ℕ → ℝ) : ℝ :=
  sInf ((fun k : ℕ ↦ u k / k) '' Set.Ici 1)

theorem tendsto_limitRatio (h : Subadditive u) (h0 : ∀ k, 0 ≤ u k) :
    Tendsto (fun k : ℕ ↦ u k / k) atTop (𝓝 (limitRatio u)) := by
  have h1 : h.lim = limitRatio u := by rw [Subadditive.lim, limitRatio]
  rw [← h1]
  refine h.tendsto_lim ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (h0 k) (Nat.cast_nonneg k)

theorem limitRatio_le (h0 : ∀ k, 0 ≤ u k) {k : ℕ} (hk : 1 ≤ k) : limitRatio u ≤ u k / k := by
  refine csInf_le ⟨0, ?_⟩ ⟨k, hk, rfl⟩
  rintro _ ⟨l, -, rfl⟩
  exact div_nonneg (h0 l) (Nat.cast_nonneg l)

theorem limitRatio_nonneg (h0 : ∀ k, 0 ≤ u k) : 0 ≤ limitRatio u := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨l, -, rfl⟩
  exact div_nonneg (h0 l) (Nat.cast_nonneg l)

theorem limitRatio_mono (hu : Subadditive u) (hu0 : ∀ k, 0 ≤ u k) (hv : Subadditive v)
    (hv0 : ∀ k, 0 ≤ v k) (h : ∀ k, 1 ≤ k → u k ≤ v k) : limitRatio u ≤ limitRatio v :=
  le_of_tendsto_of_tendsto (tendsto_limitRatio hu hu0) (tendsto_limitRatio hv hv0)
    ((eventually_ge_atTop 1).mono fun k hk ↦
      div_le_div_of_nonneg_right (h k hk) (Nat.cast_nonneg k))

theorem limitRatio_add_le (hu : Subadditive u) (hu0 : ∀ k, 0 ≤ u k) (hv : Subadditive v)
    (hv0 : ∀ k, 0 ≤ v k) (hw : Subadditive w) (hw0 : ∀ k, 0 ≤ w k)
    (h : ∀ k, 1 ≤ k → w k ≤ u k + v k) : limitRatio w ≤ limitRatio u + limitRatio v := by
  refine le_of_tendsto_of_tendsto (tendsto_limitRatio hw hw0)
    ((tendsto_limitRatio hu hu0).add (tendsto_limitRatio hv hv0))
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  change w k / k ≤ u k / k + v k / k
  rw [← add_div]
  exact div_le_div_of_nonneg_right (h k hk) (Nat.cast_nonneg k)

theorem limitRatio_comp_mul (hu : Subadditive u) (hu0 : ∀ k, 0 ≤ u k) {l : ℕ} (hl : 1 ≤ l) :
    limitRatio (fun k ↦ u (k * l)) = l * limitRatio u := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : Subadditive fun k ↦ u (k * l) := by
    intro k k'
    change u ((k + k') * l) ≤ u (k * l) + u (k' * l)
    rw [Nat.add_mul]
    exact hu _ _
  have h2 : Tendsto (fun k : ℕ ↦ k * l) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hl) tendsto_id
  have h3 := ((tendsto_limitRatio hu hu0).comp h2).const_mul (l : ℝ)
  refine tendsto_nhds_unique (tendsto_limitRatio h1 fun k ↦ hu0 _) (h3.congr fun k ↦ ?_)
  change (l : ℝ) * (u (k * l) / ((k * l : ℕ) : ℝ)) = u (k * l) / k
  rw [Nat.cast_mul, mul_comm (k : ℝ) l, ← mul_div_assoc, mul_div_mul_left _ _ hl0]

end Limits

variable {a b s s' : ℝ} {n n' : ℕ} {y y' : ℤ}

/-! ### All places and all times are alike -/

theorem identDistrib_price (a b : ℝ) (m n : ℕ) (x y : ℤ) :
    IdentDistrib (fun ω ↦ price a b Set.univ ω m n x y)
      (fun ω ↦ price a b Set.univ ω 0 n 0 (y - x)) blockLaw blockLaw := by
  have hm : Measurable (shift x m) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + x, e.2 + m)
  have h0 := measurable_price a b Set.univ 0 n 0 (y - x)
  refine ⟨(measurable_price a b Set.univ m n x y).aemeasurable, h0.aemeasurable, ?_⟩
  have h1 : (fun ω ↦ price a b Set.univ ω m n x y) =
      (fun ω ↦ price a b Set.univ ω 0 n 0 (y - x)) ∘ shift x m := by
    funext ω
    have h2 := price_shift a b Set.univ ω x m 0 n 0 (y - x)
    rw [Nat.zero_add, zero_add, sub_add_cancel] at h2
    exact h2.symm
  rw [h1, ← Measure.map_map h0 hm, map_shift]

/-- The probability that the price from `0` to `y` in the time `n` is below `s`. -/
noncomputable def lowProb (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : ℝ :=
  blockLaw.real {ω | price a b Set.univ ω 0 n 0 y < s}

theorem blockLaw_price_lt (a b : ℝ) (m n : ℕ) (x y : ℤ) (s : ℝ) :
    blockLaw.real {ω | price a b Set.univ ω m n x y < s} = lowProb a b n (y - x) s :=
  congrArg ENNReal.toReal ((identDistrib_price a b m n x y).measure_mem_eq measurableSet_Iio)

/-- Two ways can be put one after the other, and their clocks are independent. -/
theorem lowProb_mul_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lowProb a b n y s * lowProb a b n' y' s' ≤ lowProb a b (n + n') (y + y') (s + s') := by
  have hA : Disjoint {e : ℤ × ℕ | e.2 < n} {e : ℤ × ℕ | n ≤ e.2} :=
    Set.disjoint_left.2 fun e (h1 : e.2 < n) (h2 : n ≤ e.2) ↦ absurd h1 (not_lt.2 h2)
  have h1 := blockLaw_inter hA
    (B := {ω | price a b Set.univ ω 0 n 0 y < s})
    (B' := {ω | price a b Set.univ ω n n' y (y + y') < s'})
    (measurableSet_lt (measurable_price a b Set.univ 0 n 0 y) measurable_const)
    (fun ω ω' h ↦ by
      have h2 := price_congr_time (a := a) (b := b) (A := Set.univ) (m := 0) (n := n)
        (fun i k _ _ h3 ↦ h (i, k) (h3.trans_eq (Nat.zero_add n))) 0 y
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, h2])
    (measurableSet_lt (measurable_price a b Set.univ n n' y (y + y')) measurable_const)
    (fun ω ω' h ↦ by
      have h2 := price_congr_time (a := a) (b := b) (A := Set.univ) (m := n) (n := n')
        (fun i k _ h3 _ ↦ h (i, k) h3) y (y + y')
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, h2])
  have h2 := blockLaw_price_lt a b n n' y (y + y') s'
  rw [add_sub_cancel_left] at h2
  rw [← h2]
  unfold lowProb
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← h1, ← measureReal_def]
  refine measureReal_mono fun ω hω ↦ ?_
  have h3 : price a b Set.univ ω 0 n 0 y < s := hω.1
  have h4 : price a b Set.univ ω n n' y (y + y') < s' := hω.2
  have h5 := price_add_le ha hb (A := Set.univ) (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n n' 0 y (y + y')
  rw [Nat.zero_add] at h5
  exact h5.trans_lt (add_lt_add h3 h4)

/-- If no clock rings at the place `0`, only the steps are paid for. -/
theorem lowProb_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) :
    0 < lowProb a b n y s := by
  have h1 : 0 < blockLaw ((fun ω ↦ heard ω 0 0 n) ⁻¹' {0}) := by
    rw [blockLaw_silent]
    exact ENNReal.pow_pos clock_silent_pos n
  refine ENNReal.toReal_pos (h1.trans_le (measure_mono fun ω hω ↦ ?_)).ne' (measure_ne_top _ _)
  have h2 : heard ω 0 0 n = 0 := hω
  have h3 := price_le_stay (z := 0) (m := 0) (n := n) (A := Set.univ) ha hb
    (fun _ _ ↦ Set.mem_univ _) ω 0 y
  rw [h2, toll_self, zero_add, zero_add] at h3
  exact h3.trans_lt hs

/-! ### The rarity -/

/-- Minus the logarithm of the probability that the price from `0` to `y` in the time `n` is below
`s`.  If `s` is at most the price of the steps, `toll a b 0 y`, this probability is `0`, and by the
convention `log 0 = 0` the rarity and the rate are `0`, too.  So the theorems ask for
`toll a b 0 y < s`. -/
noncomputable def rarity (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : ℝ :=
  -Real.log (lowProb a b n y s)

theorem rarity_nonneg (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : 0 ≤ rarity a b n y s :=
  neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)

theorem rarity_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n n' : ℕ) (hs : toll a b 0 y < s)
    (hs' : toll a b 0 y' < s') :
    rarity a b (n + n') (y + y') (s + s') ≤ rarity a b n y s + rarity a b n' y' s' := by
  have h1 := lowProb_pos ha hb n hs
  have h2 := lowProb_pos ha hb n' hs'
  have h3 := Real.log_le_log (mul_pos h1 h2) (lowProb_mul_le ha hb)
  rw [Real.log_mul h1.ne' h2.ne'] at h3
  unfold rarity
  linarith

theorem rarity_anti (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) (h : s ≤ s') :
    rarity a b n y s' ≤ rarity a b n y s :=
  neg_le_neg (Real.log_le_log (lowProb_pos ha hb n hs)
    (measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω h))

theorem toll_mul (a b : ℝ) (k : ℕ) (y : ℤ) : toll a b 0 (k * y) = k * toll a b 0 y := by
  unfold toll
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg k)]
  push_cast
  congr 1 <;> ring

theorem toll_mul_lt {k : ℕ} (hk : 1 ≤ k) (hs : toll a b 0 y < s) : toll a b 0 (k * y) < k * s := by
  rw [toll_mul]
  exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.2 hk)

theorem subadditive_rarity (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) :
    Subadditive fun k : ℕ ↦ rarity a b (k * n) (k * y) (k * s) := by
  intro k l
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_add]
    exact le_add_of_nonneg_left (rarity_nonneg _ _ _ _ _)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [Nat.add_zero]
    exact le_add_of_nonneg_right (rarity_nonneg _ _ _ _ _)
  have h1 := rarity_add_le ha hb (k * n) (l * n) (toll_mul_lt hk hs) (toll_mul_lt hl hs)
  have e1 : (k + l) * n = k * n + l * n := Nat.add_mul k l n
  have e2 : ((k + l : ℕ) : ℤ) * y = k * y + l * y := by
    rw [Nat.cast_add, add_mul]
  have e3 : ((k + l : ℕ) : ℝ) * s = k * s + l * s := by
    rw [Nat.cast_add, add_mul]
  change rarity a b ((k + l) * n) (((k + l : ℕ) : ℤ) * y) (((k + l : ℕ) : ℝ) * s) ≤
    rarity a b (k * n) (k * y) (k * s) + rarity a b (l * n) (l * y) (l * s)
  rw [e1, e2, e3]
  exact h1

/-! ### The rate -/

/-- The rarity per multiple of the triple `(n, y, s)`, in the limit of large multiples. -/
noncomputable def rate (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : ℝ :=
  limitRatio fun k : ℕ ↦ rarity a b (k * n) (k * y) (k * s)

theorem rate_nonneg (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : 0 ≤ rate a b n y s :=
  limitRatio_nonneg fun _ ↦ rarity_nonneg _ _ _ _ _

theorem tendsto_rate (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) :
    Tendsto (fun k : ℕ ↦ rarity a b (k * n) (k * y) (k * s) / k) atTop (𝓝 (rate a b n y s)) :=
  tendsto_limitRatio (subadditive_rarity ha hb n hs) fun _ ↦ rarity_nonneg _ _ _ _ _

theorem rate_le_rarity (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) : rate a b n y s ≤ rarity a b n y s := by
  have h1 : rate a b n y s ≤
      rarity a b (1 * n) (((1 : ℕ) : ℤ) * y) (((1 : ℕ) : ℝ) * s) / ((1 : ℕ) : ℝ) :=
    limitRatio_le (u := fun k : ℕ ↦ rarity a b (k * n) (k * y) (k * s))
      (fun _ ↦ rarity_nonneg _ _ _ _ _) le_rfl
  rwa [Nat.cast_one, Nat.cast_one, Nat.one_mul, one_mul, one_mul, div_one] at h1

theorem lowProb_le_exp (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) :
    lowProb a b n y s ≤ Real.exp (-rate a b n y s) := by
  have h0 : 0 ≤ lowProb a b n y s := measureReal_nonneg
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact (Real.exp_pos _).le
  · refine (Real.log_le_iff_le_exp h).1 ?_
    have h1 := rate_le_rarity a b n y s
    unfold rarity at h1
    linarith

/-- **The rate bounds the probability of every low price,** for all times. -/
theorem blockLaw_price_lt_le (a b : ℝ) (m n : ℕ) (x y : ℤ) (s : ℝ) :
    blockLaw.real {ω | price a b Set.univ ω m n x y < s} ≤ Real.exp (-rate a b n (y - x) s) := by
  rw [blockLaw_price_lt]
  exact lowProb_le_exp a b n (y - x) s

/-- **The rate for two ways put together is at most the sum of the rates.** -/
theorem rate_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n n' : ℕ) (hs : toll a b 0 y < s)
    (hs' : toll a b 0 y' < s') :
    rate a b (n + n') (y + y') (s + s') ≤ rate a b n y s + rate a b n' y' s' := by
  have h1 : toll a b 0 (y + y') < s + s' := by
    have h2 := toll_triangle a b 0 y (y + y')
    have h3 := toll_add a b 0 y' y
    rw [zero_add, add_comm y' y] at h3
    linarith
  refine limitRatio_add_le (subadditive_rarity ha hb n hs) (fun _ ↦ rarity_nonneg _ _ _ _ _)
    (subadditive_rarity ha hb n' hs') (fun _ ↦ rarity_nonneg _ _ _ _ _)
      (subadditive_rarity ha hb (n + n') h1) (fun _ ↦ rarity_nonneg _ _ _ _ _) fun k hk ↦ ?_
  rw [Nat.mul_add, mul_add, mul_add]
  exact rarity_add_le ha hb (k * n) (k * n') (toll_mul_lt hk hs) (toll_mul_lt hk hs')

/-- The rate is homogeneous. -/
theorem rate_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) {l : ℕ} (hl : 1 ≤ l) :
    rate a b (l * n) (l * y) (l * s) = l * rate a b n y s := by
  unfold rate
  rw [← limitRatio_comp_mul (subadditive_rarity ha hb n hs) (fun _ ↦ rarity_nonneg _ _ _ _ _) hl]
  refine congrArg limitRatio (funext fun k ↦ ?_)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.mul_assoc, mul_assoc, mul_assoc]

theorem rate_anti (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (hs : toll a b 0 y < s) (h : s ≤ s') :
    rate a b n y s' ≤ rate a b n y s :=
  limitRatio_mono (subadditive_rarity ha hb n (hs.trans_le h)) (fun _ ↦ rarity_nonneg _ _ _ _ _)
    (subadditive_rarity ha hb n hs) (fun _ ↦ rarity_nonneg _ _ _ _ _) fun k hk ↦
      rarity_anti ha hb (k * n) (toll_mul_lt hk hs)
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))

/-! ### The typical price -/

/-- The mean price of the best way from `0` to `y` in the time `n`. -/
noncomputable def meanPrice (a b : ℝ) (n : ℕ) (y : ℤ) : ℝ :=
  ∫ ω, price a b Set.univ ω 0 n 0 y ∂blockLaw

theorem integrable_price_all (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) (x y : ℤ) :
    Integrable (fun ω ↦ price a b Set.univ ω m n x y) blockLaw :=
  integrable_price (z := 0) ha hb (fun _ _ ↦ Set.mem_univ _) x y

theorem meanPrice_nonneg (a b : ℝ) (n : ℕ) (y : ℤ) : 0 ≤ meanPrice a b n y :=
  integral_nonneg fun _ ↦ price_nonneg _ _ _ _ _ _ _ _

theorem meanPrice_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n n' : ℕ) (y y' : ℤ) :
    meanPrice a b (n + n') (y + y') ≤ meanPrice a b n y + meanPrice a b n' y' := by
  have h1 : ∫ ω, price a b Set.univ ω n n' y (y + y') ∂blockLaw = meanPrice a b n' y' := by
    have h2 := (identDistrib_price a b n n' y (y + y')).integral_eq
    rw [add_sub_cancel_left] at h2
    exact h2
  rw [← h1]
  unfold meanPrice
  rw [← integral_add (integrable_price_all ha hb _ _ _ _) (integrable_price_all ha hb _ _ _ _)]
  refine integral_mono (integrable_price_all ha hb _ _ _ _)
    ((integrable_price_all ha hb _ _ _ _).add (integrable_price_all ha hb _ _ _ _)) fun ω ↦ ?_
  have h5 := price_add_le ha hb (A := Set.univ) (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n n' 0 y (y + y')
  rwa [Nat.zero_add] at h5

theorem subadditive_meanPrice (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    Subadditive fun k : ℕ ↦ meanPrice a b (k * n) (k * y) := by
  intro k l
  have h1 := meanPrice_add_le ha hb (k * n) (l * n) (k * y) (l * y)
  rw [← Nat.add_mul, ← add_mul, ← Nat.cast_add] at h1
  exact h1

/-- The mean price per multiple of `(n, y)`, in the limit of large multiples.  In the time `n` the
best way to the place `y` typically costs this much, up to a small share of `n`. -/
noncomputable def typical (a b : ℝ) (n : ℕ) (y : ℤ) : ℝ :=
  limitRatio fun k : ℕ ↦ meanPrice a b (k * n) (k * y)

theorem tendsto_typical (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    Tendsto (fun k : ℕ ↦ meanPrice a b (k * n) (k * y) / k) atTop (𝓝 (typical a b n y)) :=
  tendsto_limitRatio (subadditive_meanPrice ha hb n y) fun _ ↦ meanPrice_nonneg _ _ _ _

theorem typical_nonneg (a b : ℝ) (n : ℕ) (y : ℤ) : 0 ≤ typical a b n y :=
  limitRatio_nonneg fun _ ↦ meanPrice_nonneg _ _ _ _

theorem typical_le_div (a b : ℝ) (n : ℕ) (y : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    typical a b n y ≤ meanPrice a b (k * n) (k * y) / k :=
  limitRatio_le (u := fun k : ℕ ↦ meanPrice a b (k * n) (k * y))
    (fun _ ↦ meanPrice_nonneg _ _ _ _) hk

theorem typical_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n n' : ℕ) (y y' : ℤ) :
    typical a b (n + n') (y + y') ≤ typical a b n y + typical a b n' y' := by
  refine limitRatio_add_le (subadditive_meanPrice ha hb n y) (fun _ ↦ meanPrice_nonneg _ _ _ _)
    (subadditive_meanPrice ha hb n' y') (fun _ ↦ meanPrice_nonneg _ _ _ _)
      (subadditive_meanPrice ha hb (n + n') (y + y')) (fun _ ↦ meanPrice_nonneg _ _ _ _)
        fun k _ ↦ ?_
  rw [Nat.mul_add, mul_add]
  exact meanPrice_add_le ha hb _ _ _ _

theorem typical_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    typical a b (l * n) (l * y) = l * typical a b n y := by
  unfold typical
  rw [← limitRatio_comp_mul (subadditive_meanPrice ha hb n y) (fun _ ↦ meanPrice_nonneg _ _ _ _) hl]
  refine congrArg limitRatio (funext fun k ↦ ?_)
  rw [Nat.cast_mul, Nat.mul_assoc, mul_assoc]

theorem toll_le_meanPrice (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    toll a b 0 y ≤ meanPrice a b n y := by
  have h1 := integral_mono (μ := blockLaw) (integrable_const (toll a b 0 y))
    (integrable_price_all ha hb 0 n 0 y) fun ω ↦
      toll_le_price ha hb (A := Set.univ) (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n 0 y
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

/-- The steps have to be paid for. -/
theorem toll_le_typical (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    toll a b 0 y ≤ typical a b n y := by
  refine ge_of_tendsto (tendsto_typical ha hb n y) ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have h1 := toll_le_meanPrice ha hb (k * n) (k * y)
  rw [toll_mul] at h1
  rw [le_div_iff₀ (Nat.cast_pos.2 hk), mul_comm]
  exact h1

/-- The typical price is at most the price of the steps plus the time. -/
theorem typical_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    typical a b n y ≤ toll a b 0 y + n := by
  have h1 := typical_le_div a b n y le_rfl
  rw [Nat.cast_one, Nat.cast_one, Nat.one_mul, one_mul, div_one] at h1
  exact h1.trans (integral_price_le ha hb 0 n 0 y)

/-- **Prices above the typical one are not rare.** -/
theorem rate_eq_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (h : typical a b n y < s) :
    rate a b n y s = 0 := by
  obtain ⟨r, hr, hrs⟩ := exists_between h
  have hr0 : 0 ≤ r := (typical_nonneg a b n y).trans hr.le
  have hs0 : 0 < s := hr0.trans_lt hrs
  have hq : 0 < 1 - r / s := sub_pos.2 ((div_lt_one hs0).2 hrs)
  have hs : toll a b 0 y < s := (toll_le_typical ha hb n y).trans_lt h
  refine le_antisymm ?_ (rate_nonneg a b n y s)
  have h1 : Tendsto (fun k : ℕ ↦ -Real.log (1 - r / s) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto (tendsto_rate ha hb n hs) h1 ?_
  filter_upwards [(tendsto_typical ha hb n y).eventually_lt_const hr, eventually_ge_atTop 1]
    with k hk hk1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hks : 0 < k * s := mul_pos hk0 hs0
  refine div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hq ?_)) hk0.le
  -- Markov's inequality
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := blockLaw)
    (ae_of_all _ fun ω ↦ price_nonneg a b Set.univ ω 0 (k * n) 0 (k * y))
      (integrable_price_all ha hb 0 (k * n) 0 (k * y)) (k * s)
  have h3 : meanPrice a b (k * n) (k * y) < r * k := (div_lt_iff₀ hk0).1 hk
  have h4 : blockLaw.real {ω | k * s ≤ price a b Set.univ ω 0 (k * n) 0 (k * y)} ≤ r / s := by
    rw [le_div_iff₀ hs0]
    refine le_of_mul_le_mul_left ?_ hk0
    have h5 : ∫ ω, price a b Set.univ ω 0 (k * n) 0 (k * y) ∂blockLaw =
      meanPrice a b (k * n) (k * y) := rfl
    rw [h5] at h2
    linarith
  have h6 : {ω | price a b Set.univ ω 0 (k * n) 0 (k * y) < k * s} =
      {ω | k * s ≤ price a b Set.univ ω 0 (k * n) 0 (k * y)}ᶜ := by
    ext ω
    rw [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_setOf_eq, not_le]
  have h7 : MeasurableSet {ω | k * s ≤ price a b Set.univ ω 0 (k * n) 0 (k * y)} :=
    measurableSet_le measurable_const (measurable_price a b Set.univ 0 (k * n) 0 (k * y))
  unfold lowProb
  rw [h6, probReal_compl_eq_one_sub h7]
  linarith

end KExclusionFlux.KExclusion.Price
