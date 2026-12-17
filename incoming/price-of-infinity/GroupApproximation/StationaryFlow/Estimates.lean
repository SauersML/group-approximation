import Mathlib

/-!
# Stationary flows: the estimates that do not speak of groups

* `exists_small_step`: a sequence of polynomial growth has steps of relative size `c / n`.
* `sum_sub_sum_le`, `card_sdiff_union_sdiff_le`: a difference of two sums is a sum over the
  symmetric difference of the index sets, and the size of that set.
* `half_rpow_le`: if a finite sum is at least `L` and its terms below the threshold `lam` add up
  to at most `L / 2`, then `(L / 2) ^ p` is at most the sum of the `p`-th powers of the terms
  above `lam`.
* `mul_le_half_rpow`, `mul_threshold_le`: the two inequalities between the size of a ball, its
  radius and the exponent `1 - 1 / D`.
* `tail`, `tendsto_tail`: the part of a moment above a threshold tends to zero.
-/

namespace GroupApproximation.StationaryFlow

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## Growth -/

/-- A sequence with values at least `1` and at most `C n ^ D` has, beyond every `N`, a place `n` at
which the next step adds at most the fraction `c / n`, for a natural number `c > D`.  Otherwise it
would grow at least like `n ^ c`. -/
theorem exists_small_step {b : ℕ → ℝ} {C D : ℝ} {c : ℕ} (hb : ∀ n, 1 ≤ b n)
    (hC : ∀ n : ℕ, 1 ≤ n → b n ≤ C * (n : ℝ) ^ D) (hD : D < c) (N : ℕ) :
    ∃ n, N ≤ n ∧ 1 ≤ n ∧ b (n + 1) - b n ≤ (c : ℝ) / n * b n := by
  by_contra! h
  obtain ⟨M, hMN, hM1⟩ : ∃ M, N ≤ M ∧ 1 ≤ M := ⟨max N 1, le_max_left _ _, le_max_right _ _⟩
  have hQ : (0 : ℝ) ≤ (M.ascFactorial c : ℝ) := Nat.cast_nonneg _
  have key : ∀ n, M ≤ n → b M * (n.ascFactorial c : ℝ) ≤ b n * (M.ascFactorial c : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hn1 : 1 ≤ n := hM1.trans hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := mul_lt_mul_of_pos_left (h n (hMN.trans hn) hn1) hn0
      have h2 : (n : ℝ) * ((c : ℝ) / n * b n) = c * b n := by
        rw [← mul_assoc, mul_comm (n : ℝ), div_mul_cancel₀ _ hn0.ne']
      have h3 : ((n : ℝ) + c) * b n ≤ n * b (n + 1) := by
        rw [h2, mul_sub] at h1
        rw [add_mul]
        linarith
      have h4 : (n : ℝ) * ((n + 1).ascFactorial c : ℝ) =
          ((n : ℝ) + c) * (n.ascFactorial c : ℝ) := by
        exact_mod_cast Nat.succ_ascFactorial n c
      refine le_of_mul_le_mul_left ?_ hn0
      calc (n : ℝ) * (b M * ((n + 1).ascFactorial c : ℝ))
          = b M * ((n : ℝ) * ((n + 1).ascFactorial c : ℝ)) := by ring
        _ = ((n : ℝ) + c) * (b M * (n.ascFactorial c : ℝ)) := by rw [h4]; ring
        _ ≤ ((n : ℝ) + c) * (b n * (M.ascFactorial c : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((n : ℝ) + c) * b n * (M.ascFactorial c : ℝ) := by ring
        _ ≤ (n : ℝ) * b (n + 1) * (M.ascFactorial c : ℝ) := mul_le_mul_of_nonneg_right h3 hQ
        _ = (n : ℝ) * (b (n + 1) * (M.ascFactorial c : ℝ)) := by ring
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((c : ℝ) - D)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hD)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hnM⟩ := ((hlim.eventually_gt_atTop (C * (M.ascFactorial c : ℝ))).and
    (eventually_ge_atTop M)).exists
  have hn1 : 1 ≤ n := hM1.trans hnM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (n : ℝ) ^ c ≤ (n.ascFactorial c : ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial n c
  have h2 : (n : ℝ) ^ ((c : ℝ) - D) * (n : ℝ) ^ D ≤ C * (M.ascFactorial c : ℝ) * (n : ℝ) ^ D := by
    calc (n : ℝ) ^ ((c : ℝ) - D) * (n : ℝ) ^ D = (n : ℝ) ^ c := by
          rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_natCast]
      _ ≤ 1 * (n.ascFactorial c : ℝ) := by rw [one_mul]; exact h1
      _ ≤ b M * (n.ascFactorial c : ℝ) := mul_le_mul_of_nonneg_right (hb M) (Nat.cast_nonneg _)
      _ ≤ b n * (M.ascFactorial c : ℝ) := key n hnM
      _ ≤ C * (n : ℝ) ^ D * (M.ascFactorial c : ℝ) := mul_le_mul_of_nonneg_right (hC n hn1) hQ
      _ = C * (M.ascFactorial c : ℝ) * (n : ℝ) ^ D := by ring
  exact absurd (le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hn0 D)) (not_le.2 hn)

/-! ## Finite sums -/

section Sums

variable {α : Type*}

theorem sum_sub_sum_le [DecidableEq α] (F F' : Finset α) (f : α → ℝ) :
    ∑ x ∈ F, f x - ∑ x ∈ F', f x ≤ ∑ x ∈ F \ F' ∪ F' \ F, |f x| := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff, Finset.sum_union disjoint_sdiff_sdiff]
  have h1 : ∑ x ∈ F \ F', f x ≤ ∑ x ∈ F \ F', |f x| :=
    Finset.sum_le_sum fun _ _ ↦ le_abs_self _
  have h2 : ∑ x ∈ F' \ F, -f x ≤ ∑ x ∈ F' \ F, |f x| :=
    Finset.sum_le_sum fun _ _ ↦ neg_le_abs _
  rw [Finset.sum_neg_distrib] at h2
  linarith

theorem card_sdiff_union_sdiff_le [DecidableEq α] {F F' B : Finset α} (h : F'.card = F.card)
    (hF : F ⊆ B) (hF' : F' ⊆ B) : (F \ F' ∪ F' \ F).card + 2 * F.card ≤ 2 * B.card := by
  have h1 := Finset.card_sdiff_add_card F F'
  have h2 := Finset.card_sdiff_add_card F' F
  have h3 := Finset.card_le_card (Finset.union_subset hF hF')
  have h4 := Finset.card_le_card (Finset.union_subset hF' hF)
  have h5 := Finset.card_union_le (F \ F') (F' \ F)
  omega

/-- For `0 ≤ p ≤ 1` the `p`-th power of a nonempty sum is at most the sum of the `p`-th powers.  The
empty sum has to be left out because of `0 ^ 0 = 1`. -/
theorem rpow_sum_le {E : Finset α} (hE : E.Nonempty) {x : α → ℝ} (hx : ∀ e, 0 ≤ x e) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (∑ e ∈ E, x e) ^ p ≤ ∑ e ∈ E, x e ^ p :=
  Finset.le_sum_nonempty_of_subadditive_on_pred (fun y : ℝ ↦ y ^ p) (fun y ↦ 0 ≤ y)
    (fun _ _ h1 h2 ↦ Real.rpow_add_le_add_rpow h1 h2 hp0 hp1) (fun _ _ h1 h2 ↦ add_nonneg h1 h2)
    x E hE fun e _ ↦ hx e

theorem half_rpow_le (E : Finset α) {x : α → ℝ} (hx : ∀ e, 0 ≤ x e) {p L lam : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hL : 0 < L) (hsum : L ≤ ∑ e ∈ E, x e) (hlam0 : 0 ≤ lam)
    (hlam : (E.card : ℝ) * lam ≤ L / 2) :
    (L / 2) ^ p ≤ ∑ e ∈ E, if lam < x e then x e ^ p else 0 := by
  have h1 : ∑ e ∈ E, x e ≤ (E.card : ℝ) * lam + ∑ e ∈ E with lam < x e, x e := by
    calc ∑ e ∈ E, x e ≤ ∑ e ∈ E, (lam + if lam < x e then x e else 0) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs with h
          · linarith
          · linarith [not_lt.1 h]
      _ = (E.card : ℝ) * lam + ∑ e ∈ E with lam < x e, x e := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_filter]
  have h2 : L / 2 ≤ ∑ e ∈ E with lam < x e, x e := by linarith
  have h3 : (E.filter fun e ↦ lam < x e).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at h2
    linarith
  calc (L / 2) ^ p ≤ (∑ e ∈ E with lam < x e, x e) ^ p :=
        Real.rpow_le_rpow (by positivity) h2 hp0
    _ ≤ ∑ e ∈ E with lam < x e, x e ^ p := rpow_sum_le h3 hx hp0 hp1
    _ = ∑ e ∈ E, if lam < x e then x e ^ p else 0 := Finset.sum_filter _ _

end Sums

/-! ## The size of a ball, its radius and the exponent -/

/-- If `b ≤ C n ^ D`, then `c / n * b` is at most a constant times `(b / 2) ^ (1 - 1 / D)`. -/
theorem mul_le_half_rpow {b c n C D : ℝ} (hb : 0 < b) (hc : 0 < c) (hn : 0 < n) (hC : 0 < C)
    (hD : 0 < D) (h : b ≤ C * n ^ D) :
    1 / (4 * c * C ^ (1 / D)) * (2 * (c / n * b)) ≤ (b / 2) ^ (1 - 1 / D) := by
  have hq : 0 < C ^ (1 / D) := Real.rpow_pos_of_pos hC _
  have h1 : b ^ (1 / D) ≤ C ^ (1 / D) * n := by
    calc b ^ (1 / D) ≤ (C * n ^ D) ^ (1 / D) := Real.rpow_le_rpow hb.le h (by positivity)
      _ = C ^ (1 / D) * n := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le,
            mul_one_div_cancel hD.ne', Real.rpow_one]
  have h2 : b ^ (1 - 1 / D) * b ^ (1 / D) = b := by
    rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_one]
  have h3 : b ^ (1 - 1 / D) / 2 ≤ (b / 2) ^ (1 - 1 / D) := by
    rw [Real.div_rpow hb.le zero_le_two]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hb.le _) (Real.rpow_pos_of_pos two_pos _) ?_
    calc (2 : ℝ) ^ (1 - 1 / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [one_div_pos.2 hD])
      _ = 2 := Real.rpow_one 2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b ^ (1 - 1 / D) := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = C ^ (1 / D) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact Real.rpow_nonneg hb.le _
  rw [← hY] at h2 h3
  rw [← hq'] at h1 hq ⊢
  have h4 : c / n * b ≤ c * (Y * q) := by
    calc c / n * b = c / n * (Y * b ^ (1 / D)) := by rw [h2]
      _ ≤ c / n * (Y * (q * n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hY0) (by positivity)
      _ = c / n * n * (Y * q) := by ring
      _ = c * (Y * q) := by rw [div_mul_cancel₀ _ hn.ne']
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  calc 2 * (c / n * b) ≤ 2 * (c * (Y * q)) := by linarith
    _ = Y / 2 * (4 * c * q) := by ring
    _ ≤ (b / 2) ^ (1 - 1 / D) * (4 * c * q) := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- With the threshold `n / (4 c (m + 1))`, the `m · 2 (c / n) b` edges below it carry at most
`b / 2`. -/
theorem mul_threshold_le {m b c n : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (hc : 0 < c) (hn : 0 < n) :
    m * (2 * (c / n * b)) * (n / (4 * c * (m + 1))) ≤ b / 2 := by
  have h : m * (2 * (c / n * b)) * n = c / n * n * (2 * m * b) := by ring
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), h, div_mul_cancel₀ _ hn.ne']
  nlinarith [mul_nonneg hc.le hb]

/-- The last step in `ℝ≥0∞`. -/
theorem ofReal_le_of_mul_le {A δ X : ℝ} {T : ℝ≥0∞} (hA : 0 < A) (h : δ * A ≤ X)
    (hX : ENNReal.ofReal X ≤ ENNReal.ofReal A * T) : ENNReal.ofReal δ ≤ T := by
  have h1 : ENNReal.ofReal A * ENNReal.ofReal δ ≤ ENNReal.ofReal A * T := by
    rw [← ENNReal.ofReal_mul hA.le, mul_comm A δ]
    exact (ENNReal.ofReal_le_ofReal h).trans hX
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 h1

/-! ## The tail of a moment -/

/-- `|x| ^ p` if `|x|` is above the threshold `lam`, and `0` otherwise. -/
noncomputable def tail (p lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if lam < |x| then |x| ^ p else 0)

theorem measurable_tail (p lam : ℝ) : Measurable (tail p lam) := by
  have h : Measurable fun x : ℝ ↦ if lam < |x| then |x| ^ p else 0 :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (continuous_abs.measurable.pow_const p) measurable_const
  exact h.ennreal_ofReal

theorem ite_rpow_nonneg (p lam x : ℝ) : 0 ≤ if lam < |x| then |x| ^ p else 0 := by
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg _) _
  · exact le_rfl

theorem tail_le (p lam x : ℝ) : tail p lam x ≤ ENNReal.ofReal (|x| ^ p) := by
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (abs_nonneg _) _

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}

theorem tendsto_tail (hf : Measurable f) {p K : ℝ} (hK : 0 < K)
    (hint : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    Tendsto (fun n : ℕ ↦ ∫⁻ ω, tail p ((n : ℝ) / K) (f ω) ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / K) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hK
  have h2 : ∀ ω, Tendsto (fun n : ℕ ↦ tail p ((n : ℝ) / K) (f ω)) atTop (𝓝 0) := by
    intro ω
    have h3 : ∀ᶠ n : ℕ in atTop, tail p ((n : ℝ) / K) (f ω) = 0 := by
      filter_upwards [h1.eventually_ge_atTop |f ω|] with n hn
      unfold tail
      rw [if_neg (not_lt.2 hn), ENNReal.ofReal_zero]
    exact tendsto_const_nhds.congr' (h3.mono fun _ h ↦ h.symm)
  have h4 := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) ω ↦ tail p ((n : ℝ) / K) (f ω)) (f := fun _ ↦ 0)
    (fun ω ↦ ENNReal.ofReal (|f ω| ^ p)) (fun n ↦ (measurable_tail p _).comp hf)
    (fun n ↦ ae_of_all _ fun ω ↦ tail_le p _ (f ω)) hint.lintegral_lt_top.ne (ae_of_all _ h2)
  rwa [lintegral_zero] at h4

/-- On a probability space a finite moment gives all smaller ones. -/
theorem integrable_rpow_of_le [IsFiniteMeasure μ] (hf : Measurable f) {p q : ℝ} (hq : 0 ≤ q)
    (hqp : q ≤ p) (h : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    Integrable (fun ω ↦ |f ω| ^ q) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h)
    ((continuous_abs.measurable.comp hf).pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  change ‖|f ω| ^ q‖ ≤ 1 + |f ω| ^ p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases le_total |f ω| 1 with h1 | h1
  · linarith [Real.rpow_le_one (abs_nonneg (f ω)) h1 hq, Real.rpow_nonneg (abs_nonneg (f ω)) p]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hqp]

end Moment

end GroupApproximation.StationaryFlow
