import GroupApproximation.Growth.Exact.Places
import GroupApproximation.Growth.Exact.Tier
import GroupApproximation.Growth.Exact.Times
import GroupApproximation.Growth.Frame.Several

/-!
# The loss of two ramps in one box

`loss N m a b c t F G` compares the exclusion process with the rates `1 + c`, `c` with the one with
the rates `1`, `0`, seen by `F` at the start and by `G` after the time `t`.  Here `F` is a ramp of
the height at `x` and `G` a ramp of the height at `z`, for slopes `b < a`.

* `loss_le_mul`: if a multiple of `Φ` minus `F` is increasing, the loss of `F` is at most this
  multiple of the loss of `Φ`.  It is used for the exponential function `capAt` that covers the
  ramp.
* `push_tier_le`: a site pushes the mean of the ramp at `z` at most as much as the mean height at
  `z`, divided by the width `2 κ`.
* `sum_loss_le`: so the losses for all places `z` in a set `Z` have together a bound in which the
  number of places does not occur, if it is at most `n` and the box is large.
* `loss_sub_le`: for two places `z` and `z'` the losses differ by at most a multiple of the mean
  distance of the two ramps at the start.
* `one_box`: the loss for one place is at most the mean of the losses over `Z` plus the largest of
  these differences.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance

variable {N m : ℕ} {a b c t κ : ℝ} {F G Φ : Front → ℝ}

/-! ### The loss grows with the first function -/

theorem loss_nonneg_of_mono (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {M : ℝ}
    (hF : ∀ h, |F h| ≤ M) (mF : Monotone F) (hG : Goes G) : 0 ≤ loss N m a b c t F G := by
  rw [(loss_eq_push hC hr ht hF hG).2]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  have h1 : 0 ≤ t - s := sub_nonneg.2 hs.2
  have h2 : 0 ≤ 1 + c := by linarith [hr.rate]
  refine mul_nonneg (mul_nonneg hr.rate (Real.exp_pos _).le) (sum_nonneg fun y hy ↦ ?_)
  exact push_nonneg hr.size hy
    (semi_boxRule_mono hr.rate h2 le_rfl h1 (tame_of_bounded hF) mF) (hG.grow le_rfl hs.1).mono

theorem loss_le_mul (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {K M M' : ℝ}
    (hF : ∀ h, |F h| ≤ M) (hΦ : ∀ h, |Φ h| ≤ M') (h1 : Monotone fun h ↦ K * Φ h - F h)
    (hG : Goes G) : loss N m a b c t F G ≤ K * loss N m a b c t Φ G := by
  have s1 := summable_loss (m := m) hC hr ht hG hF
  have s2 := summable_loss (m := m) hC hr ht hG hΦ
  have b1 : ∀ h, |K * Φ h - F h| ≤ |K| * M' + M := fun h ↦ by
    have h2 := mul_le_mul_of_nonneg_left (hΦ h) (abs_nonneg K)
    rw [← abs_mul] at h2
    have h3 := abs_le.1 h2
    have h4 := abs_le.1 (hF h)
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  have h2 := loss_nonneg_of_mono (m := m) hC hr ht b1 h1 hG
  have h3 := ((s2.hasSum.mul_left K).sub s1.hasSum).tsum_eq
  have e : loss N m a b c t (fun h ↦ K * Φ h - F h) G =
      K * loss N m a b c t Φ G - loss N m a b c t F G :=
    (tsum_congr fun h ↦ by ring).trans h3
  linarith

/-! ### Pushes on a ramp -/

/-- If a site changes `V` at most as much as `H`, it pushes `V` at most as much as `H`. -/
theorem push_le_push {y : ℤ} {U V H : Front → ℝ} {K : ℝ} (hN : 0 < N) (hy : y ∈ boxSites N)
    (mU : Monotone U) (sU : Summable fun h ↦ boxWeight N a b h * |U h|)
    (h1 : ∀ h, Tidy N h → 0 ≤ swing N y V h ∧ swing N y V h ≤ swing N y H h ∧ swing N y H h ≤ K) :
    push N a b y U V ≤ push N a b y U H := by
  have s0 := (stir_parts hN hy (summable_stir_height (a := a) (b := b) hN hy sU)).1
  have key : ∀ W : Front → ℝ, (∀ h, Tidy N h → 0 ≤ swing N y W h ∧ swing N y W h ≤ K) →
      Summable fun h ↦ boxWeight N a b h *
        (raiseRate N a b y * (swing N y U h * swing N y W h)) := by
    intro W hW
    refine Summable.of_nonneg_of_le (fun h ↦ ?_) (fun h ↦ ?_) (s0.mul_left (K / 2))
    · by_cases ht : Tidy N h
      · exact mul_nonneg (weight_nonneg N a b h) (mul_nonneg (raiseRate_nonneg N a b y)
          (mul_nonneg (swing_nonneg hN hy ht mU) (hW h ht).1))
      · rw [Front.boxWeight_of_not_tidy ht, zero_mul]
    · by_cases ht : Tidy N h
      · by_cases hl : Low N h y
        · rw [swing_height hN hl]
          have h2 := mul_le_mul_of_nonneg_left (hW h ht).2 (mul_nonneg
            (mul_nonneg (weight_nonneg N a b h) (raiseRate_nonneg N a b y))
            (swing_nonneg hN hy ht mU))
          refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_)) <;> ring
        · have e : swing N y U h = 0 := by
            unfold swing
            rw [raise_not_low hN hy ht hl, sub_self]
          rw [e]
          exact le_of_eq (by ring)
      · rw [Front.boxWeight_of_not_tidy ht]
        exact le_of_eq (by ring)
  refine Summable.tsum_le_tsum (fun h ↦ ?_)
    (key V fun h ht ↦ ⟨(h1 h ht).1, (h1 h ht).2.1.trans (h1 h ht).2.2⟩)
    (key H fun h ht ↦ ⟨(h1 h ht).1.trans (h1 h ht).2.1, (h1 h ht).2.2⟩)
  by_cases ht : Tidy N h
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h1 h ht).2.1 (swing_nonneg hN hy ht mU))
      (raiseRate_nonneg N a b y)) (weight_nonneg N a b h)
  · rw [Front.boxWeight_of_not_tidy ht, zero_mul, zero_mul]

theorem push_mul (K : ℝ) (y : ℤ) (U H : Front → ℝ) :
    push N a b y U (fun h ↦ K * H h) = K * push N a b y U H := by
  unfold push
  rw [← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  unfold swing
  ring

/-- **A site pushes a ramp at most as much as the height, divided by the width of the ramp.** -/
theorem push_tier_le {y z : ℤ} {U : Front → ℝ} {s : ℝ} (hκ : 0 < κ) (hN : 0 < N) (hs : 0 ≤ s)
    (hy : y ∈ boxSites N) (mU : Monotone U) (sU : Summable fun h ↦ boxWeight N a b h * |U h|)
    (C : ℝ) : push N a b y U ((grow N m a b 0 0).semi s (tierAt κ C z)) ≤
      1 / (2 * κ) * push N a b y U (heightMean N m a b s z) := by
  have h0 : 0 < 2 * κ := by positivity
  have k0 : 0 < 1 / (2 * κ) := one_div_pos.2 h0
  have t1 : (grow N m a b 0 0).Tame fun h : Front ↦ ((h z : ℤ) : ℝ) := tame_at mild_id z
  have g2 := goes_tierAt hκ C z
  have t2 : (grow N m a b 0 0).Tame (tierAt κ C z) := g2.tame
  rw [← push_mul]
  refine push_le_push (K := 1 / (2 * κ) * 2) hN hy mU sU fun h ht ↦ ⟨?_, ?_, ?_⟩
  · exact swing_nonneg hN hy ht (g2.grow le_rfl hs).mono
  · obtain ⟨W, hW⟩ : ∃ W : Front → ℝ, W = fun h ↦ 1 / (2 * κ) * ((h z : ℤ) : ℝ) +
        -1 * tierAt κ C z h := ⟨_, rfl⟩
    have mW : Monotone W := fun f g hfg ↦ by
      have h1 := (tier_step hκ C (Int.cast_le.2 (Front.le_iff.1 hfg z))).2
      have h2 := mul_le_mul_of_nonneg_left h1 k0.le
      have e : 1 / (2 * κ) * (2 * κ * (tier κ C (g z) - tier κ C (f z))) =
          tier κ C (g z) - tier κ C (f z) := by
        rw [← mul_assoc, one_div_mul_cancel h0.ne', one_mul]
      rw [e] at h2
      rw [hW]
      unfold tierAt
      linarith
    have tW : (grow N m a b 0 0).Tame W := by
      rw [hW]
      exact tame_add (tame_mul_left t1 (1 / (2 * κ))) (tame_mul_left t2 (-1))
    have h3 := swing_nonneg hN hy ht (semi_boxRule_mono (N := N) (m := m) (a := a) (b := b)
      (p := 1 + 0) (q := 0) (k := 0) (by norm_num) le_rfl le_rfl hs tW mW)
    have h4 : ∀ g, (grow N m a b 0 0).semi s W g = 1 / (2 * κ) * heightMean N m a b s z g +
        -1 * (grow N m a b 0 0).semi s (tierAt κ C z) g := fun g ↦ by
      rw [hW]
      exact semi_lin t1 t2 _ _ s g
    unfold swing at h3 ⊢
    rw [h4, h4] at h3
    linarith
  · have h1 := (abs_le.1 (abs_swing_heightMean_le (m := m) (a := a) (b := b) (z := z) hN hs hy
      ht)).2
    have h2 := mul_le_mul_of_nonneg_left h1 k0.le
    refine (le_of_eq ?_).trans h2
    unfold swing
    ring

/-! ### Many places -/

theorem integral_sum {f : ℤ → ℝ → ℝ} {T : ℝ} (Z : Finset ℤ)
    (h : ∀ z ∈ Z, IntervalIntegrable (f z) MeasureTheory.volume 0 T) :
    IntervalIntegrable (fun s ↦ ∑ z ∈ Z, f z s) MeasureTheory.volume 0 T ∧
      ∑ z ∈ Z, ∫ s in (0 : ℝ)..T, f z s = ∫ s in (0 : ℝ)..T, ∑ z ∈ Z, f z s := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨intervalIntegrable_const, intervalIntegral.integral_zero.symm⟩
  | insert z Z hz ih =>
    have h1 := h z (mem_insert_self z Z)
    obtain ⟨h2, h3⟩ := ih fun w hw ↦ h w (mem_insert_of_mem hw)
    simp only [sum_insert hz]
    exact ⟨h1.add h2, by rw [h3, intervalIntegral.integral_add h1 h2]⟩

/-- **The losses for many places together.**  The number of places is at most `n`, and `n` occurs
only in the size of the box. -/
theorem sum_loss_le {T₀ : ℝ} (hC : Converges) (hab : b ≤ a) (n : ℕ) :
    ∃ M : ℕ, ∀ (L m : ℕ) (Z : Finset ℤ) (C κ T : ℝ) (Φ : Front → ℝ), InRange (L + 1) a b c →
      0 < κ → 0 ≤ T → T ≤ T₀ → #Z ≤ n →
      (∀ z ∈ Z, -((L + 1 : ℕ) : ℤ) ≤ z - M ∧ z + M ≤ ((L + 1 : ℕ) : ℤ)) →
      Monotone Φ → (∀ h, |Φ h| ≤ 1) → (Summable fun h ↦ boxWeight (L + 1) a b h * |Φ h|) →
      (∀ t, 0 ≤ t → Arched (L + 1) ((growBack (L + 1) m a b c 0).semi t Φ)) →
        ∑ z ∈ Z, loss (L + 1) m a b c T Φ (tierAt κ C z) ≤
          T * (c * ((Real.tanh a - Real.tanh b) / κ * ∑' h, boxWeight (L + 1) a b h * Φ h)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨M, hM⟩ := sum_push_le (a := a) (b := b) (ε := 2 / ((n : ℝ) + 1)) T₀ hab (by positivity)
  refine ⟨M, fun L m Z C κ T Φ hr hκ hT hT' hZn hZ mΦ bΦ sΦ aΦ ↦ ?_⟩
  obtain ⟨mass, hmass⟩ : ∃ q, q = ∑' h, boxWeight (L + 1) a b h * Φ h := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ q, q = cornerRate a b := ⟨_, rfl⟩
  have hc := hr.rate
  have hc' : 0 ≤ 1 + c := by linarith
  have h0 : 0 < 2 * κ := by positivity
  have k1 := fun (z : ℤ) ↦ loss_eq_push (m := m) (t := T) hC hr hT bΦ (goes_tierAt hκ C z)
  obtain ⟨i1, i2⟩ := integral_sum Z fun z _ ↦ (k1 z).1
  rw [sum_congr rfl fun z _ ↦ (k1 z).2, i2, ← hmass]
  have i3 : ∀ B : ℝ, IntervalIntegrable (fun _ ↦ B) MeasureTheory.volume 0 T := fun B ↦
    intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on hT i1
    (i3 (c * ((Real.tanh a - Real.tanh b) / κ * mass))) fun s hs ↦ ?_).trans (le_of_eq ?_)
  · have hs0 : 0 ≤ T - s := sub_nonneg.2 hs.2
    obtain ⟨U, hU⟩ : ∃ U, U = (growBack (L + 1) m a b c 0).semi (T - s) Φ := ⟨_, rfl⟩
    have mU : Monotone U := by
      rw [hU]
      exact semi_boxRule_mono hc hc' le_rfl hs0 (tame_of_bounded bΦ) mΦ
    have aU : Arched (L + 1) U := by
      rw [hU]
      exact aΦ _ hs0
    have sU : Summable fun h ↦ boxWeight (L + 1) a b h * |U h| := by
      rw [hU]
      exact (adjointRule (L + 1) m a b c (1 + c) 0 (T - s) 0 (fun _ ↦ 0) Φ hr.size hc hc' le_rfl
        hs0 (fun _ ↦ abs_zero.le) sΦ).1
    have eU : Real.exp (lam * (T - s)) * ∑' h, boxWeight (L + 1) a b h * U h = mass := by
      rw [hU, hmass, hlam, sum_boxWeight_semi hr.size hc hc' le_rfl hs0 sΦ, ← mul_assoc,
        ← Real.exp_add]
      have e : cornerRate a b * (T - s) + (c - (1 + c)) * cornerRate a b * (T - s) = 0 := by ring
      rw [e, Real.exp_zero, one_mul]
    rw [← hU, ← hlam]
    have h1 : ∑ z ∈ Z, ∑ y ∈ boxSites (L + 1),
        push (L + 1) a b y U ((grow (L + 1) m a b 0 0).semi s (tierAt κ C z)) ≤
          (Real.tanh a - Real.tanh b) / κ * ∑' h, boxWeight (L + 1) a b h * U h := by
      have h2 : ∑ z ∈ Z, ∑ y ∈ boxSites (L + 1),
          push (L + 1) a b y U ((grow (L + 1) m a b 0 0).semi s (tierAt κ C z)) ≤
            1 / (2 * κ) * ∑ z ∈ Z, ∑ y ∈ boxSites (L + 1),
              push (L + 1) a b y U (heightMean (L + 1) m a b s z) := by
        rw [mul_sum]
        refine sum_le_sum fun z _ ↦ ?_
        rw [mul_sum]
        exact sum_le_sum fun y hy ↦ push_tier_le hκ hr.size hs.1 hy mU sU C
      have h3 := hM s hs.1 (hs.2.trans hT') L m Z U hZ mU aU sU
      have h4 : 0 ≤ (Real.tanh a - Real.tanh b) * ∑' h, boxWeight (L + 1) a b h * U h := by
        rw [← sum_push_height hr.size sU]
        exact sum_nonneg fun y hy ↦ push_nonneg hr.size hy mU fun f g hfg ↦
          Int.cast_le.2 (Front.le_iff.1 hfg y)
      have h5 : 1 + (#Z : ℝ) * (2 / ((n : ℝ) + 1)) / 2 ≤ 2 := by
        have h6 : (#Z : ℝ) ≤ n + 1 := by
          have h7 : (#Z : ℝ) ≤ n := by exact_mod_cast hZn
          linarith
        have h8 : (#Z : ℝ) * (2 / ((n : ℝ) + 1)) / 2 = #Z / ((n : ℝ) + 1) := by ring
        rw [h8]
        have h9 := div_le_one_of_le₀ h6 hn.le
        linarith
      have h6 := h3.trans (mul_le_mul_of_nonneg_left h5 h4)
      have h7 := mul_le_mul_of_nonneg_left h6 (one_div_pos.2 h0).le
      refine h2.trans (h7.trans (le_of_eq ?_))
      have h8 : 1 / (2 * κ) = 1 / κ / 2 := by
        rw [div_div, mul_comm]
      rw [h8]
      ring
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (Real.exp_pos (lam * (T - s))).le)
    rw [← mul_sum]
    refine h2.trans (le_of_eq ?_)
    rw [← eU]
    ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-! ### Two places -/

/-- **The means of two functions after a time.**  They differ by at most the mean of the distance,
and the sum of that grows at the rate of the corner. -/
theorem semi_diff {G' : Front → ℝ} (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t)
    (hG : Goes G) (hG' : Goes G') :
    (∀ h, |(grow N m a b c 0).semi t G h - (grow N m a b c 0).semi t G' h| ≤
      (grow N m a b c 0).semi t (fun h ↦ |G h - G' h|) h) ∧
    HasSum (fun h ↦ boxWeight N a b h * (grow N m a b c 0).semi t (fun h ↦ |G h - G' h|) h)
      (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * |G h - G' h|) := by
  have hc := hr.rate
  have hc' : 0 ≤ 1 + c := by linarith
  have bD : ∀ h, |G h - G' h| ≤ 1 := fun h ↦ abs_le.2
    ⟨by linarith [hG.nonneg h, hG'.le_one h], by linarith [hG.le_one h, hG'.nonneg h]⟩
  have sD : Summable fun h ↦ boxWeight N a b h * |(|G h - G' h|)| := by
    refine (hG.diff (N := N) hG' hC hr.close).congr fun h ↦ ?_
    rw [abs_abs]
  have h1 : ∀ h, |(grow N m a b c 0).semi t G h - (grow N m a b c 0).semi t G' h| ≤
      (grow N m a b c 0).semi t (fun h ↦ |G h - G' h|) h := fun h ↦ by
    rw [← semi_sub hG.tame hG'.tame]
    exact abs_semi_le_semi_abs (boxRule_nonneg hc' hc le_rfl) ht bD h
  refine ⟨h1, ?_⟩
  have h2 := (adjointRule N m a b (1 + c) c 0 t 0 (fun _ ↦ 0) (fun h ↦ |G h - G' h|) hr.size hc' hc
    le_rfl ht (fun _ ↦ abs_zero.le) sD).1
  have h3 : Summable fun h ↦
      boxWeight N a b h * (grow N m a b c 0).semi t (fun h ↦ |G h - G' h|) h :=
    h2.congr fun h ↦ by rw [abs_of_nonneg ((abs_nonneg _).trans (h1 h))]
  have h4 := sum_boxWeight_semi (N := N) (m := m) (a := a) (b := b) (p := 1 + c) (q := c)
    (k := 0) hr.size hc' hc le_rfl ht sD
  have e : (1 + c - c) * cornerRate a b * t = cornerRate a b * t := by ring
  rw [e] at h4
  rw [← h4]
  exact h3.hasSum

/-- **For two functions at the end the losses differ by at most their mean distance.** -/
theorem loss_sub_le {G' : Front → ℝ} (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t)
    (hΦ : ∀ h, |Φ h| ≤ 1) (hG : Goes G) (hG' : Goes G') :
    loss N m a b c t Φ G - loss N m a b c t Φ G' ≤ 2 * (Real.exp (cornerRate a b * t) *
      ∑' h, boxWeight N a b h * |G h - G' h|) := by
  obtain ⟨r1, r2⟩ := semi_diff (m := m) hC hr.zero ht hG hG'
  obtain ⟨r3, r4⟩ := semi_diff (m := m) hC hr ht hG hG'
  obtain ⟨D, hD⟩ : ∃ D : Front → ℝ, D = fun h ↦ |G h - G' h| := ⟨_, rfl⟩
  rw [← hD] at r1 r2 r3 r4
  have s1 := (summable_loss (m := m) hC hr ht hG hΦ).hasSum
  have s2 := (summable_loss (m := m) hC hr ht hG' hΦ).hasSum
  have h5 := hasSum_le (fun h ↦ ?_) (s1.sub s2) (r2.add r4)
  · unfold loss
    refine h5.trans (le_of_eq ?_)
    ring
  · have w0 := weight_nonneg N a b h
    have h6 : Φ h * (lead N m a b c t G h - lead N m a b c t G' h) ≤
        (grow N m a b 0 0).semi t D h + (grow N m a b c 0).semi t D h := by
      have h7 : |lead N m a b c t G h - lead N m a b c t G' h| ≤
          (grow N m a b 0 0).semi t D h + (grow N m a b c 0).semi t D h := by
        have h8 := abs_le.1 (r1 h)
        have h9 := abs_le.1 (r3 h)
        unfold lead
        exact abs_le.2 ⟨by linarith [h8.1, h9.2], by linarith [h8.2, h9.1]⟩
      have h10 := mul_le_mul (hΦ h) h7 (abs_nonneg _) zero_le_one
      rw [← abs_mul, one_mul] at h10
      exact (le_abs_self _).trans h10
    have h11 := mul_le_mul_of_nonneg_left h6 w0
    refine (le_of_eq ?_).trans (h11.trans (le_of_eq ?_)) <;> ring

/-! ### The exponential function of the height at a site -/

/-- The function that covers the ramps at the site `x`. -/
noncomputable def capAt (d v : ℝ) (x : ℤ) (h : Front) : ℝ :=
  cap d v (h x)

theorem capAt_mono {d : ℝ} (hd : 0 ≤ d) (v : ℝ) (x : ℤ) : Monotone (capAt d v x) := fun _ _ hfg ↦
  cap_mono hd v (Int.cast_le.2 (Front.le_iff.1 hfg x))

theorem abs_capAt_le {d : ℝ} (hd : 0 ≤ d) (v : ℝ) (x : ℤ) (h : Front) : |capAt d v x h| ≤ 1 := by
  unfold capAt
  rw [abs_of_pos (cap_pos _ _ _)]
  exact cap_le_one hd _ _

theorem arched_capAt {d : ℝ} {x : ℤ} (hN : 0 < N) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : c * Real.exp (4 * d) ≤ 1 + c) (hx : x ∈ boxSites N) (v : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Arched N ((growBack N m a b c 0).semi t (capAt d v x)) :=
  boxHill m a b hN hc ht (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 (gentle_cap hd v) (sinks_cap hc hd h1 v)

/-- The ramp at `x` is covered. -/
theorem cover_tierAt {d : ℝ} (hκ : 0 < κ) (hd : 0 < d) (C : ℝ) (x : ℤ) :
    Monotone fun h ↦ coverFactor (d * κ) * capAt d (C + κ) x h - tierAt κ C x h := fun f g hfg ↦ by
  have h1 := cover_tier hκ hd C (Int.cast_le.2 (Front.le_iff.1 hfg x))
  rw [mul_sub] at h1
  have h2 : coverFactor (d * κ) * cap d (C + κ) (f x) - tier κ C (f x) ≤
      coverFactor (d * κ) * cap d (C + κ) (g x) - tier κ C (g x) := by linarith
  exact h2

/-! ### One box -/

/-- **The loss of two ramps in one box.**  The place `z` is compared with all places in `Z`. -/
theorem one_box {T₀ : ℝ} (hC : Converges) (hab : b < a) (n : ℕ) :
    ∃ M : ℕ, ∀ (L m : ℕ) (Z : Finset ℤ) (x z : ℤ) (C C' κ T δ : ℝ), InRange (L + 1) a b c →
      c * Real.exp (4 * (a - b)) ≤ 1 + c → 0 < κ → 0 ≤ T → T ≤ T₀ → #Z ≤ n → Z.Nonempty →
      (∀ z ∈ Z, -((L + 1 : ℕ) : ℤ) ≤ z - M ∧ z + M ≤ ((L + 1 : ℕ) : ℤ)) → x ∈ boxSites (L + 1) →
      (Summable fun h ↦ boxWeight (L + 1) a b h * |capAt (a - b) (C + κ) x h|) →
      (∀ z' ∈ Z, ∑' h, boxWeight (L + 1) a b h * |tierAt κ C' z h - tierAt κ C' z' h| ≤ δ) →
        loss (L + 1) m a b c T (tierAt κ C x) (tierAt κ C' z) ≤ coverFactor ((a - b) * κ) *
          (T * (c * ((Real.tanh a - Real.tanh b) / κ *
            ∑' h, boxWeight (L + 1) a b h * capAt (a - b) (C + κ) x h)) / #Z +
              2 * (Real.exp (cornerRate a b * T) * δ)) := by
  obtain ⟨M, hM⟩ := sum_loss_le (T₀ := T₀) (c := c) hC hab.le n
  refine ⟨M, fun L m Z x z C C' κ T δ hr hc4 hκ hT hT' hZn hZ0 hZ hx sΦ hδ ↦ ?_⟩
  have hd : 0 < a - b := sub_pos.2 hab
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = capAt (a - b) (C + κ) x := ⟨_, rfl⟩
  have mΦ : Monotone Φ := by
    rw [hΦ]
    exact capAt_mono hd.le _ x
  have bΦ : ∀ h, |Φ h| ≤ 1 := by
    rw [hΦ]
    exact abs_capAt_le hd.le _ x
  have aΦ : ∀ t, 0 ≤ t → Arched (L + 1) ((growBack (L + 1) m a b c 0).semi t Φ) := by
    rw [hΦ]
    exact arched_capAt hr.size hr.rate hd.le hc4 hx _
  have cΦ : Monotone fun h ↦ coverFactor ((a - b) * κ) * Φ h - tierAt κ C x h := by
    rw [hΦ]
    exact cover_tierAt hκ hd C x
  rw [← hΦ] at sΦ ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = T * (c * ((Real.tanh a - Real.tanh b) / κ *
    ∑' h, boxWeight (L + 1) a b h * Φ h)) := ⟨_, rfl⟩
  have h1 : ∑ z' ∈ Z, loss (L + 1) m a b c T Φ (tierAt κ C' z') ≤ S := by
    rw [hS]
    exact hM L m Z C' κ T Φ hr hκ hT hT' hZn hZ mΦ bΦ sΦ aΦ
  have h2 := loss_le_mul (m := m) (t := T) hC hr hT (goes_tierAt hκ C x).abs_le bΦ cΦ
    (goes_tierAt hκ C' z)
  rw [← hS]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (coverFactor_pos (mul_pos hd hκ)).le)
  have n0 : (0 : ℝ) < #Z := Nat.cast_pos.2 (card_pos.2 hZ0)
  have h3 : ∀ z' ∈ Z, loss (L + 1) m a b c T Φ (tierAt κ C' z) ≤
      loss (L + 1) m a b c T Φ (tierAt κ C' z') +
        2 * (Real.exp (cornerRate a b * T) * δ) := fun z' hz' ↦ by
    have h4 := loss_sub_le (m := m) hC hr hT bΦ (goes_tierAt hκ C' z) (goes_tierAt hκ C' z')
    have h5 := mul_le_mul_of_nonneg_left (hδ z' hz') (Real.exp_pos (cornerRate a b * T)).le
    linarith
  have h4 := sum_le_sum h3
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at h4
  have h5 : S / #Z + 2 * (Real.exp (cornerRate a b * T) * δ) =
      (S + #Z * (2 * (Real.exp (cornerRate a b * T) * δ))) / #Z := by
    rw [add_div, mul_div_cancel_left₀ _ n0.ne']
  rw [h5, le_div_iff₀ n0]
  linarith

end GroupApproximation.Growth.Exact
