import GroupApproximation.Growth.Exact.Statement
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# One height at a time decides the joint law: proofs

A function `f` of finitely many heights that is Lipschitz and vanishes outside a box does not
change if every height is clipped to the box.  So a large multiple of the sum of the clipped
heights, plus or minus `f`, is increasing.  For `P = (ℓ + f) w`, `N = (ℓ - f) w` and in the same
way `Q`, `N'` for `g`

`P Q + N N' = 2 ℓ ℓ' w w' + 2 w w' f g`,   `P N' + N Q = 2 ℓ ℓ' w w' - 2 w w' f g`,

and the difference of the two measures is nonnegative on every product on the left.  Hence the
difference of the means of `f g` is at most that of `ℓ ℓ'`, which is a sum over pairs of single
heights. The idea is that of C. M. Newman, Comm. Math. Phys. 74 (1980).
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Exact

variable {ι κ : Type}

/-! ### Clipping to `[-K, K]` -/

/-- The number in `[-K, K]` that is nearest to `x`. -/
noncomputable def clip (K x : ℝ) : ℝ :=
  max (-K) (min K x)

theorem clip_mono (K : ℝ) : Monotone (clip K) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min le_rfl h)

theorem abs_clip_sub_le (K x y : ℝ) : |clip K x - clip K y| ≤ |x - y| := by
  have h1 : LipschitzWith 1 (clip K) := (LipschitzWith.id.const_min K).const_max (-K)
  have h2 := h1.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h2

theorem clip_of_abs_lt {K x : ℝ} (h : |x| < K) : clip K x = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [clip, min_eq_right h2.le, max_eq_right h1.le]

theorem clip_of_le {K x : ℝ} (hK : 0 < K) (h : K ≤ x) : clip K x = K := by
  rw [clip, min_eq_left h, max_eq_right (by linarith)]

theorem clip_of_le_neg {K x : ℝ} (hK : 0 < K) (h : x ≤ -K) : clip K x = -K := by
  rw [clip, min_eq_right (by linarith), max_eq_left h]

theorem climbs_ramp [Fintype ι] {K : ℝ} (hK : 0 < K) (i : ι) :
    Climbs K fun z : ι → ℝ ↦ ramp K (z i) where
  mono x y h := by
    have h0 : 0 < 2 * K := by linarith
    have h1 : clip K (x i) ≤ clip K (y i) := clip_mono K (h i)
    change (clip K (x i) + K) / (2 * K) ≤ (clip K (y i) + K) / (2 * K)
    exact (div_le_div_iff_of_pos_right h0).2 (by linarith)
  lipschitz := by
    have h0 : 0 < 2 * K := by linarith
    refine ⟨⟨(2 * K)⁻¹, (inv_pos.2 h0).le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change |(clip K (x i) + K) / (2 * K) - (clip K (y i) + K) / (2 * K)| ≤ (2 * K)⁻¹ * dist x y
    have e : (clip K (x i) + K) / (2 * K) - (clip K (y i) + K) / (2 * K) =
        (2 * K)⁻¹ * (clip K (x i) - clip K (y i)) := by ring
    have h1 : |x i - y i| ≤ dist x y := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y i
    rw [e, abs_mul, abs_of_pos (inv_pos.2 h0)]
    exact mul_le_mul_of_nonneg_left ((abs_clip_sub_le K _ _).trans h1) (inv_pos.2 h0).le
  nonneg z := by
    have h1 : -K ≤ clip K (z i) := le_max_left _ _
    change 0 ≤ (clip K (z i) + K) / (2 * K)
    exact div_nonneg (by linarith) (by linarith)
  le_one z := by
    have h1 : clip K (z i) ≤ K := max_le (by linarith) (min_le_left _ _)
    have h0 : 0 < 2 * K := by linarith
    change (clip K (z i) + K) / (2 * K) ≤ 1
    exact (div_le_one h0).2 (by linarith)
  top z h := by
    have h1 : clip K (z i) + K = 2 * K := by
      rw [clip_of_le hK (h i)]
      ring
    have h0 : 0 < 2 * K := by linarith
    change (clip K (z i) + K) / (2 * K) = 1
    rw [h1, div_self h0.ne']
  bot z h := by
    have h1 : clip K (z i) + K = 0 := by
      rw [clip_of_le_neg hK (h i)]
      ring
    change (clip K (z i) + K) / (2 * K) = 0
    rw [h1, zero_div]

/-! ### A bump on top of a sum of ramps -/

section Bump

variable [Fintype ι] {K L : ℝ} {f : (ι → ℝ) → ℝ}

theorem Bump.apply_clip (hK : 0 < K) (hf : Bump K L f) (x : ι → ℝ) :
    f (fun i ↦ clip K (x i)) = f x := by
  by_cases h : ∃ i, K ≤ |x i|
  · rw [hf.zero x h]
    obtain ⟨i, hi⟩ := h
    have h2 : |clip K (x i)| = K := by
      rcases le_abs.1 hi with h1 | h1
      · rw [clip_of_le hK h1, abs_of_pos hK]
      · rw [clip_of_le_neg hK (by linarith), abs_neg, abs_of_pos hK]
    exact hf.zero _ ⟨i, h2.ge⟩
  · have h1 : ∀ i, |x i| < K := fun i ↦ not_le.1 fun hi ↦ h ⟨i, hi⟩
    exact congrArg f (funext fun i ↦ clip_of_abs_lt (h1 i))

theorem Bump.continuous (hf : Bump K L f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : ι → ℝ ↦ L * ∑ i, |y i - x i| := by fun_prop
  have h0 : Tendsto (fun y : ι → ℝ ↦ L * ∑ i, |y i - x i|) (𝓝 x) (𝓝 0) := by
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ hf.lip y x) h0

theorem Bump.neg (hf : Bump K L f) : Bump K L fun z ↦ -f z where
  lip x y := by
    have e : -f x - -f y = -(f x - f y) := by ring
    change |-f x - -f y| ≤ _
    rw [e, abs_neg]
    exact hf.lip x y
  zero x h := by
    have e := hf.zero x h
    change -f x = 0
    rw [e, neg_zero]

theorem bump_zero (hL : 0 < L) : Bump (ι := ι) K L fun _ ↦ 0 where
  lip x y := by
    change |(0 : ℝ) - 0| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg hL.le (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  zero _ _ := rfl

/-- A multiple of the sum of the clipped heights plus `f`, brought to values in `[0, 1]`. -/
noncomputable def onRamps (K L : ℝ) (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  (L * ∑ i, (clip K (z i) + K) + f z) * (2 * K * L * Fintype.card ι)⁻¹

variable [Nonempty ι]

theorem width_pos (hK : 0 < K) (hL : 0 < L) : 0 < 2 * K * L * (Fintype.card ι : ℝ) :=
  mul_pos (mul_pos (mul_pos two_pos hK) hL) (Nat.cast_pos.2 Fintype.card_pos)

theorem Bump.climbs (hK : 0 < K) (hL : 0 < L) (hf : Bump K L f) : Climbs K (onRamps K L f) := by
  have hd : 0 < 2 * K * L * (Fintype.card ι : ℝ) := width_pos hK hL
  have mono : Monotone (onRamps K L f) := by
    intro x y hxy
    have h1 : f (fun i ↦ clip K (x i)) - f (fun i ↦ clip K (y i)) ≤
        L * ∑ i, |clip K (x i) - clip K (y i)| := (abs_le.1 (hf.lip _ _)).2
    rw [hf.apply_clip hK, hf.apply_clip hK] at h1
    have h2 : ∑ i, |clip K (x i) - clip K (y i)| =
        ∑ i, (clip K (y i) + K) - ∑ i, (clip K (x i) + K) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (clip_mono K (hxy i)))]
      ring
    rw [h2, mul_sub] at h1
    change (L * ∑ i, (clip K (x i) + K) + f x) * (2 * K * L * Fintype.card ι)⁻¹ ≤
      (L * ∑ i, (clip K (y i) + K) + f y) * (2 * K * L * Fintype.card ι)⁻¹
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hd.le)
  have top : ∀ z, (∀ i, K ≤ z i) → onRamps K L f z = 1 := by
    intro z hz
    have e : ∀ i ∈ (Finset.univ : Finset ι), clip K (z i) + K = 2 * K := fun i _ ↦ by
      rw [clip_of_le hK (hz i)]
      ring
    have h1 : f z = 0 := hf.zero z ⟨Classical.arbitrary ι, (hz _).trans (le_abs_self _)⟩
    have h2 : L * (Fintype.card ι * (2 * K)) + 0 = 2 * K * L * (Fintype.card ι : ℝ) := by ring
    rw [onRamps, Finset.sum_congr rfl e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, h2,
      mul_inv_cancel₀ hd.ne']
  have bot : ∀ z, (∀ i, z i ≤ -K) → onRamps K L f z = 0 := by
    intro z hz
    have e : ∀ i ∈ (Finset.univ : Finset ι), clip K (z i) + K = 0 := fun i _ ↦ by
      rw [clip_of_le_neg hK (hz i)]
      ring
    have h1 : f z = 0 :=
      hf.zero z ⟨Classical.arbitrary ι, (le_neg.1 (hz _)).trans (neg_le_abs _)⟩
    rw [onRamps, Finset.sum_eq_zero e, h1, mul_zero, add_zero, zero_mul]
  refine ⟨mono, ?_, fun z ↦ ?_, fun z ↦ ?_, top, bot⟩
  · have hB : 0 ≤ 2 * L * (Fintype.card ι : ℝ) * (2 * K * L * Fintype.card ι)⁻¹ :=
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (inv_nonneg.2 hd.le)
    refine ⟨⟨_, hB⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change |(L * ∑ i, (clip K (x i) + K) + f x) * (2 * K * L * Fintype.card ι)⁻¹ -
      (L * ∑ i, (clip K (y i) + K) + f y) * (2 * K * L * Fintype.card ι)⁻¹| ≤
        2 * L * (Fintype.card ι : ℝ) * (2 * K * L * Fintype.card ι)⁻¹ * dist x y
    have h1 : ∀ i, |x i - y i| ≤ dist x y := fun i ↦ by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y i
    have h2 : ∑ i, |x i - y i| ≤ Fintype.card ι * dist x y := by
      refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 := abs_le.1 ((hf.lip x y).trans (mul_le_mul_of_nonneg_left h2 hL.le))
    have h4 : |∑ i, (clip K (x i) + K) - ∑ i, (clip K (y i) + K)| ≤
        Fintype.card ι * dist x y := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans h2)
      rw [add_sub_add_right_eq_sub]
      exact abs_clip_sub_le K _ _
    have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h4).1 hL.le
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h4).2 hL.le
    have e : (L * ∑ i, (clip K (x i) + K) + f x) * (2 * K * L * Fintype.card ι)⁻¹ -
        (L * ∑ i, (clip K (y i) + K) + f y) * (2 * K * L * Fintype.card ι)⁻¹ =
          (L * (∑ i, (clip K (x i) + K) - ∑ i, (clip K (y i) + K)) + (f x - f y)) *
            (2 * K * L * Fintype.card ι)⁻¹ := by ring
    have h7 : |L * (∑ i, (clip K (x i) + K) - ∑ i, (clip K (y i) + K)) + (f x - f y)| ≤
        2 * L * Fintype.card ι * dist x y :=
      abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 hd.le)]
    calc _ ≤ 2 * L * Fintype.card ι * dist x y * (2 * K * L * Fintype.card ι)⁻¹ :=
          mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 hd.le)
      _ = _ := by ring
  · have h1 : (fun i ↦ min (z i) (-K)) ≤ z := fun i ↦ min_le_left _ _
    have h2 := mono h1
    rwa [bot (fun i ↦ min (z i) (-K)) fun i ↦ min_le_right _ _] at h2
  · have h1 : z ≤ fun i ↦ max (z i) K := fun i ↦ le_max_left _ _
    have h2 := mono h1
    rwa [top (fun i ↦ max (z i) K) fun i ↦ le_max_right _ _] at h2

theorem onRamps_zero (hK : 0 < K) (hL : 0 < L) (z : ι → ℝ) :
    onRamps K L (fun _ ↦ 0) z = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ramp K (z i) := by
  have hd : 0 < 2 * K * L * (Fintype.card ι : ℝ) := width_pos hK hL
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK' : 2 * K ≠ 0 := (mul_pos two_pos hK).ne'
  have e : ∑ i, ramp K (z i) = (∑ i, (clip K (z i) + K)) / (2 * K) := by
    rw [Finset.sum_div]
    rfl
  rw [e, onRamps, mul_inv_eq_iff_eq_mul₀ hd.ne']
  have h1 : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 := inv_mul_cancel₀ hn
  have h2 := div_mul_cancel₀ (∑ i, (clip K (z i) + K)) hK'
  calc L * ∑ i, (clip K (z i) + K) + 0
      = 1 * ((∑ i, (clip K (z i) + K)) / (2 * K) * (2 * K)) * L := by
        rw [h2]
        ring
    _ = (Fintype.card ι : ℝ)⁻¹ * ((∑ i, (clip K (z i) + K)) / (2 * K)) *
          (2 * K * L * Fintype.card ι) := by
        rw [← h1]
        ring

end Bump

/-! ### Means of products -/

section Means

variable [Fintype ι] [Fintype κ] {K : ℝ} {a : (ι → ℝ) × (κ → ℝ) → ℝ}
  {ρ : Measure ((ι → ℝ) × (κ → ℝ))}

/-- The two functions with a bump up and the two with a bump down. -/
theorem onRamps_add (K L M : ℝ) (f : (ι → ℝ) → ℝ) (g : (κ → ℝ) → ℝ) (p : (ι → ℝ) × (κ → ℝ)) :
    onRamps K L f p.1 * onRamps K M g p.2 +
      onRamps K L (fun z ↦ -f z) p.1 * onRamps K M (fun z ↦ -g z) p.2 =
        2 * (onRamps K L (fun _ ↦ 0) p.1 * onRamps K M (fun _ ↦ 0) p.2) +
          2 * (2 * K * L * (Fintype.card ι : ℝ))⁻¹ * (2 * K * M * (Fintype.card κ : ℝ))⁻¹ *
            (f p.1 * g p.2) := by
  simp only [onRamps]
  ring

/-- Two products of increasing functions, compared with twice a third one. -/
theorem integral_eq_of_split
    (h : ∀ F G, Climbs K F → Climbs K G → Integrable (fun p ↦ F p.1 * G p.2 - a p) ρ)
    {F₁ F₂ F₀ : (ι → ℝ) → ℝ} {G₁ G₂ G₀ : (κ → ℝ) → ℝ} (hF₁ : Climbs K F₁) (hG₁ : Climbs K G₁)
    (hF₂ : Climbs K F₂) (hG₂ : Climbs K G₂) (hF₀ : Climbs K F₀) (hG₀ : Climbs K G₀)
    {u : (ι → ℝ) × (κ → ℝ) → ℝ}
    (e : ∀ p, F₁ p.1 * G₁ p.2 + F₂ p.1 * G₂ p.2 = 2 * (F₀ p.1 * G₀ p.2) + u p) :
    ∫ p, u p ∂ρ = pairMean a ρ F₁ G₁ + pairMean a ρ F₂ G₂ - 2 * pairMean a ρ F₀ G₀ := by
  have h1 := h F₁ G₁ hF₁ hG₁
  have h2 := h F₂ G₂ hF₂ hG₂
  have h0 := h F₀ G₀ hF₀ hG₀
  have e' : u = fun p ↦ (F₁ p.1 * G₁ p.2 - a p) + (F₂ p.1 * G₂ p.2 - a p) -
      2 * (F₀ p.1 * G₀ p.2 - a p) := by
    funext p
    linarith [e p]
  have i1 : ∫ p, ((F₁ p.1 * G₁ p.2 - a p) + (F₂ p.1 * G₂ p.2 - a p)) ∂ρ =
      pairMean a ρ F₁ G₁ + pairMean a ρ F₂ G₂ := integral_add h1 h2
  have i2 : ∫ p, 2 * (F₀ p.1 * G₀ p.2 - a p) ∂ρ = 2 * pairMean a ρ F₀ G₀ :=
    integral_const_mul 2 _
  have i3 : ∫ p, ((F₁ p.1 * G₁ p.2 - a p) + (F₂ p.1 * G₂ p.2 - a p) -
      2 * (F₀ p.1 * G₀ p.2 - a p)) ∂ρ =
      ∫ p, ((F₁ p.1 * G₁ p.2 - a p) + (F₂ p.1 * G₂ p.2 - a p)) ∂ρ -
        ∫ p, 2 * (F₀ p.1 * G₀ p.2 - a p) ∂ρ := integral_sub (h1.add h2) (h0.const_mul 2)
  exact (congrArg (fun F : (ι → ℝ) × (κ → ℝ) → ℝ ↦ ∫ p, F p ∂ρ) e').trans
    (i3.trans (by rw [i1, i2]))

variable [Nonempty ι] [Nonempty κ]

/-- If the means of products of increasing functions exist, so do those of products of bumps. -/
theorem Bump.integrable_mul {L M : ℝ} (hK : 0 < K) (hL : 0 < L) (hM : 0 < M)
    (h : ∀ F G, Climbs K F → Climbs K G → Integrable (fun p ↦ F p.1 * G p.2 - a p) ρ)
    {f : (ι → ℝ) → ℝ} {g : (κ → ℝ) → ℝ} (hf : Bump K L f) (hg : Bump K M g) :
    Integrable (fun p ↦ f p.1 * g p.2) ρ := by
  have h1 := h _ _ (hf.climbs hK hL) (hg.climbs hK hM)
  have h2 := h _ _ (hf.neg.climbs hK hL) (hg.neg.climbs hK hM)
  have h0 := h _ _ ((bump_zero (ι := ι) (K := K) hL).climbs hK hL)
    ((bump_zero (ι := κ) (K := K) hM).climbs hK hM)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (2 * K * L * (Fintype.card ι : ℝ))⁻¹ *
    (2 * K * M * (Fintype.card κ : ℝ))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos (mul_pos two_pos (inv_pos.2 (width_pos hK hL))) (inv_pos.2 (width_pos hK hM))
  refine (((h1.add h2).sub (h0.const_mul 2)).const_mul c⁻¹).congr
    (Eventually.of_forall fun p ↦ ?_)
  have e := onRamps_add K L M f g p
  rw [← hc] at e
  have e2 : onRamps K L f p.1 * onRamps K M g p.2 - a p +
      (onRamps K L (fun z ↦ -f z) p.1 * onRamps K M (fun z ↦ -g z) p.2 - a p) -
        2 * (onRamps K L (fun _ ↦ 0) p.1 * onRamps K M (fun _ ↦ 0) p.2 - a p) =
          c * (f p.1 * g p.2) := by linarith
  exact (congrArg (fun t : ℝ ↦ c⁻¹ * t) e2).trans (inv_mul_cancel_left₀ hc0.ne' _)

/-- For the sums of ramps the mean is the average over all pairs of single heights. -/
theorem pairMean_onRamps_zero {L M : ℝ} (hK : 0 < K) (hL : 0 < L) (hM : 0 < M)
    (h : ∀ F G, Climbs K F → Climbs K G → Integrable (fun p ↦ F p.1 * G p.2 - a p) ρ) :
    pairMean a ρ (onRamps K L fun _ ↦ 0) (onRamps K M fun _ ↦ 0) =
      (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
        ∑ i, ∑ j, pairMean a ρ (fun z ↦ ramp K (z i)) (fun z ↦ ramp K (z j)) := by
  have hn : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hm : (Fintype.card κ : ℝ)⁻¹ * Fintype.card κ = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hr : ∀ i j, Integrable
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ ramp K (p.1 i) * ramp K (p.2 j) - a p) ρ := fun i j ↦
    h _ _ (climbs_ramp hK i) (climbs_ramp hK j)
  have e : ∀ p : (ι → ℝ) × (κ → ℝ),
      onRamps K L (fun _ ↦ 0) p.1 * onRamps K M (fun _ ↦ 0) p.2 - a p =
        (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ∑ j, (ramp K (p.1 i) * ramp K (p.2 j) - a p) := by
    intro p
    have h1 : ∑ i, ∑ j, (ramp K (p.1 i) * ramp K (p.2 j) - a p) =
        (∑ i, ramp K (p.1 i)) * (∑ j, ramp K (p.2 j)) -
          Fintype.card ι * (Fintype.card κ * a p) := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
        (Fintype.card ι * (Fintype.card κ * a p)) = a p := by
      calc _ = ((Fintype.card ι : ℝ)⁻¹ * Fintype.card ι) *
            ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * a p := by ring
        _ = a p := by rw [hn, hm, one_mul, one_mul]
    rw [onRamps_zero hK hL, onRamps_zero hK hM, h1, mul_sub, h2]
    ring
  calc pairMean a ρ (onRamps K L fun _ ↦ 0) (onRamps K M fun _ ↦ 0)
      = ∫ p, (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ∑ j, (ramp K (p.1 i) * ramp K (p.2 j) - a p) ∂ρ :=
        congrArg (fun F : (ι → ℝ) × (κ → ℝ) → ℝ ↦ ∫ p, F p ∂ρ) (funext e)
    _ = (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
          ∫ p, ∑ i, ∑ j, (ramp K (p.1 i) * ramp K (p.2 j) - a p) ∂ρ := integral_const_mul _ _
    _ = (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ∫ p, ∑ j, (ramp K (p.1 i) * ramp K (p.2 j) - a p) ∂ρ :=
        congrArg _ (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hr i j)
    _ = (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
          ∑ i, ∑ j, pairMean a ρ (fun z ↦ ramp K (z i)) (fun z ↦ ramp K (z j)) :=
        congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hr i j)

end Means

/-! ### The three theorems -/

theorem onePointBound : OnePointBound := by
  intro ι κ _ _ _ _ K L M a ρ₀ ρ₁ f g hK hL hM h hf hg
  have cP := hf.climbs hK hL
  have cN := hf.neg.climbs hK hL
  have cO := (bump_zero (ι := ι) (K := K) hL).climbs hK hL
  have cQ := hg.climbs hK hM
  have cR := hg.neg.climbs hK hM
  have cS := (bump_zero (ι := κ) (K := K) hM).climbs hK hM
  have hv : 0 < 2 * K * L * (Fintype.card ι : ℝ) := width_pos hK hL
  have hw : 0 < 2 * K * M * (Fintype.card κ : ℝ) := width_pos hK hM
  set v : ℝ := 2 * K * L * (Fintype.card ι : ℝ) with hv'
  set w : ℝ := 2 * K * M * (Fintype.card κ : ℝ) with hw'
  have e1 : ∀ p : (ι → ℝ) × (κ → ℝ), onRamps K L f p.1 * onRamps K M g p.2 +
      onRamps K L (fun z ↦ -f z) p.1 * onRamps K M (fun z ↦ -g z) p.2 =
        2 * (onRamps K L (fun _ ↦ 0) p.1 * onRamps K M (fun _ ↦ 0) p.2) +
          2 * v⁻¹ * w⁻¹ * (f p.1 * g p.2) := fun p ↦ by
    rw [hv', hw']
    exact onRamps_add K L M f g p
  have e2 : ∀ p : (ι → ℝ) × (κ → ℝ), onRamps K L f p.1 * onRamps K M (fun z ↦ -g z) p.2 +
      onRamps K L (fun z ↦ -f z) p.1 * onRamps K M g p.2 =
        2 * (onRamps K L (fun _ ↦ 0) p.1 * onRamps K M (fun _ ↦ 0) p.2) +
          -(2 * v⁻¹ * w⁻¹) * (f p.1 * g p.2) := fun p ↦ by
    simp only [onRamps, ← hv', ← hw']
    ring
  have a1 := integral_eq_of_split h.int₀ cP cQ cN cR cO cS e1
  have a2 := integral_eq_of_split h.int₁ cP cQ cN cR cO cS e1
  have a3 := integral_eq_of_split h.int₀ cP cR cN cQ cO cS e2
  have a4 := integral_eq_of_split h.int₁ cP cR cN cQ cO cS e2
  rw [integral_const_mul] at a1 a2 a3 a4
  have b1 := h.le _ _ cP cQ
  have b2 := h.le _ _ cN cR
  have b3 := h.le _ _ cP cR
  have b4 := h.le _ _ cN cQ
  have o1 := pairMean_onRamps_zero hK hL hM h.int₀
  have o2 := pairMean_onRamps_zero hK hL hM h.int₁
  have o3 : pairMean a ρ₀ (onRamps K L fun _ ↦ 0) (onRamps K M fun _ ↦ 0) -
      pairMean a ρ₁ (onRamps K L fun _ ↦ 0) (onRamps K M fun _ ↦ 0) =
        (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * onePoint K a ρ₀ ρ₁ := by
    rw [o1, o2, ← mul_sub, onePoint]
    simp only [Finset.sum_sub_distrib]
  set X₀ := ∫ p, f p.1 * g p.2 ∂ρ₀
  set X₁ := ∫ p, f p.1 * g p.2 ∂ρ₁
  have c1 : v⁻¹ * w⁻¹ * (X₀ - X₁) ≤
      (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * onePoint K a ρ₀ ρ₁ := by
    linarith
  have c2 : -((Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * onePoint K a ρ₀ ρ₁) ≤
      v⁻¹ * w⁻¹ * (X₀ - X₁) := by
    linarith
  have c3 : |v⁻¹ * w⁻¹ * (X₀ - X₁)| ≤
      (Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * onePoint K a ρ₀ ρ₁ := abs_le.2 ⟨c2, c1⟩
  have hvw : 0 < v⁻¹ * w⁻¹ := mul_pos (inv_pos.2 hv) (inv_pos.2 hw)
  rw [abs_mul, abs_of_pos hvw] at c3
  have hn : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hm : (Fintype.card κ : ℝ)⁻¹ * Fintype.card κ = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  calc |X₀ - X₁| = v * w * (v⁻¹ * w⁻¹ * |X₀ - X₁|) := by
        rw [← mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ hw.ne', one_mul,
          one_mul]
    _ ≤ v * w * ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ * onePoint K a ρ₀ ρ₁) :=
        mul_le_mul_of_nonneg_left c3 (mul_pos hv hw).le
    _ = 4 * K ^ 2 * L * M * ((Fintype.card ι : ℝ)⁻¹ * Fintype.card ι) *
          ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * onePoint K a ρ₀ ρ₁ := by
        rw [hv', hw']
        ring
    _ = 4 * K ^ 2 * L * M * onePoint K a ρ₀ ρ₁ := by
        rw [hn, hm, mul_one, mul_one]

theorem onePointDecides : OnePointDecides := by
  intro α ι κ _ _ _ _ l K L M a ρ₀ ρ₁ f g hK hL hM h hf hg hlim
  have h1 := hlim.const_mul (4 * K ^ 2 * L * M)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' (h.mono fun t ht ↦ ?_) h1
  rw [Real.norm_eq_abs]
  exact onePointBound hK hL hM ht hf hg

theorem largeRateDecides : LargeRateDecides := by
  intro J r j hJ hr h0 h1 c hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_
  · filter_upwards [hr.eventually_ge_atTop c] with T hT
    exact hJ T (Set.mem_Ici.2 hc) (Set.mem_Ici.2 (hc.trans hT)) hT
  · exact Eventually.of_forall fun T ↦ hJ T (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc) hc

end GroupApproximation.Growth.Exact
