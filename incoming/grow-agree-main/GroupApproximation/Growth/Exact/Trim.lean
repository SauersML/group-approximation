import GroupApproximation.Growth.Exact.Mirror
import GroupApproximation.Growth.Law.CornerWeights
import GroupApproximation.Growth.Variance.Tail

/-!
# Test functions that depend only on a bounded part of the heights

A test function of several heights is constant if all heights are large, or if all are very
negative, but it can vary anywhere if the heights are far from each other.  Here every height is
replaced by the nearest number between `-k` and `k` (`trim`).

* `cover_trim`: afterwards the test function is covered by the ramps of the single heights.
* `trim_far`: it changes only if a height is far from the centre and another one far from it.
* `mass_far`: fronts with this property have little mass, for all slopes `a ≠ b`.
* `trim_mass_le`: so the mean change is at most `exp (-2 * |a - b| * k)` times a constant times `ρ`.
* `boxJ_trim_le`: and `J` for several times changes by at most the sum of these changes.
-/

set_option autoImplicit false

open Finset
open scoped NNReal

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance
open Law (onFront onFronts atEnd)

/-! ### Cutting off the heights -/

section Trim

variable {S : Type} [Fintype S] {k K α C : ℝ} {z w : S → ℝ} {Φ : (S → ℝ) → ℝ}

/-- All heights cut off at `-k` and at `k`. -/
noncomputable def trim (k : ℝ) (z : S → ℝ) (x : S) : ℝ :=
  min (max (z x) (-k)) k

omit [Fintype S] in
theorem trim_eq (hk : 0 < k) (z : S → ℝ) (x : S) : trim k z x = 2 * k * tier k 0 (z x) - k := by
  rw [two_mul_tier hk, zero_sub, zero_add]
  unfold trim
  ring

omit [Fintype S] in
theorem trim_mono (hk : 0 < k) (h : z ≤ w) (x : S) : trim k z x ≤ trim k w x := by
  rw [trim_eq hk z, trim_eq hk w]
  have h1 := mul_le_mul_of_nonneg_left (tier_step hk 0 (h x)).1 (by positivity : 0 ≤ 2 * k)
  linarith

omit [Fintype S] in
theorem trim_self (h : ∀ x, |z x| ≤ k) : trim k z = z := by
  funext x
  have h1 := abs_le.1 (h x)
  unfold trim
  rw [max_eq_left h1.1, min_eq_left h1.2]

omit [Fintype S] in
theorem le_trim (hK : K ≤ k) {x : S} (h : K ≤ z x) : K ≤ trim k z x :=
  le_min (h.trans (le_max_left _ _)) hK

omit [Fintype S] in
theorem trim_le (hK : K ≤ k) {x : S} (h : z x ≤ -K) : trim k z x ≤ -K :=
  (min_le_left _ _).trans (max_le h (neg_le_neg hK))

theorem isTest_trim (hk : 0 < k) (hK : K ≤ k) (hΦ : Law.IsTest Φ)
    (h1 : ∀ z, (∀ s, K ≤ z s) → Φ z = 1) (h0 : ∀ z, (∀ s, z s ≤ -K) → Φ z = 0) :
    Law.IsTest fun z ↦ Φ (trim k z) := by
  obtain ⟨L, hL⟩ := hΦ.lipschitz
  refine ⟨fun z w h ↦ hΦ.mono fun x ↦ trim_mono hk h x, fun z ↦ hΦ.nonneg _, fun z ↦ hΦ.le_one _,
    ⟨L, LipschitzWith.of_dist_le_mul fun z w ↦ (hL.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left ((dist_pi_le_iff dist_nonneg).2 fun x ↦ ?_) L.coe_nonneg)⟩,
    ⟨K, fun z hz ↦ h1 _ fun s ↦ le_trim hK (hz s), fun z hz ↦ h0 _ fun s ↦ trim_le hK (hz s)⟩⟩
  have h2 := ((LipschitzWith.id (α := ℝ)).max_const (-k)).min_const k
  have h3 := h2.dist_le_mul (z x) (w x)
  rw [NNReal.coe_one, one_mul] at h3
  exact le_trans h3 (dist_le_pi_dist z w x)

/-- **The ramps of the single heights cover the test function.** -/
theorem cover_trim {L : ℝ≥0} (hk : 0 < k) (hL : LipschitzWith L Φ) (hC : L * (2 * k) ≤ C)
    (h : z ≤ w) : Φ (trim k w) - Φ (trim k z) ≤
      C * (∑ x, tier k 0 (w x) - ∑ x, tier k 0 (z x)) := by
  have h1 := hL.dist_le_mul (trim k w) (trim k z)
  have h2 : dist (trim k w) (trim k z) ≤ ∑ x, (trim k w x - trim k z x) := by
    refine (dist_pi_le_iff (sum_nonneg fun x _ ↦ sub_nonneg.2 (trim_mono hk h x))).2 fun x ↦ ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (trim_mono hk h x))]
    exact single_le_sum (f := fun x ↦ trim k w x - trim k z x)
      (fun x _ ↦ sub_nonneg.2 (trim_mono hk h x)) (mem_univ x)
  have h3 : ∑ x, (trim k w x - trim k z x) =
      2 * k * (∑ x, tier k 0 (w x) - ∑ x, tier k 0 (z x)) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [trim_eq hk, trim_eq hk]
    ring
  have h4 : 0 ≤ ∑ x, tier k 0 (w x) - ∑ x, tier k 0 (z x) :=
    sub_nonneg.2 (sum_le_sum fun x _ ↦ (tier_step hk 0 (h x)).1)
  have h5 := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
  have h6 := mul_le_mul_of_nonneg_right hC h4
  rw [Real.dist_eq] at h1
  rw [h3] at h5
  have h7 := (le_abs_self _).trans h1
  have h8 : (L : ℝ) * (2 * k * (∑ x, tier k 0 (w x) - ∑ x, tier k 0 (z x))) =
      L * (2 * k) * (∑ x, tier k 0 (w x) - ∑ x, tier k 0 (z x)) := by ring
  exact h7.trans (h5.trans (h8.le.trans h6))

/-- **Where the function changes**, a height is far from the centre and another one far from it. -/
theorem trim_far (hα : 0 ≤ α) (hK : K ≤ k) (hΦ : Law.IsTest Φ)
    (h1 : ∀ z, (∀ s, K ≤ z s) → Φ z = 1) (h0 : ∀ z, (∀ s, z s ≤ -K) → Φ z = 0) (z : S → ℝ) :
    |Φ z - Φ (trim k z)| ≤ Real.exp (2 * α * K - α * k) *
      ∑ x, ∑ y, Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|) := by
  have pos : ∀ x y, 0 ≤ Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|) :=
    fun x y ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  by_cases he : Φ z = Φ (trim k z)
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ pos x y)
  obtain ⟨x, hx⟩ : ∃ x, k < |z x| := by
    by_contra hn
    exact he (by rw [trim_self fun x ↦ not_lt.1 fun h ↦ hn ⟨x, h⟩])
  obtain ⟨y, hy⟩ : ∃ y, |z x| - K ≤ |z y - z x| := by
    rcases le_total 0 (z x) with h2 | h2
    · obtain ⟨y, hy⟩ : ∃ y, z y < K := by
        by_contra hn
        have hn' : ∀ s, K ≤ z s := fun s ↦ not_lt.1 fun h ↦ hn ⟨s, h⟩
        exact he (by rw [h1 z hn', h1 _ fun s ↦ le_trim hK (hn' s)])
      refine ⟨y, ?_⟩
      rw [abs_of_nonneg h2]
      have h3 := neg_abs_le (z y - z x)
      linarith
    · obtain ⟨y, hy⟩ : ∃ y, -K < z y := by
        by_contra hn
        have hn' : ∀ s, z s ≤ -K := fun s ↦ not_lt.1 fun h ↦ hn ⟨s, h⟩
        exact he (by rw [h0 z hn', h0 _ fun s ↦ trim_le hK (hn' s)])
      refine ⟨y, ?_⟩
      rw [abs_of_nonpos h2]
      have h3 := le_abs_self (z y - z x)
      linarith
  have h4 : Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|) ≤
      ∑ x, ∑ y, Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|) :=
    (single_le_sum (f := fun y ↦ Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|))
      (fun y _ ↦ pos x y) (mem_univ y)).trans (single_le_sum
        (f := fun x ↦ ∑ y, Real.exp (-(α * |z x|)) * Real.exp (2 * α * |z y - z x|))
        (fun x _ ↦ sum_nonneg fun y _ ↦ pos x y) (mem_univ x))
  have h5 : |Φ z - Φ (trim k z)| ≤ 1 := by
    have g1 := hΦ.nonneg z
    have g2 := hΦ.le_one z
    have g3 := hΦ.nonneg (trim k z)
    have g4 := hΦ.le_one (trim k z)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine h5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le))
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  have h6 := mul_le_mul_of_nonneg_left hy hα
  have h7 := mul_le_mul_of_nonneg_left hx.le hα
  linarith

end Trim

/-! ### Fronts far from the centre have little mass -/

variable {N m : ℕ} {a b c d θ ρ : ℝ}

/-- Small if the height at `x` is far from `M`; it may grow with the height difference between `x`
and `z`. -/
noncomputable def far (d θ M : ℝ) (x z : ℤ) (h : Front) : ℝ :=
  Real.exp (-(2 * d * |(h x : ℝ) - M|)) * Real.exp (θ * |(h z : ℝ) - h x|)

theorem far_nonneg (d θ M : ℝ) (x z : ℤ) (h : Front) : 0 ≤ far d θ M x z h :=
  (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

theorem far_le_spike (hd : 0 ≤ d) (θ M : ℝ) (x z : ℤ) (h : Front) :
    far d θ M x z h ≤ 1 * spike d θ M x z h := by
  unfold far spike cap
  rw [one_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  have h1 : -|(h x : ℝ) - M| ≤ min ((h x : ℝ) - M) 0 :=
    le_min (neg_abs_le _) (neg_nonpos.2 (abs_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * d)
  linarith

theorem far_turned (d θ M : ℝ) {x z : ℤ} (hx : x ∈ boxSites N) (hz : z ∈ boxSites N) (h : Front) :
    far d θ M x z (turned N h) = far d θ (-M) x z h := by
  have xI := mem_Icc.1 hx
  have zI := mem_Icc.1 hz
  have e1 : |((-h x : ℤ) : ℝ) - M| = |(h x : ℝ) - -M| := by
    rw [← abs_neg ((h x : ℝ) - -M)]
    congr 1
    push_cast
    ring
  have e2 : |((-h z : ℤ) : ℝ) - ((-h x : ℤ) : ℝ)| = |(h z : ℝ) - h x| := by
    rw [← abs_neg ((h z : ℝ) - h x)]
    congr 1
    push_cast
    ring
  unfold far
  rw [turned_apply xI.1 xI.2, turned_apply zI.1 zI.2, e1, e2]

/-- **The mass of the fronts far from the centre**, for all slopes `a ≠ b`. -/
theorem mass_far (hN : 0 < N) {s : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : a ≠ b)
    (h1 : |a - b| ≤ 1 / 2) (hθ : 0 ≤ θ) (M : ℝ) {x z : ℤ} (hx : x ∈ boxSites N)
    (hz : z ∈ boxSites N) :
    (Summable fun h ↦ boxWeight N a b h * far |a - b| θ M x z h) ∧
      ∑' h, boxWeight N a b h * far |a - b| θ M x z h ≤
        12 / |a - b| * (Real.exp (-((a - b) * M)) * (Real.exp (|(x : ℝ)| * (s ^ 2 / 2)) *
          Real.exp (|((z - x : ℤ) : ℝ)| * ((s + θ) ^ 2 / 2)))) := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hd : 0 < -a - -b := by linarith
    have e : |a - b| = -a - -b := by
      rw [abs_of_neg (sub_neg.2 h)]
      ring
    rw [e] at h1 ⊢
    obtain ⟨h2, h3⟩ := mass_of_le (N := N) (a := -a) (b := -b) (s := s) (θ := θ)
      (f := far (-a - -b) θ (-M) x z) hN (by rwa [abs_neg]) (by rwa [abs_neg]) (neg_lt_neg h) h1 hθ
      (-M) hx hz (far_nonneg _ _ _ _ _) zero_le_one (far_le_spike hd.le θ (-M) x z)
    have e2 : -((-a - -b) * -M) = -((a - b) * M) := by ring
    rw [e2, one_mul, natAbs_cast, natAbs_cast] at h3
    refine ⟨summable_turned (h2.congr fun g ↦ by rw [far_turned _ _ _ hx hz]), ?_⟩
    rw [sum_turned]
    refine le_trans (le_of_eq (tsum_congr fun g ↦ ?_)) h3
    rw [far_turned _ _ _ hx hz]
  · have hd : 0 < a - b := sub_pos.2 h
    rw [abs_of_pos hd] at h1 ⊢
    obtain ⟨h2, h3⟩ := mass_of_le (N := N) (a := a) (b := b) (s := s) (θ := θ)
      (f := far (a - b) θ M x z) hN ha hb h h1 hθ M hx hz (far_nonneg _ _ _ _ _) zero_le_one
      (far_le_spike hd.le θ M x z)
    rw [one_mul, natAbs_cast, natAbs_cast] at h3
    exact ⟨h2, h3⟩

/-! ### On the scale `ρ` -/

/-- The growth constant of a corner with small slopes, times the time `s * ρ ^ 3`. -/
theorem rate_le {U s : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ s) (hs : s ≤ U) (a b : ℝ) :
    cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3) ≤
      (a / ρ - b / ρ) * (s * ρ ^ 3 / 2) + (|a| ^ 3 + |b| ^ 3) / 2 * U := by
  have hρ' : ρ ≠ 0 := hρ.ne'
  have cube : ∀ v : ℝ, |v / ρ| ^ 3 = |v| ^ 3 / ρ ^ 3 := fun v ↦ by
    rw [abs_div, abs_of_pos hρ, div_pow]
  have h1 := (abs_le.1 (Variance.abs_tanh_sub_le (a / ρ))).2
  have h2 := (abs_le.1 (Variance.abs_tanh_sub_le (b / ρ))).1
  rw [cube a] at h1
  rw [cube b] at h2
  have h3 : Real.tanh (a / ρ) - Real.tanh (b / ρ) ≤
      a / ρ - b / ρ + (|a| ^ 3 + |b| ^ 3) / ρ ^ 3 := by
    rw [add_div]
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ s * ρ ^ 3 / 2)
  have h5 : ∀ P : ℝ, P / ρ ^ 3 * (s * ρ ^ 3 / 2) = P / 2 * s := fun P ↦ by field_simp
  have h6 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (|a| ^ 3 + |b| ^ 3) / 2)
  rw [add_mul, h5] at h4
  have h7 : cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3) =
      (Real.tanh (a / ρ) - Real.tanh (b / ρ)) * (s * ρ ^ 3 / 2) := by
    unfold cornerRate
    ring
  rw [h7]
  linarith

/-- The constant in `trim_mass_le`. -/
noncomputable def trimConst (n : ℕ) (a b Q U : ℝ) : ℝ :=
  n * (n * (12 / |a - b| * (Real.exp ((|a| ^ 3 + |b| ^ 3) / 2 * U) *
    (Real.exp (Q * (|a| + |b|) ^ 2 / 2) * Real.exp (2 * Q * (|a| + |b| + 4 * |a - b|) ^ 2 / 2)))))

theorem trimConst_nonneg (n : ℕ) (a b Q U : ℝ) : 0 ≤ trimConst n a b Q U := by
  unfold trimConst
  positivity

section Scale

variable {S : Type} [Fintype S] {site : S → ℤ} {k K Q U s : ℝ} {Φ : (S → ℝ) → ℝ}

/-- **The mean change of a test function that is cut off.** -/
theorem trim_mass_le (hN : 0 < N) (hρ : 0 < ρ) (hab : a ≠ b) (h2 : 2 * |a - b| ≤ ρ)
    (hb : ∀ x, site x ∈ boxSites N) (hQ : ∀ x, |(site x : ℝ)| ≤ Q * ρ ^ 2) (s0 : 0 ≤ s)
    (hs : s ≤ U) (hK : K ≤ k) (hΦ : Law.IsTest Φ) (e1 : ∀ z, (∀ s, K ≤ z s) → Φ z = 1)
    (e0 : ∀ z, (∀ s, z s ≤ -K) → Φ z = 0) :
    Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
      ∑' h, boxWeight N (a / ρ) (b / ρ) h *
        |onFront site ρ s Φ h - onFront site ρ s (fun z ↦ Φ (trim k z)) h| ≤
      Real.exp (4 * |a - b| * K - 2 * |a - b| * k) * (trimConst (Fintype.card S) a b Q U * ρ) := by
  have hρ' : ρ ≠ 0 := hρ.ne'
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have d0 : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨M, hM⟩ : ∃ M, M = s * ρ ^ 3 / 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (|a| + |b|) / ρ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 4 * |a - b| / ρ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (4 * |a - b| * K - 2 * |a - b| * k) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have ed : |a / ρ - b / ρ| = |a - b| / ρ := by rw [← sub_div, abs_div, abs_of_pos hρ]
  have ha' : |a / ρ| ≤ σ := by
    rw [abs_div, abs_of_pos hρ, hσ]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  have hb' : |b / ρ| ≤ σ := by
    rw [abs_div, abs_of_pos hρ, hσ]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  have hab' : a / ρ ≠ b / ρ := fun e ↦ hab ((div_left_inj' hρ').1 e)
  have h1' : |a / ρ - b / ρ| ≤ 1 / 2 := by
    rw [ed, div_le_iff₀ hρ]
    linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  -- the function at a front
  have point : ∀ h : Front, |onFront site ρ s Φ h - onFront site ρ s (fun z ↦ Φ (trim k z)) h| ≤
      E * ∑ x, ∑ y, far |a / ρ - b / ρ| θ M (site x) (site y) h := by
    intro h
    have h3 := trim_far (α := 2 * |a - b|) (by positivity) hK hΦ e1 e0
      fun x ↦ ((h (site x) : ℝ) - s * ρ ^ 3 / 2) / ρ
    have h4 : 2 * (2 * |a - b|) * K - 2 * |a - b| * k = 4 * |a - b| * K - 2 * |a - b| * k := by
      ring
    rw [h4, ← hE, ← hM] at h3
    unfold Law.onFront
    rw [← hM]
    refine h3.trans (le_of_eq (congrArg (E * ·) (sum_congr rfl fun x _ ↦ sum_congr rfl
      fun y _ ↦ ?_)))
    have h5 : |((h (site x) : ℝ) - M) / ρ| = |(h (site x) : ℝ) - M| / ρ := by
      rw [abs_div, abs_of_pos hρ]
    have h6 : |((h (site y) : ℝ) - M) / ρ - ((h (site x) : ℝ) - M) / ρ| =
        |(h (site y) : ℝ) - h (site x)| / ρ := by
      rw [← sub_div, abs_div, abs_of_pos hρ, sub_sub_sub_cancel_right]
    unfold far
    rw [h5, h6, ed, hθ]
    congr 2 <;> ring
  -- the mass
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 12 / |a / ρ - b / ρ| * (Real.exp (-((a / ρ - b / ρ) * M)) *
      (Real.exp (Q * (|a| + |b|) ^ 2 / 2) *
        Real.exp (2 * Q * (|a| + |b| + 4 * |a - b|) ^ 2 / 2))) := ⟨_, rfl⟩
  have sq : ∀ P v w : ℝ, |v| ≤ w * ρ ^ 2 → |v| * ((P / ρ) ^ 2 / 2) ≤ w * P ^ 2 / 2 :=
    fun P v w hv ↦ (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq (by field_simp)
  have mass := fun x y ↦ mass_far (θ := θ) hN ha' hb' hab' h1' hθ0 M (hb x) (hb y)
  have one : ∀ x y, ∑' h, boxWeight N (a / ρ) (b / ρ) h *
      far |a / ρ - b / ρ| θ M (site x) (site y) h ≤ Y := by
    intro x y
    refine (mass x y).2.trans ?_
    rw [hY]
    have h3 : |((site y - site x : ℤ) : ℝ)| ≤ 2 * Q * ρ ^ 2 := by
      have h4 := abs_le.1 (hQ x)
      have h5 := abs_le.1 (hQ y)
      push_cast
      exact abs_le.2 ⟨by linarith [h4.2, h5.1], by linarith [h4.1, h5.2]⟩
    have h6 : σ + θ = (|a| + |b| + 4 * |a - b|) / ρ := by rw [hσ, hθ, ← add_div]
    have h7 := sq (|a| + |b|) _ _ (hQ x)
    have h8 := sq (|a| + |b| + 4 * |a - b|) _ _ h3
    rw [← hσ] at h7
    rw [← h6] at h8
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      (by positivity)
    exact mul_le_mul (Real.exp_le_exp.2 h7) (Real.exp_le_exp.2 h8) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have total := (hasSum_sum (s := univ) fun x _ ↦ hasSum_sum (s := univ) fun y _ ↦
    (mass x y).1.hasSum).mul_left E
  have le1 : ∀ h, boxWeight N (a / ρ) (b / ρ) h *
      |onFront site ρ s Φ h - onFront site ρ s (fun z ↦ Φ (trim k z)) h| ≤
      E * ∑ x, ∑ y, boxWeight N (a / ρ) (b / ρ) h *
        far |a / ρ - b / ρ| θ M (site x) (site y) h := by
    intro h
    refine (mul_le_mul_of_nonneg_left (point h) (weight_nonneg N _ _ h)).trans (le_of_eq ?_)
    simp only [← mul_sum]
    ring
  have s1 : Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h *
      |onFront site ρ s Φ h - onFront site ρ s (fun z ↦ Φ (trim k z)) h| :=
    Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (weight_nonneg N _ _ h) (abs_nonneg _)) le1
      total.summable
  have le2 := hasSum_le le1 s1.hasSum total
  have le3 : ∑ x : S, ∑ y : S, ∑' h, boxWeight N (a / ρ) (b / ρ) h *
      far |a / ρ - b / ρ| θ M (site x) (site y) h ≤
        Fintype.card S * (Fintype.card S * Y) := by
    refine (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ one x y).trans (le_of_eq ?_)
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  -- the growth of the corner
  have grows : Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
      Real.exp (-((a / ρ - b / ρ) * M)) ≤ Real.exp ((|a| ^ 3 + |b| ^ 3) / 2 * U) := by
    rw [← Real.exp_add]
    have h3 := rate_le hρ s0 hs a b
    rw [← hM] at h3
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact (Real.exp_pos _).le
  have last : G * Y ≤ 12 / |a - b| * (Real.exp ((|a| ^ 3 + |b| ^ 3) / 2 * U) *
      (Real.exp (Q * (|a| + |b|) ^ 2 / 2) *
        Real.exp (2 * Q * (|a| + |b| + 4 * |a - b|) ^ 2 / 2))) * ρ := by
    obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (Q * (|a| + |b|) ^ 2 / 2) *
        Real.exp (2 * Q * (|a| + |b| + 4 * |a - b|) ^ 2 / 2) := ⟨_, rfl⟩
    have W0 : 0 ≤ 12 / |a - b| * ρ * W := by rw [hW]; positivity
    have h3 : (12 : ℝ) / (|a - b| / ρ) = 12 / |a - b| * ρ := by rw [div_div_eq_mul_div]; ring
    rw [hY, ← hW, ed, h3]
    rw [← hG] at grows
    have h4 := mul_le_mul_of_nonneg_left grows W0
    refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_)) <;> ring
  rw [← hG, ← hE]
  have n0 : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left (le2.trans (mul_le_mul_of_nonneg_left le3 E0)) G0
  have h4 := mul_le_mul_of_nonneg_left last (mul_nonneg E0 (mul_nonneg n0 n0))
  refine h3.trans ((le_of_eq ?_).trans (h4.trans (le_of_eq ?_)))
  · ring
  · unfold trimConst
    ring

/-! ### Several times -/

/-- The list with all functions cut off. -/
noncomputable def trimList (k : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) : List (((S → ℝ) → ℝ) × ℝ) :=
  l.map fun p ↦ (fun z ↦ p.1 (trim k z), p.2)

/-- What is needed of a function: before and after the cut it is a test function, and the mean
change is at most `δ`, at all times up to `U`. -/
structure Cuts (N : ℕ) (a b ρ : ℝ) (site : S → ℤ) (k U δ : ℝ) (Φ : (S → ℝ) → ℝ) : Prop where
  test : Law.IsTest Φ
  after : Law.IsTest fun z ↦ Φ (trim k z)
  near : ∀ s, 0 ≤ s → s ≤ U → Real.exp (cornerRate a b * (s * ρ ^ 3)) * ∑' h, boxWeight N a b h *
    |onFront site ρ s Φ h - onFront site ρ s (fun z ↦ Φ (trim k z)) h| ≤ δ

variable {δ : ℝ} {Ψ : (S → ℝ) → ℝ} {l : List (((S → ℝ) → ℝ) × ℝ)}

theorem goes_onFronts [Nonempty S] (hT : TestRises) (site : S → ℤ) (hρ : 0 < ρ)
    (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) (s : ℝ) :
    ∀ p ∈ onFronts site ρ s l, Goes p.1 ∧ 0 ≤ p.2 := fun p hp ↦
  (Law.rising_onFronts hT site hρ hl s p hp).symm

theorem test_trimList (hl : ∀ p ∈ l, Cuts N a b ρ site k U δ p.1 ∧ 0 < p.2) :
    ∀ p ∈ trimList k l, Law.IsTest p.1 ∧ 0 < p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨(hl q hq).1.after, (hl q hq).2⟩

/-- **The mean change after several times** is at most the sum of the changes. -/
theorem chain_trim_le [Nonempty S] (hT : TestRises) (hC : Converges) (hr : InRange N a b c)
    (hρ : 0 < ρ) (hl : ∀ p ∈ l, Cuts N a b ρ site k U δ p.1 ∧ 0 < p.2)
    (hΨ : Cuts N a b ρ site k U δ Ψ) : ∀ s, 0 ≤ s → s + (l.map Prod.snd).sum ≤ U →
      Real.exp (cornerRate a b * (s * ρ ^ 3)) * ∑' h, boxWeight N a b h *
        |chain (grow N m a b c 0) (onFronts site ρ s l) (atEnd site ρ s l Ψ) h -
          chain (grow N m a b c 0) (onFronts site ρ s (trimList k l))
            (atEnd site ρ s (trimList k l) fun z ↦ Ψ (trim k z)) h| ≤ (l.length + 1) * δ := by
  induction l with
  | nil =>
    intro s s0 hs
    have h1 := hΨ.near s s0 (by rwa [List.map_nil, List.sum_nil, add_zero] at hs)
    rw [List.length_nil, Nat.cast_zero, zero_add, one_mul]
    exact h1
  | cons p l ih =>
    intro s s0 hs
    obtain ⟨Φ, τ⟩ := p
    obtain ⟨⟨hΦ, hτ'⟩, hl'⟩ := List.forall_mem_cons.1 hl
    have hτ : 0 < τ := hτ'
    have e1 : s + (τ + (l.map Prod.snd).sum) ≤ U := by
      rwa [List.map_cons, List.sum_cons] at hs
    have l0 : 0 ≤ (l.map Prod.snd).sum := List.sum_nonneg fun v hv ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact (hl' q hq).2.le
    have ih' := ih hl' (s + τ) (by linarith) (by linarith)
    have near := hΦ.near s s0 (by linarith)
    have t0 : 0 ≤ τ * ρ ^ 3 := by positivity
    obtain ⟨V, hV⟩ : ∃ V, V = chain (grow N m a b c 0) (onFronts site ρ (s + τ) l)
      (atEnd site ρ (s + τ) l Ψ) := ⟨_, rfl⟩
    obtain ⟨V', hV'⟩ : ∃ V', V' = chain (grow N m a b c 0) (onFronts site ρ (s + τ) (trimList k l))
      (atEnd site ρ (s + τ) (trimList k l) fun z ↦ Ψ (trim k z)) := ⟨_, rfl⟩
    have gV : Goes V := by
      rw [hV]
      exact goes_chain hr.rate (goes_onFronts hT site hρ (fun q hq ↦
        ⟨(hl' q hq).1.test, (hl' q hq).2⟩) _) (Law.rising_atEnd hT site hρ hΨ.test l _)
    have gV' : Goes V' := by
      rw [hV']
      exact goes_chain hr.rate (goes_onFronts hT site hρ (test_trimList hl') _)
        (Law.rising_atEnd hT site hρ hΨ.after _ _)
    have gF : Goes (onFront site ρ s Φ) := Law.rising_onFront hT hΦ.test site hρ s
    have gF' : Goes (onFront site ρ s fun z ↦ Φ (trim k z)) :=
      Law.rising_onFront hT hΦ.after site hρ s
    obtain ⟨F, hF⟩ : ∃ F, F = onFront site ρ s Φ := ⟨_, rfl⟩
    obtain ⟨F', hF'⟩ : ∃ F', F' = onFront site ρ s fun z ↦ Φ (trim k z) := ⟨_, rfl⟩
    rw [← hF] at gF near
    rw [← hF'] at gF' near
    rw [← hV, ← hV'] at ih'
    obtain ⟨r1, r2⟩ := semi_diff (m := m) hC hr t0 gV gV'
    have pV := gV.grow (N := N) (m := m) (a := a) (b := b) hr.rate t0
    have pV' := gV'.grow (N := N) (m := m) (a := a) (b := b) hr.rate t0
    have s1 := (gF.mul pV).diff (N := N) (gF'.mul pV') hC hr.close
    have s2 := gF.diff (N := N) gF' hC hr.close
    have le1 := hasSum_le (fun h ↦ ?_) s1.hasSum (s2.hasSum.add r2)
    · have le2 := mul_le_mul_of_nonneg_left le1
        (Real.exp_pos (cornerRate a b * (s * ρ ^ 3))).le
      have e2 : Real.exp (cornerRate a b * (s * ρ ^ 3)) * Real.exp (cornerRate a b * (τ * ρ ^ 3)) =
          Real.exp (cornerRate a b * ((s + τ) * ρ ^ 3)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_add, ← mul_assoc (Real.exp (cornerRate a b * (s * ρ ^ 3)))
        (Real.exp (cornerRate a b * (τ * ρ ^ 3))), e2] at le2
      have e3 : (((Φ, τ) :: l).length + 1 : ℝ) * δ = δ + (l.length + 1) * δ := by
        rw [List.length_cons]
        push_cast
        ring
      rw [e3]
      refine le_trans (le_of_eq ?_) (le2.trans (add_le_add near ih'))
      rw [hF, hF', hV, hV']
      rfl
    · have w0 := weight_nonneg N a b h
      have h1 : F h * (grow N m a b c 0).semi (τ * ρ ^ 3) V h -
          F' h * (grow N m a b c 0).semi (τ * ρ ^ 3) V' h =
          (F h - F' h) * (grow N m a b c 0).semi (τ * ρ ^ 3) V h +
            F' h * ((grow N m a b c 0).semi (τ * ρ ^ 3) V h -
              (grow N m a b c 0).semi (τ * ρ ^ 3) V' h) := by ring
      have h2 := mul_le_of_le_one_right (abs_nonneg (F h - F' h)) (pV.abs_le h)
      have h3 := mul_le_of_le_one_left (abs_nonneg ((grow N m a b c 0).semi (τ * ρ ^ 3) V h -
        (grow N m a b c 0).semi (τ * ρ ^ 3) V' h)) (gF'.abs_le h)
      rw [← abs_mul] at h2 h3
      rw [h1, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h2 (h3.trans (r1 h)))) w0

/-- **The change of `J`.** -/
theorem boxJ_trim_le [Nonempty S] (hT : TestRises) (hC : Converges) (hr : InRange N a b c)
    (hρ : 0 < ρ) (hl : ∀ p ∈ l, Cuts N a b ρ site k U δ p.1 ∧ 0 < p.2)
    (hΨ : Cuts N a b ρ site k U δ Ψ) (hU : (l.map Prod.snd).sum ≤ U) :
    |boxJ N a b (grow N m a b c 0) (onFronts site ρ 0 l) (atEnd site ρ 0 l Ψ) -
      boxJ N a b (grow N m a b c 0) (onFronts site ρ 0 (trimList k l))
        (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z))| ≤ (l.length + 1) * δ := by
  have h1 := chain_trim_le (m := m) hT hC hr hρ hl hΨ 0 le_rfl (by rwa [zero_add])
  rw [zero_mul, mul_zero, Real.exp_zero, one_mul] at h1
  have gV : Goes (chain (grow N m a b c 0) (onFronts site ρ 0 l) (atEnd site ρ 0 l Ψ)) :=
    goes_chain hr.rate (goes_onFronts hT site hρ (fun q hq ↦ ⟨(hl q hq).1.test, (hl q hq).2⟩) _)
      (Law.rising_atEnd hT site hρ hΨ.test l _)
  have gV' : Goes (chain (grow N m a b c 0) (onFronts site ρ 0 (trimList k l))
      (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z))) :=
    goes_chain hr.rate (goes_onFronts hT site hρ (test_trimList hl) _)
      (Law.rising_atEnd hT site hρ hΨ.after _ _)
  have s1 := (gV.near' (N := N) hC hr.close).hasSum.sub (gV'.near' (N := N) hC hr.close).hasSum
  have s2 := (gV.diff (N := N) gV' hC hr.close).hasSum
  refine le_trans (abs_le.2 ⟨hasSum_le (fun h ↦ ?_) s2.neg s1, hasSum_le (fun h ↦ ?_) s1 s2⟩) h1
  · have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (chain (grow N m a b c 0)
      (onFronts site ρ 0 l) (atEnd site ρ 0 l Ψ) h - chain (grow N m a b c 0)
        (onFronts site ρ 0 (trimList k l)) (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z)) h))
      (weight_nonneg N a b h)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (le_abs_self (chain (grow N m a b c 0)
      (onFronts site ρ 0 l) (atEnd site ρ 0 l Ψ) h - chain (grow N m a b c 0)
        (onFronts site ρ 0 (trimList k l)) (atEnd site ρ 0 (trimList k l) fun z ↦ Ψ (trim k z)) h))
      (weight_nonneg N a b h)
    linarith

end Scale

end GroupApproximation.Growth.Exact
