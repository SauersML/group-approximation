/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Bump
public import SmoothAsphericalDimFour.Geometry.Dir

/-!
# One point of the graph (the analytic part of `lem:graph`)

Let `δ u` be numbers of small argument with one `δ v = 0`, and `w u = δ u + m e^{iθ}`.  If `θ` is
small, then exactly one `m` makes the sum of the `τ u = 2 ψ |w u|` equal to `1`, and along these
points the sum of the `χ |w u| arg (w u)` grows strictly and changes sign.  So there is exactly one
`(θ, m)` where it vanishes (`exists_unique_graph`).
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped BigOperators ContDiff Real

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

theorem exists_bound_deriv_smoothTransition :
    ∃ M > 0, ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|M| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · have h := hM x hx
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self M]
  have h0 : deriv Real.smoothTransition x = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (show x < 0 by linarith)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (show 1 < x by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [e.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  positivity

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) x).hasDerivAt

/-- A continuous solution of `F (θ, m θ) = const` is differentiable if `∂F/∂m ≠ 0`. -/
theorem differentiableAt_of_level {F : ℝ × ℝ → ℝ} {m : ℝ → ℝ} {θ₀ : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasStrictFDerivAt F L (θ₀, m θ₀)) (hL : L (0, 1) ≠ 0) (hm : ContinuousAt m θ₀)
    (hlev : ∀ᶠ θ in 𝓝 θ₀, F (θ, m θ) = F (θ₀, m θ₀)) : DifferentiableAt ℝ m θ₀ := by
  set a := L (1, 0) with ha
  set b := L (0, 1) with hb
  have hLv : ∀ x y : ℝ, L (x, y) = a * x + b * y := by
    intro x y
    have e : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, ← ha, ← hb, smul_eq_mul, smul_eq_mul, mul_comm x,
      mul_comm y]
  have hp : Tendsto (fun θ => ((θ, m θ), (θ₀, m θ₀))) (𝓝 θ₀) (𝓝 ((θ₀, m θ₀), (θ₀, m θ₀))) :=
    (continuousAt_id.prodMk hm).tendsto.prodMk_nhds tendsto_const_nhds
  have h1 := hF.isLittleO.comp_tendsto hp
  have h2 : (fun θ => a * (θ - θ₀) + b * (m θ - m θ₀)) =o[𝓝 θ₀]
      fun θ => (θ, m θ) - (θ₀, m θ₀) := by
    refine IsLittleO.of_norm_left (IsLittleO.norm_left ?_)
    refine h1.neg_left.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hlev] with θ h
    change -(F (θ, m θ) - F (θ₀, m θ₀) - L ((θ, m θ) - (θ₀, m θ₀))) = _
    rw [h, sub_self, zero_sub, neg_neg, Prod.mk_sub_mk, hLv]
  have h3 : (fun θ => (θ, m θ) - (θ₀, m θ₀)) =O[𝓝 θ₀] fun θ => θ - θ₀ := by
    have hbpos : 0 < |b| := abs_pos.2 hL
    refine IsBigO.of_bound (2 + 2 * |a| / |b|) ?_
    filter_upwards [h2.bound (show 0 < |b| / 2 by positivity)] with θ h
    rw [Real.norm_eq_abs] at h
    set N := ‖(θ, m θ) - (θ₀, m θ₀)‖ with hN
    have hN' : N = max |θ - θ₀| |m θ - m θ₀| := by
      rw [hN, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 : |b| * |m θ - m θ₀| ≤ |a| * |θ - θ₀| + |b| / 2 * N := by
      rw [← abs_mul, ← abs_mul]
      have := abs_sub_abs_le_abs_sub (b * (m θ - m θ₀)) (-(a * (θ - θ₀)))
      rw [abs_neg, sub_neg_eq_add, add_comm (b * _)] at this
      linarith
    rw [Real.norm_eq_abs]
    have h5 : |m θ - m θ₀| ≤ |a| / |b| * |θ - θ₀| + N / 2 := by
      have e : |a| / |b| * |θ - θ₀| + N / 2 = (|a| * |θ - θ₀| + |b| / 2 * N) / |b| := by
        field_simp
      rw [e, le_div_iff₀ hbpos, mul_comm]
      exact h4
    have h6 : N ≤ |θ - θ₀| + |a| / |b| * |θ - θ₀| + N / 2 := by
      have h7 : 0 ≤ |a| / |b| * |θ - θ₀| := by positivity
      have h8 : 0 ≤ N := norm_nonneg _
      conv_lhs => rw [hN']
      refine max_le ?_ ?_
      · linarith
      · linarith [abs_nonneg (θ - θ₀)]
    have e : (2 + 2 * |a| / |b|) * |θ - θ₀| = 2 * |θ - θ₀| + 2 * (|a| / |b| * |θ - θ₀|) := by ring
    rw [e]
    linarith [abs_nonneg (θ - θ₀)]
  have h4 := h2.trans_isBigO h3
  have h5 : HasDerivAt m (-a / b) θ₀ := by
    rw [hasDerivAt_iff_isLittleO]
    refine (h4.const_mul_left b⁻¹).congr_left fun θ => ?_
    rw [smul_eq_mul]
    field_simp
    ring
  exact h5.differentiableAt

section Graph

variable {U : Type*} [Fintype U]

/-- `w u`. -/
def wpt (δ : U → ℂ) (u : U) (θ m : ℝ) : ℂ := δ u + (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- The sum of the `τ u`. -/
def gsum (r : ℝ) (δ : U → ℂ) (p : ℝ × ℝ) : ℝ :=
  ∑ u, 2 * bump r (Complex.normSq (wpt δ u p.1 p.2))

/-- The sum of the `χ arg`. -/
def gang (r : ℝ) (δ : U → ℂ) (p : ℝ × ℝ) : ℝ :=
  ∑ u, chi r (wpt δ u p.1 p.2) * (wpt δ u p.1 p.2).arg

theorem contDiff_normSq_wpt (δ : U → ℂ) (u : U) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => wpt δ u p.1 p.2 := by
  unfold wpt
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.add (h2.mul (Complex.contDiff_exp.comp (h1.mul contDiff_const)))

theorem contDiff_gsum (r : ℝ) (δ : U → ℂ) : ContDiff ℝ ∞ (gsum r δ) := by
  refine ContDiff.sum fun u _ => contDiff_const.mul ((contDiff_bump r).comp ?_)
  have h := contDiff_normSq_wpt δ u
  simp only [Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp h).mul (Complex.reCLM.contDiff.comp h)).add
    ((Complex.imCLM.contDiff.comp h).mul (Complex.imCLM.contDiff.comp h))

/-- The coordinates of `w` turned back by `θ`. -/
theorem wpt_eq (δ : U → ℂ) (u : U) (θ m : ℝ) :
    wpt δ u θ m = (δ u * Complex.exp (-(θ : ℂ) * Complex.I) + m)
      * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [wpt, add_mul, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
    mul_one]

/-- The estimates for a number of small argument, turned by a small angle. -/
theorem turned_bounds {δ : ℂ} {θ θ₁ κ : ℝ} (hδ : δ = 0 ∨ |δ.arg| ≤ κ) (hθ : |θ| ≤ θ₁)
    (hsmall : θ₁ + κ ≤ 1) (hκ : 0 ≤ κ) :
    0 ≤ (δ * Complex.exp (-(θ : ℂ) * Complex.I)).re ∧
      |(δ * Complex.exp (-(θ : ℂ) * Complex.I)).im|
        ≤ 2 * (θ₁ + κ) * (δ * Complex.exp (-(θ : ℂ) * Complex.I)).re := by
  rcases hδ with h | h
  · simp [h]
  have hθ₁ : 0 ≤ θ₁ := (abs_nonneg θ).trans hθ
  set φ := δ.arg - θ with hφ
  have e : δ * Complex.exp (-(θ : ℂ) * Complex.I)
      = (‖δ‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I δ]
    rw [mul_assoc, ← Complex.exp_add, hφ]
    congr 2
    push_cast
    ring
  have hφb : |φ| ≤ θ₁ + κ := by
    refine (abs_sub _ _).trans ?_
    linarith
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hcos : 1 / 2 ≤ Real.cos φ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := φ)
    have h2 : φ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hφb.trans hsmall)
    linarith
  have hn := norm_nonneg δ
  refine ⟨mul_nonneg hn (by linarith), ?_⟩
  rw [abs_mul, abs_of_nonneg hn]
  have hsin : |Real.sin φ| ≤ θ₁ + κ := Real.abs_sin_le_abs.trans hφb
  have h3 : θ₁ + κ ≤ 2 * (θ₁ + κ) * Real.cos φ := by
    have := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * (θ₁ + κ) by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left (hsin.trans h3) hn
  linarith

/-- **Exactly one point of the graph.** -/
theorem exists_unique_graph (N : ℕ) : ∃ θ₁ κ : ℝ, 0 < θ₁ ∧ 0 < κ ∧ κ ≤ θ₁ ∧ θ₁ ≤ 1 / 20 ∧
    ∀ (U : Type) [Fintype U], Fintype.card U ≤ N → ∀ (δ : U → ℂ) (v : U), δ v = 0 →
      (∀ u, δ u = 0 ∨ |(δ u).arg| ≤ κ) → ∀ r : ℝ, 0 < r →
      (∃! p : ℝ × ℝ, |p.1| ≤ θ₁ ∧ 0 ≤ p.2 ∧ gsum r δ p = 1 ∧ gang r δ p = 0) ∧
        ∀ p : ℝ × ℝ, |p.1| ≤ θ₁ → 0 ≤ p.2 → gsum r δ p = 1 → gang r δ p = 0 →
          |p.1| < θ₁ ∧ 0 < p.2 ∧ p.2 < r ∧ DifferentiableAt ℝ (gang r δ) p ∧
            ContDiffAt ℝ ∞ (gang r δ) p ∧ ∀ V : ℝ × ℝ, fderiv ℝ (gsum r δ) p V = 0 →
              fderiv ℝ (gang r δ) p V = 0 → V = 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  set n : ℝ := N + 1 with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  set θ₁ : ℝ := 1 / (30 * n * (M + 1)) with hθ₁
  have hden : 30 ≤ 30 * n * (M + 1) := by
    have h1 : 1 ≤ n * (M + 1) := one_le_mul_of_one_le_of_one_le hn1 (by linarith)
    linarith
  have hθpos : 0 < θ₁ := by positivity
  have hθ20 : θ₁ ≤ 1 / 20 := (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)
  set κ : ℝ := θ₁ / (2 * n) with hκ
  have hκpos : 0 < κ := by positivity
  have hκθ : κ ≤ θ₁ := div_le_self hθpos.le (by linarith)
  refine ⟨θ₁, κ, hθpos, hκpos, hκθ, hθ20, fun U _ hU δ v hv hδ r hr => ?_⟩
  set τ := 2 * (θ₁ + κ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ4 : τ ≤ 4 * θ₁ := by linarith
  have hτ1 : τ ≤ 1 / 5 := by linarith
  set e : ℝ → ℂ := fun θ => Complex.exp (-(θ : ℂ) * Complex.I) with he
  have tb : ∀ θ, |θ| ≤ θ₁ → ∀ u, 0 ≤ (δ u * e θ).re ∧ |(δ u * e θ).im| ≤ τ * (δ u * e θ).re :=
    fun θ hθ u => turned_bounds (hδ u) hθ (by linarith) hκpos.le
  have nsq : ∀ θ m u, Complex.normSq (wpt δ u θ m)
      = rayNorm (Complex.normSq (δ u)) (δ u * e θ).re m := by
    intro θ m u
    have h1 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have h2 : Complex.normSq (e θ) = 1 := by
      rw [he, Complex.normSq_eq_norm_sq]
      change ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ ^ 2 = 1
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [wpt_eq, map_mul, h1, mul_one, rayNorm]
    change Complex.normSq (δ u * e θ + m) = _
    rw [Complex.normSq_add, map_mul Complex.normSq (δ u), h2, mul_one, Complex.normSq_ofReal,
      Complex.conj_ofReal, Complex.re_mul_ofReal]
    ring
  have sum_eq : ∀ θ m, gsum r δ (θ, m)
      = raySum r (fun u => Complex.normSq (δ u)) (fun u => (δ u * e θ).re) m := by
    intro θ m
    exact Finset.sum_congr rfl fun u _ => by rw [nsq]
  have level : ∀ θ, |θ| ≤ θ₁ → (∃! m, 0 ≤ m ∧ gsum r δ (θ, m) = 1) ∧
      ∀ m, 0 ≤ m → gsum r δ (θ, m) = 1 → 0 < m ∧ m < r := by
    intro θ hθ
    have h := existsUnique_level (U := U) hr (fun u => Complex.normSq (δ u))
      (fun u => (δ u * e θ).re) (fun u => Complex.normSq_nonneg _) (fun u => (tb θ hθ u).1) v
      (by simp [hv]) (by simp [hv])
    simp only [sum_eq]
    exact h
  have hex : ∀ θ, ∃ m, |θ| ≤ θ₁ → 0 ≤ m ∧ gsum r δ (θ, m) = 1 := by
    intro θ
    by_cases h : |θ| ≤ θ₁
    · obtain ⟨m, hm, -⟩ := (level θ h).1
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mm hmm using hex
  have uniq : ∀ θ, |θ| ≤ θ₁ → ∀ m, 0 ≤ m → gsum r δ (θ, m) = 1 → m = mm θ := by
    intro θ hθ m h0 h1
    exact (level θ hθ).1.unique ⟨h0, h1⟩ (hmm θ hθ)
  have mpos : ∀ θ, |θ| ≤ θ₁ → 0 < mm θ ∧ mm θ < r := fun θ hθ =>
    (level θ hθ).2 _ (hmm θ hθ).1 (hmm θ hθ).2
  -- `mm` is continuous
  have strict : ∀ θ, |θ| ≤ θ₁ → ∀ m m', 0 ≤ m → m < m' → m' ≤ mm θ ∨ mm θ ≤ m →
      (m' ≤ mm θ → 1 ≤ gsum r δ (θ, m') ∧ 1 < gsum r δ (θ, m)) ∧
        (mm θ ≤ m → gsum r δ (θ, m') < 1) := by
    intro θ hθ m m' hm hlt _
    have anti : ∀ a b, 0 ≤ a → a ≤ b → gsum r δ (θ, b) ≤ gsum r δ (θ, a) := by
      intro a b ha hab
      rw [sum_eq, sum_eq]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (bump_anti ?_) zero_le_two
      unfold rayNorm
      have := mul_le_mul_of_nonneg_right hab (tb θ hθ u).1
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      linarith
    have h1 := (hmm θ hθ).2
    refine ⟨fun h => ⟨h1 ▸ anti _ _ (hm.trans hlt.le) h, ?_⟩, fun h => ?_⟩
    · refine lt_of_le_of_ne (h1 ▸ anti _ _ hm (hlt.le.trans h)) fun heq => ?_
      have := uniq θ hθ m hm heq.symm
      linarith
    · refine lt_of_le_of_ne (h1 ▸ anti _ _ (mpos θ hθ).1.le (h.trans hlt.le)) fun heq => ?_
      have := uniq θ hθ m' (hm.trans hlt.le) heq
      linarith
  have mcont : ContinuousOn mm (Icc (-θ₁) θ₁) := by
    intro θ0 h0
    have h0' : |θ0| ≤ θ₁ := abs_le.2 h0
    have hm0 := mpos θ0 h0'
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    set η' := min (η / 2) (mm θ0 / 2) with hη'
    have hη'0 : 0 < η' := lt_min (by linarith) (by linarith [hm0.1])
    have hlo : 0 ≤ mm θ0 - η' := by linarith [min_le_right (η / 2) (mm θ0 / 2), hm0.1]
    have h1 : 1 < gsum r δ (θ0, mm θ0 - η') :=
      ((strict θ0 h0' _ (mm θ0) hlo (by linarith) (Or.inl le_rfl)).1 le_rfl).2
    have h2 : gsum r δ (θ0, mm θ0 + η') < 1 :=
      (strict θ0 h0' (mm θ0) _ hm0.1.le (by linarith) (Or.inr le_rfl)).2 le_rfl
    have hc : ∀ m, Continuous fun θ => gsum r δ (θ, m) := fun m =>
      (contDiff_gsum r δ).continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [((hc _).tendsto θ0 |>.eventually_const_lt h1).filter_mono nhdsWithin_le_nhds,
      ((hc _).tendsto θ0 |>.eventually_lt_const h2).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with θ h3 h4 h5
    have h5' : |θ| ≤ θ₁ := abs_le.2 h5
    have anti : ∀ a b, 0 ≤ a → a ≤ b → gsum r δ (θ, b) ≤ gsum r δ (θ, a) := by
      intro a b ha hab
      rw [sum_eq, sum_eq]
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (bump_anti ?_) zero_le_two
      unfold rayNorm
      have := mul_le_mul_of_nonneg_right hab (tb θ h5' u).1
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      linarith
    have h6 : mm θ0 - η' < mm θ := by
      by_contra h
      have := anti _ _ (mpos θ h5').1.le (not_lt.1 h)
      rw [(hmm θ h5').2] at this
      linarith
    have h7 : mm θ < mm θ0 + η' := by
      by_contra h
      have := anti _ _ (by linarith) (not_lt.1 h)
      rw [(hmm θ h5').2] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (η / 2) (mm θ0 / 2)
    constructor <;> linarith
  set Hf : ℝ → ℝ := fun θ => gang r δ (θ, mm θ) with hHf
  -- the points on the curve
  have spos : ∀ θ, |θ| ≤ θ₁ → ∀ u, mm θ ≤ (δ u * e θ + mm θ).re ∧
      |(δ u * e θ + mm θ).im| ≤ τ * (δ u * e θ + mm θ).re := by
    intro θ hθ u
    obtain ⟨h1, h2⟩ := tb θ hθ u
    have hm := (mpos θ hθ).1
    rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    refine ⟨by linarith, h2.trans (mul_le_mul_of_nonneg_left (by linarith) hτ0)⟩
  have wre : ∀ θ, |θ| ≤ θ₁ → ∀ u, 0 < (wpt δ u θ (mm θ)).re := by
    intro θ hθ u
    rw [wpt, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have h1 : 0 ≤ (δ u).re := by
      have h := (turned_bounds (θ := 0) (θ₁ := 0) (hδ u) (by simp) (by linarith) hκpos.le).1
      simpa using h
    have h2 : 0 < Real.cos θ := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;>
        linarith [(abs_le.1 hθ).1, (abs_le.1 hθ).2, Real.pi_gt_three]
    have := mul_pos (mpos θ hθ).1 h2
    linarith
  have deriv_pos : ∀ θ ∈ Ioo (-θ₁) θ₁, ∃ d > 0, HasDerivAt Hf d θ ∧
      fderiv ℝ (gsum r δ) (θ, mm θ) (0, 1) ≠ 0 ∧ HasDerivAt mm (deriv mm θ) θ := by
    intro θ hθm
    have hθ : |θ| ≤ θ₁ := abs_le.2 ⟨hθm.1.le, hθm.2.le⟩
    have hIcc : Icc (-θ₁) θ₁ ∈ 𝓝 θ := Icc_mem_nhds hθm.1 hθm.2
    have hmc : ContinuousAt mm θ := mcont.continuousAt hIcc
    set m := mm θ with hm
    have hm0 : 0 < m := (mpos θ hθ).1
    have hmr : m < r := (mpos θ hθ).2
    have hlev : ∀ᶠ θ' in 𝓝 θ, gsum r δ (θ', mm θ') = gsum r δ (θ, m) := by
      filter_upwards [hIcc] with θ' h'
      rw [(hmm θ' (abs_le.2 h')).2, (hmm θ hθ).2]
    -- the partial derivative in `m`
    have hF : HasStrictFDerivAt (gsum r δ) (fderiv ℝ (gsum r δ) (θ, m)) (θ, m) :=
      (contDiff_gsum r δ).contDiffAt.hasStrictFDerivAt
        (((contDiff_gsum r δ).differentiable (by simp)) (θ, m)).hasFDerivAt (by simp)
    have dm : ∀ u, HasDerivAt (fun m' => Complex.normSq (wpt δ u θ m'))
        (2 * ((δ u * e θ).re + m)) m := by
      intro u
      have e1 : (fun m' => Complex.normSq (wpt δ u θ m'))
          = fun m' => Complex.normSq (δ u) + 2 * m' * (δ u * e θ).re + m' ^ 2 :=
        funext fun m' => nsq θ m' u
      rw [e1]
      have := (((hasDerivAt_id m).const_mul 2).mul_const (δ u * e θ).re).const_add
        (Complex.normSq (δ u))
      have := this.add (hasDerivAt_pow 2 m)
      refine this.congr_deriv ?_
      push_cast
      ring
    set α : U → ℝ := fun u => deriv Real.smoothTransition
      (1 - Complex.normSq (wpt δ u θ m) / r ^ 2) with hα
    have hα0 : ∀ u, 0 ≤ α u := fun u => Real.smoothTransition.monotone.deriv_nonneg
    have hqv : Complex.normSq (wpt δ v θ m) = m ^ 2 := by
      rw [nsq, hv, map_zero, zero_mul, Complex.zero_re, rayNorm]
      ring
    have hαv : 0 < α v := by
      have h1 : m ^ 2 / r ^ 2 < 1 :=
        (div_lt_one (by positivity)).2 (pow_lt_pow_left₀ hmr hm0.le two_ne_zero)
      have h2 : 0 < m ^ 2 / r ^ 2 := by positivity
      obtain ⟨d, hd, H⟩ := exists_deriv_smoothTransition (x := 1 - m ^ 2 / r ^ 2) (by linarith)
        (by linarith)
      change 0 < deriv Real.smoothTransition (1 - Complex.normSq (wpt δ v θ m) / r ^ 2)
      rw [hqv, H.deriv]
      exact hd
    have hbump : ∀ (q : ℝ → ℝ) (q' x : ℝ), HasDerivAt q q' x →
        HasDerivAt (fun y => 2 * bump r (q y))
          (2 * (deriv Real.smoothTransition (1 - q x / r ^ 2) * -(q' / r ^ 2))) x := by
      intro q q' x h
      exact ((hasDerivAt_smoothTransition _).comp x ((h.div_const _).const_sub 1)).const_mul 2
    set X : U → ℝ := fun u => (δ u * e θ + m).re with hX
    set Y : U → ℝ := fun u => (δ u * e θ + m).im with hY
    have hXm : ∀ u, m ≤ X u := fun u => (spos θ hθ u).1
    have hXY : ∀ u, |Y u| ≤ τ * X u := fun u => (spos θ hθ u).2
    have hXeq : ∀ u, X u = (δ u * e θ).re + m := fun u => by
      simp only [hX, Complex.add_re, Complex.ofReal_re]
    set A := ∑ u, α u * X u with hA
    have hApos : 0 < A := by
      refine Finset.sum_pos' (fun u _ => mul_nonneg (hα0 u) (hm0.le.trans (hXm u)))
        ⟨v, Finset.mem_univ v, mul_pos hαv (hm0.trans_le (hXm v))⟩
    have hLm : fderiv ℝ (gsum r δ) (θ, m) (0, 1) ≠ 0 := by
      have h1 : HasDerivAt (fun m' => gsum r δ (θ, m'))
          (fderiv ℝ (gsum r δ) (θ, m) (0, 1)) m :=
        hF.hasFDerivAt.comp_hasDerivAt m ((hasDerivAt_const m θ).prodMk (hasDerivAt_id m))
      have h2 : HasDerivAt (fun m' => gsum r δ (θ, m'))
          (∑ u, 2 * (α u * -(2 * ((δ u * e θ).re + m) / r ^ 2))) m :=
        HasDerivAt.fun_sum fun u _ => hbump _ _ _ (dm u)
      rw [h1.unique h2]
      have e1 : ∑ u, 2 * (α u * -(2 * ((δ u * e θ).re + m) / r ^ 2)) = -(4 / r ^ 2) * A := by
        rw [hA, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hXeq]; ring
      rw [e1]
      have : 0 < 4 / r ^ 2 * A := mul_pos (by positivity) hApos
      rw [neg_mul]
      exact (neg_neg_of_pos this).ne
    have hmd : DifferentiableAt ℝ mm θ := differentiableAt_of_level hF hLm hmc hlev
    set m' := deriv mm θ with hm'
    have hm'd : HasDerivAt mm m' θ := hmd.hasDerivAt
    -- the derivative of `w` along the curve
    set E1 : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hE1
    set a : ℂ := (m' : ℂ) + (m : ℂ) * Complex.I with ha
    have hw : ∀ u, HasDerivAt (fun y => wpt δ u y (mm y)) (a * E1) θ := by
      intro u
      have h1 : HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) (E1 * Complex.I) θ := by
        have := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
        simpa using this
      have h2 := (hm'd.ofReal_comp.mul h1).const_add (δ u)
      refine h2.congr_deriv ?_
      rw [ha, ← hE1, ← hm]
      ring
    have hq : ∀ u, HasDerivAt (fun y => Complex.normSq (wpt δ u y (mm y)))
        (2 * (X u * m' + Y u * m)) θ := by
      intro u
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hw u)
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hw u)
      have h := (hre.mul hre).add (him.mul him)
      have e1 : (fun y => Complex.normSq (wpt δ u y (mm y))) = fun y =>
          (wpt δ u y (mm y)).re * (wpt δ u y (mm y)).re
            + (wpt δ u y (mm y)).im * (wpt δ u y (mm y)).im :=
        funext fun y => Complex.normSq_apply _
      rw [e1]
      refine h.congr_deriv ?_
      have hwe : wpt δ u θ m = ((X u : ℂ) + (Y u : ℂ) * Complex.I) * E1 := by
        rw [wpt_eq, hX, hY, hE1]
        congr 1
        exact (Complex.re_add_im _).symm
      have hE : E1.re * E1.re + E1.im * E1.im = 1 := by
        rw [← Complex.normSq_apply, hE1, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      change (a * E1).re * (wpt δ u θ (mm θ)).re + (wpt δ u θ (mm θ)).re * (a * E1).re
        + ((a * E1).im * (wpt δ u θ (mm θ)).im + (wpt δ u θ (mm θ)).im * (a * E1).im) = _
      rw [← hm, hwe, ha]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination (2 * (X u * m' + Y u * m)) * hE
    -- the constraint
    have hcons : ∑ u, α u * (X u * m' + Y u * m) = 0 := by
      have h1 : HasDerivAt (fun y => gsum r δ (y, mm y))
          (∑ u, 2 * (α u * -(2 * (X u * m' + Y u * m) / r ^ 2))) θ :=
        HasDerivAt.fun_sum fun u _ => by
          have := hbump _ _ _ (hq u)
          simpa only [hα, ← hm] using this
      have h2 : HasDerivAt (fun y => gsum r δ (y, mm y)) 0 θ :=
        (hasDerivAt_const θ (gsum r δ (θ, m))).congr_of_eventuallyEq hlev
      have h3 := h1.unique h2
      have e1 : ∑ u, 2 * (α u * -(2 * (X u * m' + Y u * m) / r ^ 2))
          = -(4 / r ^ 2) * ∑ u, α u * (X u * m' + Y u * m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [e1] at h3
      exact (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 (by positivity))
    have hm'b : |m'| ≤ τ * m := by
      have h1 : m' * A = -(m * ∑ u, α u * Y u) := by
        have e1 : ∑ u, α u * (X u * m' + Y u * m) = m' * A + m * ∑ u, α u * Y u := by
          rw [hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [e1] at hcons
        linarith
      have h2 : |∑ u, α u * Y u| ≤ τ * A := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [hA, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [abs_mul, abs_of_nonneg (hα0 u)]
        have := mul_le_mul_of_nonneg_left (hXY u) (hα0 u)
        linarith
      have h3 : |m'| * A ≤ τ * m * A := by
        have e1 : |m'| * A = |m' * A| := by rw [abs_mul, abs_of_pos hApos]
        rw [e1, h1, abs_neg, abs_mul, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h2 hm0.le
        linarith
      exact le_of_mul_le_mul_right h3 hApos
    -- the derivative of the angles
    set β : U → ℝ := fun u => deriv Real.smoothTransition
      ((4 * r ^ 2 - Complex.normSq (wpt δ u θ m)) / (3 * r ^ 2)) with hβ
    set c : U → ℝ := fun u => chi r (wpt δ u θ m) with hc
    set A' : U → ℝ := fun u => (m * X u - m' * Y u) / (X u ^ 2 + Y u ^ 2) with hA'
    set C' : U → ℝ := fun u => β u * -(2 * (X u * m' + Y u * m) / (3 * r ^ 2)) with hC'
    set ϑ : U → ℝ := fun u => (wpt δ u θ m).arg with hϑ
    have hterm : ∀ u, HasDerivAt (fun y => chi r (wpt δ u y (mm y)) * (wpt δ u y (mm y)).arg)
        (C' u * ϑ u + c u * A' u) θ := by
      intro u
      have hslit : wpt δ u θ (mm θ) ∈ Complex.slitPlane := Or.inl (wre θ hθ u)
      have harg : HasDerivAt (fun y => (wpt δ u y (mm y)).arg) (A' u) θ := by
        have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ ((hw u).clog_real hslit)
        have e1 : (fun y => (wpt δ u y (mm y)).arg)
            = fun y => (Complex.log (wpt δ u y (mm y))).im :=
          funext fun y => (Complex.log_im _).symm
        rw [e1]
        refine h.congr_deriv ?_
        change (a * E1 / wpt δ u θ (mm θ)).im = A' u
        have hwe : wpt δ u θ m = ((X u : ℂ) + (Y u : ℂ) * Complex.I) * E1 := by
          rw [wpt_eq, hX, hY, hE1]
          congr 1
          exact (Complex.re_add_im _).symm
        have hE0 : E1 ≠ 0 := Complex.exp_ne_zero _
        rw [← hm, hwe, mul_div_mul_right _ _ hE0, ha, Complex.div_im, hA']
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
        ring
      have hchi : HasDerivAt (fun y => chi r (wpt δ u y (mm y))) (C' u) θ := by
        have h := (hasDerivAt_smoothTransition _).comp θ
          (((hq u).const_sub (4 * r ^ 2)).div_const (3 * r ^ 2))
        refine h.congr_deriv ?_
        rw [hC', hβ, ← hm]
        ring
      have h := hchi.mul harg
      rw [← hm] at h
      exact h
    refine ⟨∑ u, (C' u * ϑ u + c u * A' u), ?_, HasDerivAt.fun_sum fun u _ => hterm u, hLm, hm'd⟩
    have hc0 : ∀ u, 0 ≤ c u := fun u => Real.smoothTransition.nonneg _
    have hA'0 : ∀ u, 0 ≤ A' u := by
      intro u
      refine div_nonneg ?_ (by positivity)
      have h1 : |m' * Y u| ≤ τ * m * (τ * X u) := by
        rw [abs_mul]
        exact mul_le_mul hm'b (hXY u) (abs_nonneg _) (by positivity)
      have h2 : τ * τ ≤ 1 := mul_le_one₀ (by linarith) hτ0 (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ m * X u from mul_nonneg hm0.le (hm0.le.trans (hXm u)))
      have h4 := le_abs_self (m' * Y u)
      linarith
    have hv1 : c v * A' v = 1 := by
      have h1 : c v = 1 := by
        refine chi_eq_one hr ?_
        refine le_of_pow_le_pow_left₀ two_ne_zero hr.le ?_
        rw [← Complex.normSq_eq_norm_sq, hqv]
        exact pow_le_pow_left₀ hm0.le hmr.le 2
      have h2 : X v = m := by rw [hXeq, hv, zero_mul, Complex.zero_re, zero_add]
      have h3 : Y v = 0 := by simp [hY, hv]
      have hne : m ≠ 0 := hm0.ne'
      rw [h1, one_mul, hA']
      change (m * X v - m' * Y v) / (X v ^ 2 + Y v ^ 2) = 1
      rw [h2, h3]
      field_simp
      ring
    have hsum1 : 1 ≤ ∑ u, c u * A' u := by
      rw [← hv1]
      exact Finset.single_le_sum (f := fun u => c u * A' u)
        (fun u _ => mul_nonneg (hc0 u) (hA'0 u)) (Finset.mem_univ v)
    have hbad : ∀ u, |C' u * ϑ u| ≤ 8 * M * τ / 3 * 2 := by
      intro u
      have hϑb : |ϑ u| ≤ 2 := by
        have h := Complex.abs_arg_le_pi_div_two_iff.2 (wre θ hθ u).le
        rw [← hm] at h
        exact h.trans (by linarith [Real.pi_le_four])
      have hC : |C' u| ≤ 8 * M * τ / 3 := by
        by_cases hbig : 4 * r ^ 2 < Complex.normSq (wpt δ u θ m)
        · have h0 : β u = 0 := by
            have e1 : Real.smoothTransition =ᶠ[𝓝 ((4 * r ^ 2 - Complex.normSq (wpt δ u θ m))
                / (3 * r ^ 2))] fun _ => 0 := by
              have hneg : (4 * r ^ 2 - Complex.normSq (wpt δ u θ m)) / (3 * r ^ 2) < 0 :=
                div_neg_of_neg_of_pos (by linarith) (by positivity)
              filter_upwards [eventually_lt_nhds hneg] with y hy
              exact Real.smoothTransition.zero_of_nonpos hy.le
            change deriv Real.smoothTransition _ = 0
            rw [e1.deriv_eq, deriv_const]
          have e2 : C' u = 0 := by
            change β u * _ = 0
            rw [h0, zero_mul]
          rw [e2, abs_zero]
          positivity
        have hsm : X u ^ 2 ≤ 4 * r ^ 2 := by
          have h1 : Complex.normSq (wpt δ u θ m) = X u ^ 2 + Y u ^ 2 := by
            rw [wpt_eq, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
              Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.normSq_apply, hX, hY,
              sq, sq]
          nlinarith [sq_nonneg (Y u), not_lt.1 hbig]
        have hX2 : X u ≤ 2 * r := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          linarith
        have hX0 : 0 ≤ X u := hm0.le.trans (hXm u)
        have h1 : |X u * m' + Y u * m| ≤ 4 * τ * r ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_pos hm0]
          have h2 := mul_le_mul_of_nonneg_left hm'b hX0
          have h3 := mul_le_mul_of_nonneg_right (hXY u) hm0.le
          have h4 : X u * m ≤ 2 * r * r := mul_le_mul hX2 hmr.le hm0.le (by positivity)
          have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * τ by positivity)
          linarith
        change |β u * -(2 * (X u * m' + Y u * m) / (3 * r ^ 2))| ≤ _
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (show (0 : ℝ) < 3 * r ^ 2 by positivity)]
        have h2 : 2 * |X u * m' + Y u * m| / (3 * r ^ 2) ≤ 8 * τ / 3 := by
          rw [div_le_iff₀ (by positivity)]
          have e1 : 8 * τ / 3 * (3 * r ^ 2) = 2 * (4 * τ * r ^ 2) := by ring
          rw [e1]
          exact mul_le_mul_of_nonneg_left h1 zero_le_two
        refine (mul_le_mul (hM _) h2 (by positivity) hM0.le).trans_eq ?_
        ring
      rw [abs_mul]
      exact mul_le_mul hC hϑb (abs_nonneg _) (by positivity)
    have hsum2 : |∑ u, C' u * ϑ u| < 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      refine (Finset.sum_le_sum fun u _ => hbad u).trans_lt ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card U : ℝ) ≤ n := by
        rw [hn]
        have : (Fintype.card U : ℝ) ≤ N := by exact_mod_cast hU
        linarith
      have h1 : 8 * M * τ / 3 * 2 ≤ 8 * (M + 1) * (4 * θ₁) / 3 * 2 := by
        have : M * τ ≤ (M + 1) * (4 * θ₁) := mul_le_mul (by linarith) hτ4 hτ0 (by linarith)
        linarith
      refine (mul_le_mul hcard h1 (by positivity) (by linarith)).trans_lt ?_
      have e1 : n * (8 * (M + 1) * (4 * θ₁) / 3 * 2) = 64 / 90 * (30 * n * (M + 1) * θ₁) := by
        ring
      have e2 : 30 * n * (M + 1) * θ₁ = 1 := by
        rw [hθ₁]
        have : 0 < 30 * n * (M + 1) := by linarith
        field_simp
      rw [e1, e2]
      norm_num
    rw [Finset.sum_add_distrib]
    have := (abs_lt.1 hsum2).1
    linarith
  have Hcont : ContinuousOn Hf (Icc (-θ₁) θ₁) := by
    refine continuousOn_finsetSum _ fun u _ => ?_
    have hw : ContinuousOn (fun θ => wpt δ u θ (mm θ)) (Icc (-θ₁) θ₁) :=
      (contDiff_normSq_wpt δ u).continuous.comp_continuousOn (continuousOn_id.prodMk mcont)
    refine ((contDiff_chi r).continuous.comp_continuousOn hw).mul fun θ hθ => ?_
    have hslit : wpt δ u θ (mm θ) ∈ Complex.slitPlane := Or.inl (wre θ (abs_le.2 hθ) u)
    exact Filter.Tendsto.comp (Complex.continuousAt_arg hslit) (hw θ hθ)
  have Hmono : StrictMonoOn Hf (Icc (-θ₁) θ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) Hcont fun θ hθ => ?_
    rw [interior_Icc] at hθ
    obtain ⟨d, hd, H, -⟩ := deriv_pos θ hθ
    rw [H.deriv]
    exact hd
  -- the signs at the ends
  have ends : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 < σ * Hf (σ * θ₁) := by
    intro σ hσ
    have hσθ : |σ * θ₁| ≤ θ₁ := by
      rcases hσ with h | h <;> simp [h, abs_of_pos hθpos]
    have hm := mpos _ hσθ
    have hv1 : chi r (wpt δ v (σ * θ₁) (mm (σ * θ₁))) = 1 ∧
        (wpt δ v (σ * θ₁) (mm (σ * θ₁))).arg = σ * θ₁ := by
      have e1 : wpt δ v (σ * θ₁) (mm (σ * θ₁))
          = (mm (σ * θ₁) : ℂ) * Complex.exp (((σ * θ₁ : ℝ) : ℂ) * Complex.I) := by
        rw [wpt, hv, zero_add]
      refine ⟨chi_eq_one hr ?_, ?_⟩
      · rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hm.1]
        exact hm.2.le
      · rw [e1, Complex.arg_real_mul _ hm.1, Complex.arg_exp_mul_I, toIocMod_eq_self]
        have := abs_le.1 hσθ
        have := Real.pi_gt_three
        constructor <;> linarith
    have other : ∀ u, -κ ≤ σ * (chi r (wpt δ u (σ * θ₁) (mm (σ * θ₁)))
        * (wpt δ u (σ * θ₁) (mm (σ * θ₁))).arg) := by
      intro u
      set w := wpt δ u (σ * θ₁) (mm (σ * θ₁)) with hw
      have hre : 0 < w.re := wre _ hσθ u
      have harg : -κ ≤ σ * w.arg := by
        have him : 0 ≤ (w * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)).im * σ := by
          have e1 : (w * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)).im
              = (δ u * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)).im
                + mm (σ * θ₁) * Real.sin (σ * θ₁ + σ * κ) := by
            rw [hw, wpt, add_mul, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
              Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
          have h1 : 0 ≤ (δ u * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)).im * σ := by
            rcases hδ u with h | h
            · rw [h, zero_mul, Complex.zero_im, zero_mul]
            have e2 : δ u * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)
                = (‖δ u‖ : ℂ) * Complex.exp ((((δ u).arg + σ * κ : ℝ) : ℂ) * Complex.I) := by
              conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (δ u)]
              rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
            rw [e2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_assoc]
            refine mul_nonneg (norm_nonneg _) ?_
            have hb := abs_le.1 h
            have := Real.pi_gt_three
            rcases hσ with h' | h'
            · rw [h', mul_one, one_mul]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            · rw [h']
              have e3 : Real.sin ((δ u).arg + -1 * κ) * -1 = Real.sin (κ - (δ u).arg) := by
                rw [mul_neg_one, ← Real.sin_neg]
                congr 1
                ring
              rw [e3]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          have h2 : 0 ≤ Real.sin (σ * θ₁ + σ * κ) * σ := by
            have := Real.pi_gt_three
            have h3 : 0 ≤ Real.sin (θ₁ + κ) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            rcases hσ with h' | h'
            · rw [h']
              simpa using h3
            · have e3 : Real.sin (σ * θ₁ + σ * κ) * σ = Real.sin (θ₁ + κ) := by
                rw [h', show -1 * θ₁ + -1 * κ = -(θ₁ + κ) by ring, Real.sin_neg, neg_mul_neg,
                  mul_one]
              rw [e3]
              exact h3
          rw [e1, add_mul, mul_assoc]
          exact add_nonneg h1 (mul_nonneg hm.1.le h2)
        have hab := Complex.abs_arg_le_pi_div_two_iff.2 hre.le
        have habs := abs_le.1 hab
        have hw0 : w ≠ 0 := fun h => by
          rw [h, Complex.zero_re] at hre
          exact lt_irrefl _ hre
        have e4 : (w * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)).im
            = ‖w‖ * Real.sin (w.arg + σ * κ) := by
          have e5 : w * Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I)
              = (‖w‖ : ℂ) * Complex.exp (((w.arg + σ * κ : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
            rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
          rw [e5, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        rw [e4, mul_assoc] at him
        have h6 : 0 ≤ Real.sin (w.arg + σ * κ) * σ :=
          nonneg_of_mul_nonneg_right him (norm_pos_iff.2 hw0)
        have := Real.pi_gt_three
        by_contra hc
        rcases hσ with h' | h'
        · rw [h', mul_one, one_mul] at h6
          rw [h', one_mul] at hc
          exact absurd h6 (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt
            (by linarith [not_le.1 hc]) (by linarith)))
        · rw [h'] at h6 hc
          have h7 : 0 < Real.sin (w.arg + -1 * κ) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [not_le.1 hc]) (by linarith)
          linarith
      have hc0 : 0 ≤ chi r w := Real.smoothTransition.nonneg _
      have hc1 : chi r w ≤ 1 := Real.smoothTransition.le_one _
      have e6 : σ * (chi r w * w.arg) = chi r w * (σ * w.arg) := by ring
      rw [e6]
      have h1 := mul_le_mul_of_nonneg_left harg hc0
      have h2 := mul_le_mul_of_nonneg_right hc1 hκpos.le
      linarith
    classical
    have hsum : σ * Hf (σ * θ₁) = θ₁ + ∑ u ∈ Finset.univ.erase v,
        σ * (chi r (wpt δ u (σ * θ₁) (mm (σ * θ₁))) * (wpt δ u (σ * θ₁) (mm (σ * θ₁))).arg) := by
      change σ * ∑ u, _ = _
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv1.1, hv1.2, one_mul]
      congr 1
      rcases hσ with h | h <;> rw [h] <;> ring
    rw [hsum]
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase v) _ (-κ) fun u _ => other u
    rw [nsmul_eq_mul] at h1
    have h2 : ((Finset.univ.erase v).card : ℝ) ≤ n := by
      have : (Finset.univ.erase v).card ≤ N :=
        (Finset.card_le_univ _).trans hU
      rw [hn]
      have : ((Finset.univ.erase v).card : ℝ) ≤ N := by exact_mod_cast this
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hκpos.le
    have h4 : n * κ = θ₁ / 2 := by
      rw [hκ]
      have : n ≠ 0 := by linarith
      field_simp
    linarith
  have hhi : 0 < Hf θ₁ := by simpa using ends 1 (Or.inl rfl)
  have hlo : Hf (-θ₁) < 0 := by
    have := ends (-1) (Or.inr rfl)
    rw [neg_one_mul, neg_one_mul] at this
    linarith
  obtain ⟨θz, hz, hHz⟩ : (0 : ℝ) ∈ Hf '' Ioo (-θ₁) θ₁ :=
    intermediate_value_Ioo (by linarith) Hcont ⟨hlo, hhi⟩
  have hzabs : |θz| ≤ θ₁ := abs_le.2 ⟨hz.1.le, hz.2.le⟩
  have only : ∀ p : ℝ × ℝ, |p.1| ≤ θ₁ → 0 ≤ p.2 → gsum r δ p = 1 → gang r δ p = 0 →
      p = (θz, mm θz) := by
    rintro ⟨θ, m⟩ hθ hm hs ha
    have h1 : m = mm θ := uniq θ hθ m hm hs
    have h2 : Hf θ = 0 := by
      change gang r δ (θ, mm θ) = 0
      rw [← h1]
      exact ha
    have h3 : θ = θz := Hmono.injOn (abs_le.1 hθ) (abs_le.1 hzabs) (h2.trans hHz.symm)
    rw [h1, h3]
  refine ⟨⟨(θz, mm θz), ⟨hzabs, (mpos θz hzabs).1.le, (hmm θz hzabs).2, hHz⟩,
    fun p ⟨h1, h2, h3, h4⟩ => only p h1 h2 h3 h4⟩, fun p h1 h2 h3 h4 => ?_⟩
  rw [only p h1 h2 h3 h4]
  have hsm : ContDiffAt ℝ ∞ (gang r δ) (θz, mm θz) := by
    refine ContDiffAt.sum fun u _ => ?_
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => wpt δ u q.1 q.2) (θz, mm θz) :=
      (contDiff_normSq_wpt δ u).contDiffAt
    have hslit : wpt δ u θz (mm θz) ∈ Complex.slitPlane := Or.inl (wre θz hzabs u)
    have h5 : ContDiffAt ℝ ∞ Complex.arg (wpt δ u θz (mm θz)) := contDiffAt_arg hslit
    exact ((contDiff_chi r).contDiffAt.comp (θz, mm θz) hw).mul
      (ContDiffAt.comp (θz, mm θz) (g := Complex.arg) h5 hw)
  have hdiff : DifferentiableAt ℝ (gang r δ) (θz, mm θz) := hsm.differentiableAt (by simp)
  refine ⟨abs_lt.2 hz, (mpos θz hzabs).1, (mpos θz hzabs).2, hdiff, hsm, fun V h5 h6 => ?_⟩
  obtain ⟨d, hd, H, hLm, hm'⟩ := deriv_pos θz hz
  set m' := deriv mm θz with hm'def
  have hcurve : HasDerivAt (fun θ => (θ, mm θ)) ((1 : ℝ), m') θz :=
    (hasDerivAt_id θz).prodMk hm'
  have hg : HasFDerivAt (gsum r δ) (fderiv ℝ (gsum r δ) (θz, mm θz)) (θz, mm θz) :=
    (((contDiff_gsum r δ).differentiable (by simp)) _).hasFDerivAt
  have h7 : fderiv ℝ (gsum r δ) (θz, mm θz) (1, m') = 0 := by
    have h8 := hg.comp_hasDerivAt θz hcurve
    have h9 : HasDerivAt (fun θ => gsum r δ (θ, mm θ)) 0 θz := by
      refine (hasDerivAt_const θz (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hz.1 hz.2] with θ h
      exact (hmm θ (abs_le.2 h)).2
    exact h8.unique h9
  have H' : HasDerivAt (gang r δ ∘ fun θ => (θ, mm θ)) d θz := H
  have h10 : fderiv ℝ (gang r δ) (θz, mm θz) (1, m') = d :=
    (hdiff.hasFDerivAt.comp_hasDerivAt θz hcurve).unique H'
  have hV : V = V.1 • ((1 : ℝ), m') + (V.2 - V.1 * m') • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hV, map_add, map_smul, map_smul, h7, smul_zero, zero_add, smul_eq_mul] at h5
  have h11 : V.2 - V.1 * m' = 0 := (mul_eq_zero.1 h5).resolve_right hLm
  rw [hV, h11, zero_smul, add_zero, map_smul, h10, smul_eq_mul] at h6
  have h12 : V.1 = 0 := (mul_eq_zero.1 h6).resolve_right hd.ne'
  rw [hV, h11, h12, zero_smul, zero_smul, add_zero]

end Graph

end SmoothAsphericalDimFour.Geometry
