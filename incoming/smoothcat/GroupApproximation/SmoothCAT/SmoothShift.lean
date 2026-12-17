import GroupApproximation.SmoothCAT.LevelSet

/-!
# Level sets with two groups of directions are smooth manifolds

`Φ₁ : E → F₁` and `Φ₂ : E → F₂` are Lipschitz maps on a space of finite dimension, for example
piecewise linear ones. Suppose that there are linear maps `v₁ x : F₁ → E` and `v₂ x : F₂ → E`,
bounded and Lipschitz in `x`, such that near the compact set `{‖Φ₁‖ ≤ b, ‖Φ₂‖ ≤ b}`

* a step `v₁ x a` changes `Φ₁` by `a` (and `Φ₂` in an unknown way),
* a step `v₂ x c` changes `Φ₂` by `c` and does not change `Φ₁`,

where the directions at `x` serve for all points near `x`. Then `{Φ₁ = 0, Φ₂ = 0}` has a smooth
structure (`exists_smooth_structure_of_shifts`). For one map with values in `ℝ` this is
`exists_smooth_structure_of_shift` of the file `HopfDegreeOne/Smooth.lean`.

* Let `G₁`, `G₂` be the convolutions of `Φ₁`, `Φ₂` with a smooth bump function of small radius. The
  equations pass to `G₁`, `G₂` without any error (`exists_smooth_approx`, `Shifts.smooth`). So `0`
  is a regular value of `(G₁, G₂)`.
* For a pair `H = (H₁, H₂)` let `twoStep H p x` be the point that is reached from `x` by a step
  `v₁ p a` which makes `H₁` zero and then a step `v₂ p c` which makes `H₂` zero. If another pair `K`
  vanishes at `x`, then `twoStep K p` leads back from this point to `x` (`Shifts.twoStep_add`).
* So `x ↦ twoStep G x x` is a homeomorphism from `{Φ₁ = 0, Φ₂ = 0}` onto `{G₁ = 0, G₂ = 0}`: the
  points that go to `y` are the fixed points of the contraction `p ↦ twoStep Φ p y`
  (`nonempty_homeomorph_of_shifts`).
-/

namespace SmoothCAT

open Topology Set Filter MeasureTheory Module
open scoped ContDiff NNReal

/-! ### General lemmas -/

theorem norm_three_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

theorem norm_sub_le_of_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (x y : X) : ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hf.dist_le_mul x y

theorem norm_apply_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → F →L[ℝ] E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {a : F} {ε : ℝ} (ha : ‖a‖ ≤ ε) (p q : E) :
    ‖v p a - v q a‖ ≤ K * ‖p - q‖ * ε := by
  have h : ‖(v p - v q) a‖ ≤ K * ‖p - q‖ * ε :=
    ContinuousLinearMap.le_of_opNorm_le_of_le (f := v p - v q) (norm_sub_le_of_lipschitz hv p q) ha
  exact h

/-- A multiple of a small positive number is small. -/
theorem eventually_mul_le (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, c * ε ≤ d := by
  have hc : Continuous fun ε : ℝ ↦ c * ε := continuous_const.mul continuous_id
  have h : ∀ᶠ ε : ℝ in 𝓝 0, c * ε < d :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

theorem eventually_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hε

theorem eventually_norm_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ ≤ ρ := by
  have hc : Continuous fun t : ℝ ↦ ‖t • a‖ := (continuous_id.smul continuous_const).norm
  have h : ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ < ρ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  exact h.mono fun _ h ↦ h.le

/-- A condition that holds near `(x, x, 0)` for all `x` in a compact set holds there with one
`δ`. -/
theorem exists_uniform {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {A : Set E}
    (hA : IsCompact A) {P : E × E × F → Prop}
    (hP : ∀ x ∈ A, ∀ᶠ q : E × E × F in 𝓝 (x, x, 0), P q) :
    ∃ δ > 0, ∀ x ∈ A, ∀ (p z : E) (a : F), ‖p - x‖ ≤ δ → ‖z - x‖ ≤ δ → ‖a‖ ≤ δ → P (p, z, a) := by
  have h : ∀ᶠ q : E × E × F in 𝓝 0, ∀ x ∈ A, P (x + q.1, x + q.2.1, q.2.2) := by
    refine hA.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hc : Continuous fun z : (E × E × F) × E ↦
        (z.2 + z.1.1, z.2 + z.1.2.1, z.1.2.2) := by fun_prop
    exact (hc.tendsto' (0, x) (x, x, 0) (by simp)).eventually (hP x hx)
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨δ, hδ, fun x hx p z a hp hz ha ↦ ?_⟩
  have hm : ((p - x, z - x, a) : E × E × F) ∈ Metric.closedBall 0 δ := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le hp (max_le hz ha)
  have k : P (x + (p - x), x + (z - x), a) := h hm x hx
  rwa [add_sub_cancel, add_sub_cancel] at k

/-- The derivative in a direction in which a map is affine. -/
theorem fderiv_eq_of_shift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiff ℝ ∞ G) {y d : E} {c : F}
    (h : ∀ᶠ t : ℝ in 𝓝 0, G (y + t • d) = G y + t • c) : fderiv ℝ G y d = c := by
  have l1 : HasDerivAt (fun t : ℝ ↦ y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have l2 : HasDerivAt (fun t : ℝ ↦ G y + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (G y)
  have h1 : HasDerivAt (fun t : ℝ ↦ G (y + t • d)) (fderiv ℝ G (y + (0 : ℝ) • d) d) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (hG.differentiable (by simp) _).hasFDerivAt l1
  have h2 : HasDerivAt (fun t : ℝ ↦ G (y + t • d)) c 0 := by
    refine l2.congr_of_eventuallyEq ?_
    filter_upwards [h] with t ht
    exact ht
  rw [zero_smul, add_zero] at h1
  exact h1.unique h2

/-! ### Smoothing -/

/-- A smooth map `G` close to a Lipschitz map `Φ`. If `Φ` grows by `c` along `d` near `x`, then so
does `G`. -/
theorem exists_smooth_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {r : ℝ} (hr : 0 < r) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧
      (∀ (x d : E) (c : F), (∀ u, ‖u‖ ≤ r → Φ (x + u + d) = Φ (x + u) + c) →
        G (x + d) = G x + c) ∧
      ∀ x, ‖G x - Φ x‖ ≤ K * r := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hc : Continuous Φ := hΦ.continuous
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφ : ∀ u, φ.normed μ u ≠ 0 → ‖u‖ < r := by
    intro u hu
    have h1 : u ∈ Function.support (φ.normed μ) := hu
    rw [φ.support_normed_eq] at h1
    exact mem_ball_zero_iff.1 h1
  have hi : ∀ x, Integrable (fun u ↦ φ.normed μ u • Φ (x - u)) μ := by
    intro x
    have h1 : Continuous fun u ↦ φ.normed μ u • Φ (x - u) :=
      φ.continuous_normed.smul (hc.comp (continuous_const.sub continuous_id))
    exact h1.integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right (f' := fun u ↦ Φ (x - u)))
  refine ⟨fun x ↦ ∫ u, φ.normed μ u • Φ (x - u) ∂μ, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hc.locallyIntegrable
  · intro x d c h
    have e : ∀ u, φ.normed μ u • Φ (x + d - u) =
        φ.normed μ u • Φ (x - u) + φ.normed μ u • c := by
      intro u
      by_cases hu : φ.normed μ u = 0
      · simp [hu]
      · have h1 : ‖-u‖ ≤ r := by
          rw [norm_neg]
          exact (hφ u hu).le
        rw [show x + d - u = x + -u + d by abel, h (-u) h1, sub_eq_add_neg x u, smul_add]
    have h3 : ∫ u, φ.normed μ u • Φ (x + d - u) ∂μ =
        ∫ u, (φ.normed μ u • Φ (x - u) + φ.normed μ u • c) ∂μ :=
      integral_congr_ae (Eventually.of_forall e)
    change ∫ u, φ.normed μ u • Φ (x + d - u) ∂μ = (∫ u, φ.normed μ u • Φ (x - u) ∂μ) + c
    rw [h3, integral_add (hi x) (φ.integrable_normed.smul_const c), φ.integral_normed_smul μ c]
  · intro x
    have h4 : ∀ y ∈ Metric.ball x φ.rOut, dist (Φ y) (Φ x) ≤ K * r := by
      intro y hy
      have hy' : dist y x ≤ r := (Metric.mem_ball.1 hy).le
      exact (hΦ.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)
    have h5 := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := μ)
      hc.aestronglyMeasurable h4
    rw [dist_eq_norm] at h5
    exact h5

/-! ### Two steps -/

noncomputable section Steps

variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- The equations for the two groups of directions, for all points and directions at distance at
most `ρ` from a point of `A`. -/
structure Shifts (A : Set E) (v₁ : E → F₁ →L[ℝ] E) (v₂ : E → F₂ →L[ℝ] E) (ρ : ℝ) (H₁ : E → F₁)
    (H₂ : E → F₂) : Prop where
  one : ∀ x ∈ A, ∀ (p z : E) (a : F₁), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖a‖ ≤ ρ →
    H₁ (z + v₁ p a) = H₁ z + a
  two : ∀ x ∈ A, ∀ (p z : E) (c : F₂), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖c‖ ≤ ρ →
    H₁ (z + v₂ p c) = H₁ z
  three : ∀ x ∈ A, ∀ (p z : E) (c : F₂), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖c‖ ≤ ρ →
    H₂ (z + v₂ p c) = H₂ z + c

/-- From `x` a step in the first group of directions at `p` that makes `H₁` zero, then a step in the
second group that makes `H₂` zero. -/
def twoStep (v₁ : E → F₁ →L[ℝ] E) (v₂ : E → F₂ →L[ℝ] E) (H₁ : E → F₁) (H₂ : E → F₂)
    (p x : E) : E :=
  x + v₁ p (-H₁ x) + v₂ p (-H₂ (x + v₁ p (-H₁ x)))

variable {A : Set E} {v₁ : E → F₁ →L[ℝ] E} {v₂ : E → F₂ →L[ℝ] E} {ρ : ℝ} {H₁ : E → F₁}
  {H₂ : E → F₂}

/-- The local equations hold with one `ρ` for all points of a compact set. -/
theorem exists_shifts (hA : IsCompact A)
    (s₁ : ∀ x ∈ A, ∀ᶠ q : E × E × F₁ in 𝓝 (x, x, 0),
      H₁ (q.2.1 + v₁ q.1 q.2.2) = H₁ q.2.1 + q.2.2)
    (s₂ : ∀ x ∈ A, ∀ᶠ q : E × E × F₂ in 𝓝 (x, x, 0),
      H₁ (q.2.1 + v₂ q.1 q.2.2) = H₁ q.2.1 ∧ H₂ (q.2.1 + v₂ q.1 q.2.2) = H₂ q.2.1 + q.2.2) :
    ∃ ρ > 0, Shifts A v₁ v₂ ρ H₁ H₂ := by
  obtain ⟨δ, hδ, u⟩ := exists_uniform hA s₁
  obtain ⟨δ', hδ', u'⟩ := exists_uniform hA s₂
  have l := min_le_left δ δ'
  have l' := min_le_right δ δ'
  refine ⟨min δ δ', lt_min hδ hδ', fun x hx p z a hp hz ha ↦ ?_, fun x hx p z c hp hz hc ↦ ?_,
    fun x hx p z c hp hz hc ↦ ?_⟩
  · exact u x hx p z a (hp.trans l) (hz.trans l) (ha.trans l)
  · exact (u' x hx p z c (hp.trans l') (hz.trans l') (hc.trans l')).1
  · exact (u' x hx p z c (hp.trans l') (hz.trans l') (hc.trans l')).2

theorem Shifts.mono (S : Shifts A v₁ v₂ ρ H₁ H₂) {σ : ℝ} (h : σ ≤ ρ) : Shifts A v₁ v₂ σ H₁ H₂ :=
  ⟨fun x hx p z a hp hz ha ↦ S.one x hx p z a (hp.trans h) (hz.trans h) (ha.trans h),
    fun x hx p z c hp hz hc ↦ S.two x hx p z c (hp.trans h) (hz.trans h) (hc.trans h),
    fun x hx p z c hp hz hc ↦ S.three x hx p z c (hp.trans h) (hz.trans h) (hc.trans h)⟩

/-- The equations pass to the smooth maps of `exists_smooth_approx`. -/
theorem Shifts.smooth (S : Shifts A v₁ v₂ ρ H₁ H₂) {r : ℝ} (hr : r ≤ ρ / 2) {G₁ : E → F₁}
    {G₂ : E → F₂}
    (P₁ : ∀ (x d : E) (c : F₁), (∀ u, ‖u‖ ≤ r → H₁ (x + u + d) = H₁ (x + u) + c) →
      G₁ (x + d) = G₁ x + c)
    (P₂ : ∀ (x d : E) (c : F₂), (∀ u, ‖u‖ ≤ r → H₂ (x + u + d) = H₂ (x + u) + c) →
      G₂ (x + d) = G₂ x + c) : Shifts A v₁ v₂ (ρ / 2) G₁ G₂ := by
  have key : ∀ x z u : E, ‖z - x‖ ≤ ρ / 2 → ‖u‖ ≤ r → ‖z + u - x‖ ≤ ρ := by
    intro x z u hz hu
    have e : z + u - x = z - x + u := by abel
    rw [e]
    linarith [norm_add_le (z - x) u]
  have twice : ∀ s : ℝ, 0 ≤ s → s ≤ ρ / 2 → s ≤ ρ := by
    intro s h0 h
    linarith
  refine ⟨fun x hx p z a hp hz ha ↦ P₁ z _ a fun u hu ↦ ?_, fun x hx p z c hp hz hc ↦ ?_,
    fun x hx p z c hp hz hc ↦ P₂ z _ c fun u hu ↦ ?_⟩
  · exact S.one x hx p (z + u) a (twice _ (norm_nonneg _) hp) (key x z u hz hu)
      (twice _ (norm_nonneg _) ha)
  · have h := P₁ z (v₂ p c) 0 fun u hu ↦
      (S.two x hx p (z + u) c (twice _ (norm_nonneg _) hp) (key x z u hz hu)
        (twice _ (norm_nonneg _) hc)).trans (add_zero _).symm
    exact h.trans (add_zero _)
  · exact S.three x hx p (z + u) c (twice _ (norm_nonneg _) hp) (key x z u hz hu)
      (twice _ (norm_nonneg _) hc)

/-- After the two steps both maps are zero. -/
theorem Shifts.twoStep_zero (S : Shifts A v₁ v₂ ρ H₁ H₂) {x p : E} (hx : x ∈ A)
    (hp : ‖p - x‖ ≤ ρ) (ha : ‖H₁ x‖ ≤ ρ) (hz : ‖v₁ p (-H₁ x)‖ ≤ ρ)
    (hc : ‖H₂ (x + v₁ p (-H₁ x))‖ ≤ ρ) :
    H₁ (twoStep v₁ v₂ H₁ H₂ p x) = 0 ∧ H₂ (twoStep v₁ v₂ H₁ H₂ p x) = 0 := by
  have h0 : ‖x - x‖ ≤ ρ := by
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans ha
  have hz' : ‖x + v₁ p (-H₁ x) - x‖ ≤ ρ := by rwa [add_sub_cancel_left]
  have ha' : ‖-H₁ x‖ ≤ ρ := by rwa [norm_neg]
  have hc' : ‖-H₂ (x + v₁ p (-H₁ x))‖ ≤ ρ := by rwa [norm_neg]
  constructor
  · rw [twoStep, S.two x hx p _ _ hp hz' hc', S.one x hx p x _ hp h0 ha', add_neg_cancel]
  · rw [twoStep, S.three x hx p _ _ hp hz' hc', add_neg_cancel]

/-- If both maps vanish at `x`, then the two steps lead back to `x` from each point
`x + v₁ p a + v₂ p c`. -/
theorem Shifts.twoStep_add (S : Shifts A v₁ v₂ ρ H₁ H₂) {x p : E} (hx : x ∈ A)
    (hp : ‖p - x‖ ≤ ρ) {a : F₁} {c : F₂} (ha : ‖a‖ ≤ ρ) (hz : ‖v₁ p a‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (h1 : H₁ x = 0) (h2 : H₂ x = 0) :
    twoStep v₁ v₂ H₁ H₂ p (x + v₁ p a + v₂ p c) = x := by
  have h0 : ‖x - x‖ ≤ ρ := by
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans ha
  have hz' : ‖x + v₁ p a - x‖ ≤ ρ := by rwa [add_sub_cancel_left]
  have e1 : H₁ (x + v₁ p a + v₂ p c) = a := by
    rw [S.two x hx p _ c hp hz' hc, S.one x hx p x a hp h0 ha, h1, zero_add]
  have e2 : x + v₁ p a + v₂ p c + v₁ p (-a) = x + v₂ p c := by
    rw [map_neg]
    abel
  have e3 : H₂ (x + v₂ p c) = c := by
    rw [S.three x hx p x c hp h0 hc, h2, zero_add]
  rw [twoStep, e1, e2, e3, map_neg, add_neg_cancel_right]

theorem continuous_twoStep (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (h₁ : Continuous H₁)
    (h₂ : Continuous H₂) : Continuous fun x ↦ twoStep v₁ v₂ H₁ H₂ x x := by
  have k : Continuous fun x ↦ x + v₁ x (-H₁ x) := continuous_id.add (hv₁.clm_apply h₁.neg)
  exact k.add (hv₂.clm_apply (h₂.comp k).neg)

/-- For small values of `H₁` and `H₂` the point after the two steps depends on the directions in a
contracting way. -/
theorem contractingWith_twoStep {K : ℝ≥0} {B ε ε' : ℝ} (h₂ : LipschitzWith K H₂)
    (hv₁ : LipschitzWith K v₁) (hv₂ : LipschitzWith K v₂) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B) {y : E}
    (ha : ‖H₁ y‖ ≤ ε) (hc : ∀ p, ‖H₂ (y + v₁ p (-H₁ y))‖ ≤ ε')
    (h : K * ε + K * ε' + B * (K * (K * ε)) ≤ 1 / 2) :
    ContractingWith (1 / 2) fun p ↦ twoStep v₁ v₂ H₁ H₂ p y := by
  refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  change dist (twoStep v₁ v₂ H₁ H₂ p y) (twoStep v₁ v₂ H₁ H₂ q y) ≤ _
  rw [dist_eq_norm, dist_eq_norm, e2]
  have ha' : ‖-H₁ y‖ ≤ ε := by rwa [norm_neg]
  have hc' : ‖-H₂ (y + v₁ p (-H₁ y))‖ ≤ ε' := by
    rw [norm_neg]
    exact hc p
  have e : twoStep v₁ v₂ H₁ H₂ p y - twoStep v₁ v₂ H₁ H₂ q y =
      v₁ p (-H₁ y) - v₁ q (-H₁ y) +
        (v₂ p (-H₂ (y + v₁ p (-H₁ y))) - v₂ q (-H₂ (y + v₁ p (-H₁ y)))) +
        v₂ q (H₂ (y + v₁ q (-H₁ y)) - H₂ (y + v₁ p (-H₁ y))) := by
    simp only [twoStep, map_sub, map_neg]
    abel
  have t1 := norm_apply_sub_le hv₁ ha' p q
  have t2 := norm_apply_sub_le hv₂ hc' p q
  have t3 : ‖H₂ (y + v₁ q (-H₁ y)) - H₂ (y + v₁ p (-H₁ y))‖ ≤ K * (K * ‖p - q‖ * ε) := by
    refine (norm_sub_le_of_lipschitz h₂ _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [add_sub_add_left_eq_sub, norm_sub_rev]
    exact t1
  have t4 := ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₂ q) (hB₂ q) t3
  have t5 := mul_le_mul_of_nonneg_right h (norm_nonneg (p - q))
  rw [e]
  refine (norm_three_le _ _ _).trans ?_
  linarith

/-- If two pairs of maps satisfy the same equations and are close to each other, then their zero
sets are homeomorphic. -/
theorem nonempty_homeomorph_of_shifts [CompleteSpace E] {Φ₁ G₁ : E → F₁} {Φ₂ G₂ : E → F₂} {K : ℝ≥0}
    {B b ε : ℝ} (h₁ : Continuous Φ₁) (h₂ : LipschitzWith K Φ₂) (hv₁ : LipschitzWith K v₁)
    (hv₂ : LipschitzWith K v₂) (hB₁ : ∀ x, ‖v₁ x‖ ≤ B) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B)
    (hA : IsCompact {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b})
    (S : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ ρ Φ₁ Φ₂)
    (T : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ ρ G₁ G₂)
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    (c₁ : ∀ x, ‖G₁ x - Φ₁ x‖ ≤ ε) (c₂ : ∀ x, ‖G₂ x - Φ₂ x‖ ≤ ε)
    (m₀ : ε ≤ b) (m₁ : ε ≤ ρ) (m₂ : B * ε ≤ ρ) (m₃ : (1 + K * B) * ε ≤ ρ)
    (m₄ : (B + B * (1 + K * B)) * ε ≤ ρ)
    (m₅ : (K + K * (1 + K * B) + B * (K * K)) * ε ≤ 1 / 2) :
    Nonempty ({x | Φ₁ x = 0 ∧ Φ₂ x = 0} ≃ₜ {y | G₁ y = 0 ∧ G₂ y = 0}) := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (c₁ 0)
  have p0 : ∀ x : E, ‖x - x‖ ≤ ρ := by
    intro x
    rw [sub_self, norm_zero]
    exact ε0.trans m₁
  have mv : ∀ (p : E) (a : F₁), ‖a‖ ≤ ε → ‖v₁ p a‖ ≤ B * ε := fun p a ha ↦
    ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₁ p) (hB₁ p) ha
  -- on each of the two zero sets the maps of the other pair are small
  have sG₁ : ∀ x, Φ₁ x = 0 → ‖G₁ x‖ ≤ ε := by
    intro x hx
    have h := c₁ x
    rwa [hx, sub_zero] at h
  have sΦ₁ : ∀ y, G₁ y = 0 → ‖Φ₁ y‖ ≤ ε := by
    intro y hy
    have h := c₁ y
    rwa [hy, zero_sub, norm_neg] at h
  have sΦ : ∀ y, G₂ y = 0 → ‖Φ₂ y‖ ≤ ε := by
    intro y hy
    have h := c₂ y
    rwa [hy, zero_sub, norm_neg] at h
  have near : ∀ x z, ‖z - x‖ ≤ B * ε → ‖Φ₂ z - Φ₂ x‖ ≤ K * (B * ε) := fun x z hz ↦
    (norm_sub_le_of_lipschitz h₂ z x).trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
  have sG₂ : ∀ x, Φ₂ x = 0 → ∀ z, ‖z - x‖ ≤ B * ε → ‖G₂ z‖ ≤ (1 + K * B) * ε := by
    intro x hx z hz
    have h3 := near x z hz
    rw [hx, sub_zero] at h3
    have h4 := norm_add_le (G₂ z - Φ₂ z) (Φ₂ z)
    rw [sub_add_cancel] at h4
    linarith [c₂ z]
  have sΦ₂ : ∀ y, G₂ y = 0 → ∀ z, ‖z - y‖ ≤ B * ε → ‖Φ₂ z‖ ≤ (1 + K * B) * ε := by
    intro y hy z hz
    have h3 := near y z hz
    have h4 := norm_add_le (Φ₂ z - Φ₂ y) (Φ₂ y)
    rw [sub_add_cancel] at h4
    linarith [sΦ y hy]
  -- the way there, and the way back
  have fwd : ∀ x, Φ₁ x = 0 → Φ₂ x = 0 →
      (G₁ (twoStep v₁ v₂ G₁ G₂ x x) = 0 ∧ G₂ (twoStep v₁ v₂ G₁ G₂ x x) = 0) ∧
        twoStep v₁ v₂ Φ₁ Φ₂ x (twoStep v₁ v₂ G₁ G₂ x x) = x := by
    intro x hx1 hx2
    have xA : x ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := by
      refine ⟨?_, ?_⟩
      · rw [hx1, norm_zero]
        exact ε0.trans m₀
      · rw [hx2, norm_zero]
        exact ε0.trans m₀
    have a1 := sG₁ x hx1
    have a1' : ‖-G₁ x‖ ≤ ε := by rwa [norm_neg]
    have a2 := mv x _ a1'
    have a3 : ‖G₂ (x + v₁ x (-G₁ x))‖ ≤ (1 + K * B) * ε :=
      sG₂ x hx2 _ (by rwa [add_sub_cancel_left])
    have a3' : ‖-G₂ (x + v₁ x (-G₁ x))‖ ≤ (1 + K * B) * ε := by rwa [norm_neg]
    exact ⟨T.twoStep_zero xA (p0 x) (a1.trans m₁) (a2.trans m₂) (a3.trans m₃),
      S.twoStep_add xA (p0 x) (a1'.trans m₁) (a2.trans m₂) (a3'.trans m₃) hx1 hx2⟩
  have con : ∀ y, G₁ y = 0 → G₂ y = 0 →
      ContractingWith (1 / 2) fun p ↦ twoStep v₁ v₂ Φ₁ Φ₂ p y := by
    intro y hy1 hy2
    have a1 := sΦ₁ y hy1
    have a1' : ‖-Φ₁ y‖ ≤ ε := by rwa [norm_neg]
    have a3 : ∀ p, ‖Φ₂ (y + v₁ p (-Φ₁ y))‖ ≤ (1 + K * B) * ε := fun p ↦
      sΦ₂ y hy2 _ (by rw [add_sub_cancel_left]; exact mv p _ a1')
    exact contractingWith_twoStep h₂ hv₁ hv₂ hB₂ a1 a3 (by linarith)
  let g : {x | Φ₁ x = 0 ∧ Φ₂ x = 0} → {y | G₁ y = 0 ∧ G₂ y = 0} := fun x ↦
    ⟨twoStep v₁ v₂ G₁ G₂ x x, (fwd x x.2.1 x.2.2).1⟩
  have hgc : Continuous g := by
    have h : Continuous fun x : {x | Φ₁ x = 0 ∧ Φ₂ x = 0} ↦ twoStep v₁ v₂ G₁ G₂ (x : E) (x : E) :=
      (continuous_twoStep hv₁.continuous hv₂.continuous hG₁ hG₂).comp continuous_subtype_val
    exact h.subtype_mk _
  have hginj : Function.Injective g := by
    intro x x' h
    have h0 : twoStep v₁ v₂ G₁ G₂ (x : E) (x : E) = twoStep v₁ v₂ G₁ G₂ (x' : E) (x' : E) :=
      congrArg Subtype.val h
    have k := (fwd x x.2.1 x.2.2).2
    have k' := fwd x' x'.2.1 x'.2.2
    rw [h0] at k
    exact Subtype.ext ((con _ k'.1.1 k'.1.2).fixedPoint_unique' k k'.2)
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy1, hy2⟩
    obtain ⟨x, hx⟩ : ∃ x, twoStep v₁ v₂ Φ₁ Φ₂ x y = x :=
      ⟨_, (con y hy1 hy2).fixedPoint_isFixedPt⟩
    have yA : y ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := ⟨(sΦ₁ y hy1).trans m₀, (sΦ y hy2).trans m₀⟩
    have a1 := sΦ₁ y hy1
    have a1' : ‖-Φ₁ y‖ ≤ ε := by rwa [norm_neg]
    have a2 := mv x _ a1'
    have a3 : ‖Φ₂ (y + v₁ x (-Φ₁ y))‖ ≤ (1 + K * B) * ε :=
      sΦ₂ y hy2 _ (by rwa [add_sub_cancel_left])
    have a3' : ‖-Φ₂ (y + v₁ x (-Φ₁ y))‖ ≤ (1 + K * B) * ε := by rwa [norm_neg]
    have a4 := ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₂ x) (hB₂ x) a3'
    have hp : ‖x - y‖ ≤ ρ := by
      have e : x - y = v₁ x (-Φ₁ y) + v₂ x (-Φ₂ (y + v₁ x (-Φ₁ y))) := by
        rw [sub_eq_iff_eq_add', ← add_assoc]
        exact hx.symm
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have z := S.twoStep_zero yA hp (a1.trans m₁) (a2.trans m₂) (a3.trans m₃)
    have k : twoStep v₁ v₂ G₁ G₂ x (twoStep v₁ v₂ Φ₁ Φ₂ x y) = y :=
      T.twoStep_add yA hp (a1'.trans m₁) (a2.trans m₂) (a3'.trans m₃) hy1 hy2
    rw [hx] at z k
    exact ⟨⟨x, z⟩, Subtype.ext k⟩
  have hcl : IsClosed {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
    have k1 : IsClosed {x | Φ₁ x = 0} := isClosed_eq h₁ continuous_const
    have k2 : IsClosed {x | Φ₂ x = 0} := isClosed_eq h₂.continuous continuous_const
    exact k1.inter k2
  have hM : IsCompact {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
    refine hA.of_isClosed_subset hcl ?_
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [hx1, norm_zero]
      exact ε0.trans m₀
    · rw [hx2, norm_zero]
      exact ε0.trans m₀
  haveI : CompactSpace {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := isCompact_iff_compactSpace.1 hM
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩) hgc⟩

end Steps

/-! ### The theorem -/

open scoped Manifold

/-- **Level sets with two groups of directions are smooth manifolds.** The first group of directions
changes `Φ₁` with speed one, and `Φ₂` in an unknown way; the second group changes `Φ₂` with speed
one and leaves `Φ₁` alone. -/
theorem exists_smooth_structure_of_shifts {n : ℕ} {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (hE : finrank ℝ E = n + finrank ℝ F₁ + finrank ℝ F₂)
    {Φ₁ : E → F₁} {Φ₂ : E → F₂} {v₁ : E → F₁ →L[ℝ] E} {v₂ : E → F₂ →L[ℝ] E} {K : ℝ≥0} {B b : ℝ}
    (h₁ : LipschitzWith K Φ₁) (h₂ : LipschitzWith K Φ₂) (hv₁ : LipschitzWith K v₁)
    (hv₂ : LipschitzWith K v₂) (hB₁ : ∀ x, ‖v₁ x‖ ≤ B) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B) (hb : 0 < b)
    (hA : IsCompact {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b})
    (s₁ : ∀ x, ‖Φ₁ x‖ ≤ b → ‖Φ₂ x‖ ≤ b → ∀ᶠ q : E × E × F₁ in 𝓝 (x, x, 0),
      Φ₁ (q.2.1 + v₁ q.1 q.2.2) = Φ₁ q.2.1 + q.2.2)
    (s₂ : ∀ x, ‖Φ₁ x‖ ≤ b → ‖Φ₂ x‖ ≤ b → ∀ᶠ q : E × E × F₂ in 𝓝 (x, x, 0),
      Φ₁ (q.2.1 + v₂ q.1 q.2.2) = Φ₁ q.2.1 ∧ Φ₂ (q.2.1 + v₂ q.1 q.2.2) = Φ₂ q.2.1 + q.2.2) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) {x | Φ₁ x = 0 ∧ Φ₂ x = 0},
      IsManifold (𝓡 n) ∞ {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ρ, hρ, S⟩ := exists_shifts (v₁ := v₁) (v₂ := v₂) (H₁ := Φ₁) (H₂ := Φ₂) hA
    (fun x hx ↦ s₁ x hx.1 hx.2) (fun x hx ↦ s₂ x hx.1 hx.2)
  have hρ' : 0 < ρ / 2 := half_pos hρ
  -- `ε` bounds the distance of the smooth maps, `r` is the radius of the bump function
  obtain ⟨ε, ⟨⟨⟨⟨⟨m₀, m₁⟩, m₂⟩, m₃⟩, m₄⟩, m₅⟩, hε⟩ :=
    (((((((eventually_mul_le 1 hb).and (eventually_mul_le 1 hρ')).and
      (eventually_mul_le B hρ')).and (eventually_mul_le (1 + K * B) hρ')).and
      (eventually_mul_le (B + B * (1 + K * B)) hρ')).and
      (eventually_mul_le (K + K * (1 + K * B) + B * (K * K)) one_half_pos)).and
      eventually_pos).exists
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ :=
    (((eventually_mul_le K hε).and (eventually_mul_le 1 hρ')).and eventually_pos).exists
  obtain ⟨G₁, hG₁, P₁, c₁⟩ := exists_smooth_approx h₁ hr
  obtain ⟨G₂, hG₂, P₂, c₂⟩ := exists_smooth_approx h₂ hr
  have T : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ (ρ / 2) G₁ G₂ :=
    S.smooth (by linarith) P₁ P₂
  obtain ⟨e⟩ := nonempty_homeomorph_of_shifts h₁.continuous h₂ hv₁ hv₂ hB₁ hB₂ hA
    (S.mono (half_le_self hρ.le)) T hG₁.continuous hG₂.continuous (fun x ↦ (c₁ x).trans r1)
    (fun x ↦ (c₂ x).trans r1) (by linarith) (by linarith) m₂ m₃ m₄ m₅
  -- `0` is a regular value of `(G₁, G₂)`
  refine exists_smooth_structure_of_level (F := F₁ × F₂) (N := {y | G₁ y = 0 ∧ G₂ y = 0})
    (by rw [hE, Module.finrank_prod, add_assoc]) ?_ e
  rintro y ⟨hy1, hy2⟩
  have y1 : ‖Φ₁ y‖ ≤ b := by
    have h := (c₁ y).trans r1
    rw [hy1, zero_sub, norm_neg] at h
    linarith
  have y2 : ‖Φ₂ y‖ ≤ b := by
    have h := (c₂ y).trans r1
    rw [hy2, zero_sub, norm_neg] at h
    linarith
  have yA : y ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := ⟨y1, y2⟩
  have p0 : ‖y - y‖ ≤ ρ / 2 := by
    rw [sub_self, norm_zero]
    exact hρ'.le
  have d11 : ∀ a : F₁, fderiv ℝ G₁ y (v₁ y a) = a := by
    intro a
    refine fderiv_eq_of_shift hG₁ ?_
    filter_upwards [eventually_norm_smul_le a hρ'] with t ht
    have h := T.one y yA y y (t • a) p0 p0 ht
    rwa [map_smul] at h
  have d12 : ∀ c : F₂, fderiv ℝ G₁ y (v₂ y c) = 0 := by
    intro c
    refine fderiv_eq_of_shift hG₁ ?_
    filter_upwards [eventually_norm_smul_le c hρ'] with t ht
    have h := T.two y yA y y (t • c) p0 p0 ht
    rw [map_smul] at h
    rw [h, smul_zero, add_zero]
  have d22 : ∀ c : F₂, fderiv ℝ G₂ y (v₂ y c) = c := by
    intro c
    refine fderiv_eq_of_shift hG₂ ?_
    filter_upwards [eventually_norm_smul_le c hρ'] with t ht
    have h := T.three y yA y y (t • c) p0 p0 ht
    rwa [map_smul] at h
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d : fderiv ℝ (fun z ↦ (G₁ z, G₂ z)) y = (fderiv ℝ G₁ y).prod (fderiv ℝ G₂ y) :=
    ((hG₁.differentiable hne y).hasFDerivAt.prodMk (hG₂.differentiable hne y).hasFDerivAt).fderiv
  refine ⟨fun z ↦ (G₁ z, G₂ z), hG₁.prodMk hG₂, ?_, Eventually.of_forall fun z ↦
    ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩⟩
  rw [d]
  rintro ⟨a, c⟩
  refine ⟨v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a)), Prod.ext ?_ ?_⟩
  · change fderiv ℝ G₁ y (v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a))) = a
    rw [map_add, d11, d12, add_zero]
  · change fderiv ℝ G₂ y (v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a))) = c
    rw [map_add, d22, add_sub_cancel]

end SmoothCAT
