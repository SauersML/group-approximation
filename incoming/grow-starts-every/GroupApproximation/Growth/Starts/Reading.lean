import GroupApproximation.Growth.Starts.EveryStatement
import GroupApproximation.Growth.Starts.Statement

/-!
# What the limit of the exclusion process says about test functions

A product of test functions along a process is one bounded continuous function of its rescaled
heights at finitely many places and times (`exists_reading`).  So if the exclusion process with one
fixed parameter has a limit (`HasLimit` for this parameter), then its mean
has a limit that depends on the limit of the starts only, neither on the asymmetry nor on the starts
themselves (`exists_limit`).  Therefore the mean depends continuously on the start, uniformly in the
scale (`near_starts`).

Everything here is relative to that limit, or it is about the units.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth.Starts

open Law

/-! ### The units -/

section Units

variable {T : ℝ}

theorem scale_pos (hT : 0 < T) : 0 < scale T :=
  Real.rpow_pos_of_pos (by linarith) _

theorem scale_cube (hT : 0 < T) : scale T ^ 3 = T / 2 := by
  have h : 0 ≤ T / 2 := by linarith
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

theorem scale_sq (hT : 0 < T) : (T / 2) ^ (2 / 3 : ℝ) = scale T ^ 2 := by
  have h : 0 ≤ T / 2 := by linarith
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

theorem scale_inv (hT : 0 < T) : (T / 2) ^ (-(1 / 3) : ℝ) = (scale T)⁻¹ := by
  have h : 0 ≤ T / 2 := by linarith
  unfold scale
  rw [Real.rpow_neg h]

theorem one_le_scale (hT : 2 ≤ T) : 1 ≤ scale T :=
  Real.one_le_rpow (by linarith) (by norm_num)

theorem tendsto_scale {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j ↦ scale (T j)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (hT.atTop_div_const two_pos)

theorem rescaled_eq (hT : 0 < T) (X : ℝ≥0 → Front) (u s : ℝ) :
    rescaled T X (u / 2, s / 2) =
      -(((X (s * scale T ^ 3).toNNReal ⌊u * scale T ^ 2⌋ : ℝ) - s * scale T ^ 3 / 2) /
        scale T) := by
  change -((T / 2) ^ (-(1 / 3) : ℝ) * ((X (s / 2 * T).toNNReal
    ⌊2 * (u / 2) * (T / 2) ^ (2 / 3 : ℝ)⌋ : ℝ) - s / 2 * T / 2)) = _
  have e1 : s / 2 * T = s * scale T ^ 3 := by
    rw [scale_cube hT]
    ring
  have e2 : 2 * (u / 2) * scale T ^ 2 = u * scale T ^ 2 := by ring
  rw [scale_inv hT, scale_sq hT, e1, e2]
  exact congrArg Neg.neg (div_eq_inv_mul _ _).symm

theorem rescaled_start (hT : 0 < T) (h : Front) (x : ℝ) :
    rescaled T (fun _ ↦ h) (x, 0) = -((h ⌊2 * x * scale T ^ 2⌋ : ℝ) / scale T) := by
  change -((T / 2) ^ (-(1 / 3) : ℝ) *
    ((h ⌊2 * x * (T / 2) ^ (2 / 3 : ℝ)⌋ : ℝ) - 0 * T / 2)) = _
  rw [scale_inv hT, scale_sq hT, zero_mul, zero_div, sub_zero]
  exact congrArg Neg.neg (div_eq_inv_mul _ _).symm

/-- At a site the rescaled start is the height there. -/
theorem rescaled_site (hT : 0 < T) (h : Front) (x : ℤ) :
    rescaled T (fun _ ↦ h) (x / scale T ^ 2 / 2, 0) = -((h x : ℝ) / scale T) := by
  have h1 : scale T ^ 2 ≠ 0 := (pow_pos (scale_pos hT) 2).ne'
  have e : 2 * ((x : ℝ) / scale T ^ 2 / 2) * scale T ^ 2 = x := by
    have h2 : (x : ℝ) / scale T ^ 2 * scale T ^ 2 = x := div_mul_cancel₀ _ h1
    linarith
  rw [rescaled_start hT, e, Int.floor_intCast]

end Units

/-! ### Reading test functions -/

theorem onFront_eq {S : Type} (y : S → ℝ) (s : ℝ) (F : (S → ℝ) → ℝ) {T : ℝ} (hT : 0 < T)
    {Ω : Type} (X : ℝ≥0 → Ω → Front) (ω : Ω) :
    onFront (place y (scale T)) (scale T) s F (X (s * scale T ^ 3).toNNReal ω) =
      F fun x ↦ -rescaled T (fun t ↦ X t ω) (y x / 2, s / 2) := by
  unfold onFront
  refine congrArg F (funext fun x ↦ ?_)
  rw [rescaled_eq hT, neg_neg]
  rfl

section Read

variable {S : Type} [Fintype S]

theorem exists_bounded {F : (S → ℝ) → ℝ} (hF : Law.IsTest F) :
    ∃ g : BoundedContinuousFunction (Fin (Fintype.card S) → ℝ) ℝ,
      ∀ z, g z = F fun x ↦ -z (Fintype.equivFin S x) := by
  obtain ⟨L, hL⟩ := hF.lipschitz
  have h1 : Continuous fun z : Fin (Fintype.card S) → ℝ ↦
      F fun x ↦ -z (Fintype.equivFin S x) :=
    hL.continuous.comp (continuous_pi fun x ↦ (continuous_apply _).neg)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h1 1 fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF.nonneg _)]
    exact hF.le_one _, fun z ↦ rfl⟩

/-- **A product of test functions along a process is a bounded continuous function of its rescaled
heights** at finitely many places and times.  The function does not depend on the scale. -/
theorem exists_reading (y : S → ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : Law.IsTest Ψ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) : (∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) → ∀ s : ℝ, 0 < s →
    ∃ (n : ℕ) (pts : Fin n → ℝ × ℝ) (g : BoundedContinuousFunction (Fin n → ℝ) ℝ),
      (∀ i, 0 < (pts i).2) ∧ ∀ T : ℝ, 0 < T → ∀ (Ω : Type) (X : ℝ≥0 → Ω → Front) (ω : Ω),
        lineChain X (s * scale T ^ 3) (onFronts (place y (scale T)) (scale T) s l)
          (atEnd (place y (scale T)) (scale T) s l Ψ) ω =
            g fun i ↦ rescaled T (fun t ↦ X t ω) (pts i) := by
  induction l with
  | nil =>
    intro _ s hs
    obtain ⟨g, hg⟩ := exists_bounded hΨ
    refine ⟨Fintype.card S, fun i ↦ (y ((Fintype.equivFin S).symm i) / 2, s / 2), g,
      fun _ ↦ half_pos hs, fun T hT Ω X ω ↦ ?_⟩
    change onFront (place y (scale T)) (scale T) s Ψ (X (s * scale T ^ 3).toNNReal ω) = _
    rw [hg, onFront_eq y s Ψ hT X ω]
    refine congrArg Ψ (funext fun x ↦ ?_)
    change _ = -rescaled T (fun t ↦ X t ω)
      (y ((Fintype.equivFin S).symm (Fintype.equivFin S x)) / 2, s / 2)
    rw [Equiv.symm_apply_apply]
  | cons p l ih =>
    intro hl s hs
    obtain ⟨F, τ⟩ := p
    have hF : Law.IsTest F := (hl (F, τ) List.mem_cons_self).1
    have hτ : 0 < τ := (hl (F, τ) List.mem_cons_self).2
    obtain ⟨n, pts, g, hpts, hg⟩ := ih (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) (s + τ)
      (add_pos hs hτ)
    obtain ⟨g₀, hg₀⟩ := exists_bounded hF
    obtain ⟨q, hq⟩ : ∃ q : Fin (Fintype.card S) → ℝ × ℝ,
        q = fun i ↦ (y ((Fintype.equivFin S).symm i) / 2, s / 2) := ⟨_, rfl⟩
    have hq1 : ∀ i, 0 < (q i).2 := fun i ↦ by
      rw [hq]
      exact half_pos hs
    have hq2 : ∀ x, q (Fintype.equivFin S x) = (y x / 2, s / 2) := fun x ↦ by
      rw [hq]
      change (y ((Fintype.equivFin S).symm (Fintype.equivFin S x)) / 2, s / 2) = _
      rw [Equiv.symm_apply_apply]
    refine ⟨Fintype.card S + n, Fin.append q pts,
      g₀.compContinuous ⟨fun (z : Fin (Fintype.card S + n) → ℝ) i ↦ z (Fin.castAdd n i),
          continuous_pi fun i ↦ continuous_apply _⟩ *
        g.compContinuous ⟨fun (z : Fin (Fintype.card S + n) → ℝ) i ↦
          z (Fin.natAdd (Fintype.card S) i), continuous_pi fun i ↦ continuous_apply _⟩,
      fun i ↦ ?_, fun T hT Ω X ω ↦ ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Fin.append_left]
        exact hq1 i
      · rw [Fin.append_right]
        exact hpts i
    · have h1 := onFront_eq y s F hT X ω
      have h2 := hg T hT Ω X ω
      have e : s * scale T ^ 3 + τ * scale T ^ 3 = (s + τ) * scale T ^ 3 := by ring
      change onFront (place y (scale T)) (scale T) s F (X (s * scale T ^ 3).toNNReal ω) *
          lineChain X (s * scale T ^ 3 + τ * scale T ^ 3)
            (onFronts (place y (scale T)) (scale T) (s + τ) l)
            (atEnd (place y (scale T)) (scale T) (s + τ) l Ψ) ω =
        g₀ (fun i ↦ rescaled T (fun t ↦ X t ω) (Fin.append q pts (Fin.castAdd n i))) *
          g (fun i ↦ rescaled T (fun t ↦ X t ω)
            (Fin.append q pts (Fin.natAdd (Fintype.card S) i)))
      have e1 : (fun i ↦ rescaled T (fun t ↦ X t ω)
          (Fin.append q pts (Fin.natAdd (Fintype.card S) i))) =
            fun i ↦ rescaled T (fun t ↦ X t ω) (pts i) :=
        funext fun i ↦ by rw [Fin.append_right]
      have e2 : (fun i ↦ rescaled T (fun t ↦ X t ω) (Fin.append q pts (Fin.castAdd n i))) =
          fun i ↦ rescaled T (fun t ↦ X t ω) (q i) :=
        funext fun i ↦ by rw [Fin.append_left]
      have e3 : (fun x ↦ -rescaled T (fun t ↦ X t ω) (q (Fintype.equivFin S x))) =
          fun x ↦ -rescaled T (fun t ↦ X t ω) (y x / 2, s / 2) :=
        funext fun x ↦ by rw [hq2]
      rw [e, h1, h2, e1, e2, hg₀]
      exact congrArg (fun z ↦ F z * g fun i ↦ rescaled T (fun t ↦ X t ω) (pts i)) e3.symm

/-- Without window moves the size of the windows does not matter. -/
theorem growsFrom_windows {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c : ℝ}
    {h₀ : Front} {X : ℝ≥0 → Ω → Front} (h : GrowsFrom P m c 0 h₀ X) (m' : ℕ) :
    GrowsFrom P m' c 0 h₀ X := by
  have e : ∀ G : Front → ℝ, lineGen m (1 + c) c 0 G = lineGen m' (1 + c) c 0 G := fun G ↦ by
    funext g
    unfold lineGen
    simp only [zero_mul]
  refine ⟨h.prob, h.measurable, h.start, h.right, fun G hG s t hst l hl ↦ ?_⟩
  rw [← e G]
  exact h.martingale G hG s t hst l hl

/-- **The means of test functions have a limit that depends on the limit of the starts only.** -/
theorem exists_limit {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    {c : ℝ} (H : HasLimit 0 {(c, 0)} limit) (y : S → ℝ) {Ψ : (S → ℝ) → ℝ} (hΨ : Law.IsTest Ψ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2) {s : ℝ}
    (hs : 0 < s) : ∃ Λ : C(ℝ, ℝ) → ℝ, ∀ (m : ℕ) (f : C(ℝ, ℝ)) (T : ℕ → ℝ)
      (h : ℕ → Front), StartsConverge T h f → ∀ (Ω : ℕ → Type)
        (_ : ∀ j, MeasurableSpace (Ω j)) (P : ∀ j, Measure (Ω j))
        (X : ∀ j, ℝ≥0 → Ω j → Front), (∀ j, GrowsFrom (P j) m c 0 (h j) (X j)) →
        Tendsto (fun j ↦ pathMean (P j) (X j) y (scale (T j)) s l Ψ) atTop (𝓝 (Λ f)) := by
  obtain ⟨n, pts, g, hpts, hg⟩ := exists_reading y hΨ l hl s hs
  refine ⟨fun f ↦ ∫ z, g z ∂(limit f n pts : Measure (Fin n → ℝ)),
    fun m f T h hconv Ω _ P X hX ↦ ?_⟩
  refine (H (c, 0) (Set.mem_singleton _) f T h hconv n pts hpts Ω _ P X
    (fun j ↦ growsFrom_windows (hX j) 0) g).congr' ?_
  filter_upwards [hconv.times.eventually_gt_atTop 0] with j hj
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hg (T j) hj (Ω j) (X j) ω).symm)

end Read

/-! ### Convergent starts -/

/-- Rescaled as in `StartsConverge`, the limit has the opposite sign and the place is halved.  This
is the limit in our units. -/
noncomputable def turned (f : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  -f (x / 2)

theorem continuous_turned (f : C(ℝ, ℝ)) : Continuous (turned f) :=
  (f.continuous.comp (continuous_id.div_const 2)).neg

/-- Convergent starts are close to the limit in the sense of `IsNear`. -/
theorem near_of_converge {T : ℕ → ℝ} {h : ℕ → Front} {f : C(ℝ, ℝ)} (hc : StartsConverge T h f) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ x, |turned f x| ≤ A * (1 + |x|)) ∧
      ∀ δ > 0, ∀ B : ℝ, ∀ᶠ j in atTop, IsNear A δ B (scale (T j)) (turned f) (h j) := by
  obtain ⟨A, hA⟩ := hc.bound
  have hA0 : 0 ≤ A := by
    have h1 := (abs_nonneg _).trans (hA 0 0)
    rwa [abs_zero, add_zero, mul_one] at h1
  refine ⟨A, hA0, fun x ↦ ?_, fun δ hδ B ↦ ?_⟩
  · have h1 : Tendsto (fun j ↦ rescaled (T j) (fun _ ↦ h j) (x / 2, 0)) atTop (𝓝 (f (x / 2))) :=
      (hc.conv |x / 2|).tendsto_at
        (show x / 2 ∈ Icc (-|x / 2|) |x / 2| from ⟨neg_abs_le _, le_abs_self _⟩)
    have h2 : |f (x / 2)| ≤ A * (1 + |x / 2|) := le_of_tendsto' h1.abs fun j ↦ hA j (x / 2)
    have h3 : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
    have h4 : A * (1 + |x| / 2) ≤ A * (1 + |x|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) hA0
    unfold turned
    rw [abs_neg]
    rw [h3] at h2
    exact h2.trans h4
  · have h1 := Metric.tendstoUniformlyOn_iff.1 (hc.conv |B|) δ hδ
    filter_upwards [h1, hc.times.eventually_gt_atTop 0] with j h1 hT
    have hρ := scale_pos hT
    have hρ2 : 0 < scale (T j) ^ 2 := pow_pos hρ 2
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have h2 : (x : ℝ) / scale (T j) ^ 2 / 2 ∈ Icc (-|B|) |B| := by
        refine abs_le.1 ?_
        rw [abs_div, abs_div, abs_two, abs_of_pos hρ2]
        have h3 : |(x : ℝ)| / scale (T j) ^ 2 ≤ B := (div_le_iff₀ hρ2).2 hx
        have h4 : 0 ≤ |(x : ℝ)| / scale (T j) ^ 2 := by positivity
        linarith [le_abs_self B]
      have h3 := h1 _ h2
      rw [rescaled_site hT, Real.dist_eq] at h3
      have e : (h j x : ℝ) / scale (T j) - turned f (x / scale (T j) ^ 2) =
          f (x / scale (T j) ^ 2 / 2) - -((h j x : ℝ) / scale (T j)) := by
        unfold turned
        ring
      rw [e]
      exact h3.le
    · have h2 := hA j (x / scale (T j) ^ 2 / 2)
      rw [rescaled_site hT, abs_neg, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, abs_div, abs_two,
        abs_div, abs_of_pos hρ2] at h2
      have h3 : 0 ≤ |(x : ℝ)| / scale (T j) ^ 2 := by positivity
      have h4 : A * scale (T j) * (1 + |(x : ℝ)| / scale (T j) ^ 2 / 2) ≤
          A * scale (T j) * (1 + |(x : ℝ)| / scale (T j) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hρ.le)
      linarith

/-- Fronts that are close to the limit converge. -/
theorem converge_of_near {T : ℕ → ℝ} {v : ℕ → Front} {f : C(ℝ, ℝ)} {A : ℝ}
    (hT : Tendsto T atTop atTop) (h2 : ∀ j, 2 ≤ T j) (hA : 0 ≤ A)
    (hg : ∀ j (x : ℤ), |(v j x : ℝ)| ≤ A * scale (T j) * (1 + |(x : ℝ)| / scale (T j) ^ 2))
    (hn : ∀ δ > 0, ∀ B : ℝ, ∀ᶠ j in atTop, ∀ x : ℤ, |(x : ℝ)| ≤ B * scale (T j) ^ 2 →
      |(v j x : ℝ) / scale (T j) - turned f (x / scale (T j) ^ 2)| ≤ δ) :
    StartsConverge T v f := by
  -- the site that is read, in rescaled units
  have hsite : ∀ j (x : ℝ), |((⌊2 * x * scale (T j) ^ 2⌋ : ℤ) : ℝ) / scale (T j) ^ 2 / 2 - x| ≤
      1 / scale (T j) ^ 2 := by
    intro j x
    have hρ2 : 0 < scale (T j) ^ 2 := pow_pos (scale_pos (by linarith [h2 j])) 2
    have h3 := Int.floor_le (2 * x * scale (T j) ^ 2)
    have h4 := Int.lt_floor_add_one (2 * x * scale (T j) ^ 2)
    have h5 : ((⌊2 * x * scale (T j) ^ 2⌋ : ℤ) : ℝ) / scale (T j) ^ 2 ≤ 2 * x :=
      (div_le_iff₀ hρ2).2 h3
    have h6 : 2 * x - 1 / scale (T j) ^ 2 ≤
        ((⌊2 * x * scale (T j) ^ 2⌋ : ℤ) : ℝ) / scale (T j) ^ 2 := by
      rw [le_div_iff₀ hρ2, sub_mul, div_mul_cancel₀ _ hρ2.ne']
      linarith
    have h7 : 0 ≤ 1 / scale (T j) ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hone : ∀ j, 1 / scale (T j) ^ 2 ≤ 1 := fun j ↦ by
    have h3 : 1 ≤ scale (T j) ^ 2 := one_le_pow₀ (one_le_scale (h2 j))
    exact (div_le_one (by linarith)).2 h3
  refine ⟨hT, ⟨2 * (2 * A), fun j x ↦ ?_⟩, fun B ↦ ?_⟩
  · have hT0 : 0 < T j := by linarith [h2 j]
    have hρ := scale_pos hT0
    have hρ2 : 0 < scale (T j) ^ 2 := pow_pos hρ 2
    rw [rescaled_start hT0, abs_neg, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    refine (hg j _).trans ?_
    have h3 : |((⌊2 * x * scale (T j) ^ 2⌋ : ℤ) : ℝ) / scale (T j) ^ 2| ≤ 2 * |x| + 2 := by
      obtain ⟨h4, h5⟩ := abs_le.1 ((hsite j x).trans (hone j))
      exact abs_le.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    rw [abs_div, abs_of_pos hρ2] at h3
    have h4 : A * scale (T j) * (1 + |((⌊2 * x * scale (T j) ^ 2⌋ : ℤ) : ℝ)| /
        scale (T j) ^ 2) ≤ A * scale (T j) * (4 * (1 + |x|)) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) (mul_nonneg hA hρ.le)
    linarith
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := -(|B| + 1)) (b := |B| + 1)).uniformContinuousOn_of_continuous
        f.continuous.continuousOn) (ε / 2) (half_pos hε)
    have h3 : ∀ᶠ j in atTop, 1 / δ < scale (T j) := (tendsto_scale hT).eventually_gt_atTop _
    filter_upwards [hn (ε / 4) (by positivity) (2 * |B| + 2), h3] with j h4 h5 x hx
    have hT0 : 0 < T j := by linarith [h2 j]
    have hρ := scale_pos hT0
    have hρ1 := one_le_scale (h2 j)
    have hρ2 : 0 < scale (T j) ^ 2 := pow_pos hρ 2
    have h6 : 1 / scale (T j) ^ 2 < δ := by
      rw [div_lt_iff₀ hδ] at h5
      rw [div_lt_iff₀ hρ2]
      have h7 : δ * scale (T j) * 1 ≤ δ * scale (T j) * scale (T j) :=
        mul_le_mul_of_nonneg_left hρ1 (by positivity)
      rw [sq]
      linarith
    have hx1 : |x| ≤ |B| := (abs_le.2 hx).trans (le_abs_self B)
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u = ⌊2 * x * scale (T j) ^ 2⌋ := ⟨_, rfl⟩
    have h7 := hsite j x
    rw [← hu] at h7
    have h8 := abs_le.1 (h7.trans (hone j))
    have h9 : |(u : ℝ) / scale (T j) ^ 2 / 2| ≤ |B| + 1 := by
      obtain ⟨h10, h11⟩ := abs_le.1 hx1
      exact abs_le.2 ⟨by linarith [h8.1], by linarith [h8.2]⟩
    have h10 : |(u : ℝ)| ≤ (2 * |B| + 2) * scale (T j) ^ 2 := by
      rw [abs_div, abs_two, abs_div, abs_of_pos hρ2] at h9
      rw [← div_le_iff₀ hρ2]
      linarith
    have h11 := h4 u h10
    have h12 := hδε x (abs_le.1 (by linarith)) _ (abs_le.1 h9) (by
      rw [dist_comm, Real.dist_eq]
      exact h7.trans_lt h6)
    rw [Real.dist_eq] at h12
    change dist (f x) (rescaled (T j) (fun _ ↦ v j) (x, 0)) < ε
    rw [rescaled_start hT0, ← hu, Real.dist_eq]
    unfold turned at h11
    have h13 := abs_lt.1 h12
    have h14 := abs_le.1 h11
    exact abs_lt.2 ⟨by linarith [h13.1, h14.1], by linarith [h13.2, h14.2]⟩

/-! ### The mean depends continuously on the start -/

/-- **Continuity in the start**, uniformly in the scale.  Without window moves, a process from a
front `V` that is close to the start `h j` on a long interval has nearly the same mean of test
functions as one from `h j`.  The bound `A` for the growth of `V` is arbitrary. -/
theorem near_starts {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)}
    {c : ℝ} (H : HasLimit 0 {(c, 0)} limit) {S : Type} [Fintype S] (y : S → ℝ) {Ψ : (S → ℝ) → ℝ}
    (hΨ : Law.IsTest Ψ) {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, Law.IsTest p.1 ∧ 0 < p.2)
    {s : ℝ} (hs : 0 < s) (m : ℕ) {f : C(ℝ, ℝ)} {T : ℕ → ℝ} {h : ℕ → Front}
    (hconv : StartsConverge T h f) {A : ℝ} (hA : 0 ≤ A) {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ V : Front,
      (∀ x : ℤ, |(x : ℝ)| ≤ B * scale (T j) ^ 2 → |(V x : ℝ) - h j x| ≤ d * scale (T j)) →
      (∀ x : ℤ, |(V x : ℝ)| ≤ A * scale (T j) * (1 + |(x : ℝ)| / scale (T j) ^ 2)) →
      ∀ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω)
        (P' : Measure Ω') (X : ℝ≥0 → Ω → Front) (X' : ℝ≥0 → Ω' → Front),
        GrowsFrom P m c 0 V X → GrowsFrom P' m c 0 (h j) X' →
        |pathMean P X y (scale (T j)) s l Ψ - pathMean P' X' y (scale (T j)) s l Ψ| ≤ e := by
  obtain ⟨Λ, hΛ⟩ := exists_limit H y hΨ hl hs
  by_contra hne
  have h1 : ∀ n : ℕ, ∃ᶠ j in atTop, (∃ V : Front,
      (∀ x : ℤ, |(x : ℝ)| ≤ n * scale (T j) ^ 2 →
        |(V x : ℝ) - h j x| ≤ 1 / ((n : ℝ) + 1) * scale (T j)) ∧
      (∀ x : ℤ, |(V x : ℝ)| ≤ A * scale (T j) * (1 + |(x : ℝ)| / scale (T j) ^ 2)) ∧
      ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω)
        (P' : Measure Ω') (X : ℝ≥0 → Ω → Front) (X' : ℝ≥0 → Ω' → Front),
        GrowsFrom P m c 0 V X ∧ GrowsFrom P' m c 0 (h j) X' ∧
        e < |pathMean P X y (scale (T j)) s l Ψ - pathMean P' X' y (scale (T j)) s l Ψ|) ∧
      2 ≤ T j := by
    intro n
    refine Frequently.and_eventually ?_ (hconv.times.eventually_ge_atTop 2)
    by_contra h2
    refine hne ⟨1 / ((n : ℝ) + 1), by positivity, n, (not_frequently.1 h2).mono
      fun j hj V h3 h4 Ω Ω' i i' P P' X X' h5 h6 ↦ not_lt.1 fun h7 ↦ hj ?_⟩
    exact ⟨V, h3, h4, Ω, Ω', i, i', P, P', X, X', h5, h6, h7⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  have h3 := fun n ↦ (h2 n).1
  have hT2 := fun n ↦ (h2 n).2
  choose V hV hVA Ω Ω' i i' P P' X X' hX hX' hlt using h3
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hT : Tendsto (fun n ↦ T (φ n)) atTop atTop := hconv.times.comp hφ'
  obtain ⟨A₀, -, -, hnear⟩ := near_of_converge hconv
  have c1 : StartsConverge (fun n ↦ T (φ n)) (fun n ↦ h (φ n)) f := by
    obtain ⟨A₁, hA₁⟩ := hconv.bound
    exact ⟨hT, ⟨A₁, fun n ↦ hA₁ (φ n)⟩, fun B u hu ↦ hφ'.eventually (hconv.conv B u hu)⟩
  have c2 : StartsConverge (fun n ↦ T (φ n)) V f := by
    refine converge_of_near hT hT2 hA hVA fun δ hδ B ↦ ?_
    have h4 : ∀ᶠ n : ℕ in atTop, 2 / δ ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have h5 : ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h4, h5, hφ'.eventually (hnear (δ / 2) (half_pos hδ) B)] with n h4 h5 h6 x hx
    have hρ := scale_pos (by linarith [hT2 n] : 0 < T (φ n))
    have h7 := h6.near x hx
    have h8 := hV n x (hx.trans (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)))
    have h9 : |(V n x : ℝ) / scale (T (φ n)) - h (φ n) x / scale (T (φ n))| ≤ δ / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ hρ.le)
      rw [div_le_iff₀ hδ] at h4
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h10 := abs_le.1 h7
    have h11 := abs_le.1 h9
    exact abs_le.2 ⟨by linarith [h10.1, h11.1], by linarith [h10.2, h11.2]⟩
  have l1 := hΛ m f _ V c2 Ω i P X hX
  have l2 := hΛ m f _ _ c1 Ω' i' P' X' hX'
  have l3 := (l1.sub l2).abs
  rw [sub_self, abs_zero] at l3
  obtain ⟨n, hn⟩ := (l3.eventually_lt_const he).exists
  exact lt_asymm hn (hlt n)

end GroupApproximation.Growth.Starts
