import GroupApproximation.Hierarchies.Comparison

/-!
# No rate for hierarchies

Suppose that `pull a` can be matched with the standard hierarchy at the rate `f`, where the scale
`a` grows fast compared with `f`.

* `ae_eventually_good`, `exists_core`: then the core has measure close to `1` for a large `t₀`.
* `exists_half_le`: for all `w` that start with enough zeros, and all large `j`, at least half of
  all points have the same type of level `j` as their shift by `w`.  For one level this is the
  continuity of translations, and `measureReal_same_le_add` carries it to all higher levels.
* `half_mul_le`: but for a random `w` this has probability at most `2 ^ (-j)`, by Fubini.

This contradiction proves `noRate`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NoRateForHierarchies

variable {a u : ℕ → ℕ} {θ η : Cantor → Cantor} {t₀ : ℕ}

theorem measureReal_le_of_ae {E E' : Set Cantor} (h : ∀ᵐ y ∂coin, y ∈ E → y ∈ E') :
    coin.real E ≤ coin.real E' := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top coin E') (measure_mono_ae h)

/-! ## The core -/

/-- Almost every point is good at all large times. -/
theorem ae_eventually_good (ha : ∀ t, a t + t < a (t + 1)) {f : ℕ → ℕ}
    (h1 : ∀ t, f (a t + t) ≤ u t) (h2 : ∀ t, f (u t) ≤ a (t + 1)) (h3 : ∀ t, t ≤ u t)
    (hηθ : ∀ᵐ y ∂coin, η (θ y) = y)
    (h : ∀ᵐ x ∂coin, ∀ᶠ n in atTop,
      (∀ x', pull a n x x' → standard (f n) (θ x) (θ x')) ∧
      ∀ y, standard n (θ x) y → ∃ x', pull a (f n) x x' ∧ θ x' = y) :
    ∀ᵐ y ∂coin, ∀ᶠ t in atTop, y ∈ good a u θ η t := by
  have h4 : ∀ᵐ y ∂coin, ∀ v : {v : Cantor | ∃ k, ∀ m, k ≤ m → v m = 0},
      η (θ (y + (v : Cantor))) = y + (v : Cantor) := by
    haveI := countable_finite_sequences.to_subtype
    exact ae_all_iff.2 fun v ↦
      (measurePreserving_add (v : Cantor)).quasiMeasurePreserving.ae hηθ
  have h5 : Tendsto (fun t ↦ a t + t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_add_left t (a t)) tendsto_id
  have h6 : Tendsto u atTop atTop := tendsto_atTop_mono h3 tendsto_id
  filter_upwards [h, h4] with y hy hy'
  filter_upwards [h5.eventually hy, h6.eventually hy] with t ht ht'
  refine ⟨fun i hi c ↦ ?_, fun c ↦ ?_⟩
  · have h7 : pull a (a t + t) y (y + bump (start a i) c) := by
      refine pull_iff.2 ⟨⟨start a i + i, fun m hm ↦ (add_bump_apply c y hm).symm⟩,
        fun m hm ↦ (psi_add_bump ha c y m ?_).symm⟩
      rwa [hi]
    exact standard_iff.2 fun m hm ↦ standard_iff.1 (ht.1 _ h7) m ((h1 t).trans hm)
  · have h7 : standard (u t) (θ y) (θ y + bump 0 c) := by
      refine standard_iff.2 fun m hm ↦ ?_
      change θ y m = θ y m + bump 0 c m
      rw [bump_of_le c (by omega), add_zero]
    obtain ⟨x', hx, hx'⟩ := ht'.2 _ h7
    obtain ⟨k, hk⟩ := (pull_iff.1 hx).1
    have h8 : η (θ (y + (x' - y))) = y + (x' - y) :=
      hy' ⟨x' - y, k, fun m hm ↦ by rw [Pi.sub_apply, hk m hm, sub_self]⟩
    rw [add_sub_cancel] at h8
    rw [← hx', h8]
    exact pull_mono (h2 t) hx

theorem exists_core (h : ∀ᵐ y ∂coin, ∀ᶠ t in atTop, y ∈ good a u θ η t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀, 1 - ε ≤ coin.real (core a u θ η t₀) := by
  have h1 : Monotone fun t₀ ↦ core a u θ η t₀ := by
    intro t t' ht y hy s hs
    exact hy s (ht.trans hs)
  have h2 : coin (⋃ t₀, core a u θ η t₀) = 1 := by
    refine (measure_congr (eventuallyEq_univ.2 ?_)).trans measure_univ
    filter_upwards [h] with y hy
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hy
    exact mem_iUnion.2 ⟨t₀, ht₀⟩
  have h3 : Tendsto (fun t₀ ↦ coin.real (core a u θ η t₀)) atTop
      (𝓝 (coin (⋃ t₀, core a u θ η t₀)).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top coin _)).comp (tendsto_measure_iUnion_atTop h1)
  rw [h2, ENNReal.toReal_one] at h3
  obtain ⟨t₀, h4⟩ := (h3.eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
  exact ⟨t₀, h4.le⟩

/-! ## The lower bound -/

theorem exists_half_le (ha : ∀ t, a t + t < a (t + 1)) (hθ : MeasurePreserving θ coin coin)
    (hη : MeasurePreserving η coin coin) (hηθ : ∀ᵐ y ∂coin, η (θ y) = y)
    (hθη : ∀ᵐ y ∂coin, θ (η y) = y) (hc : 1 - 1 / 16 ≤ coin.real (core a u θ η t₀)) :
    ∃ i n, ∀ j, i ≤ j → ∀ w : Cantor, (∀ m, m < n → w m = 0) →
      1 / 2 ≤ coin.real (same a u θ η t₀ w j) := by
  have h0 : ((1 : ℝ) / 2) ^ (t₀ + 5) ≤ 1 / 32 := by
    calc ((1 : ℝ) / 2) ^ (t₀ + 5) ≤ (1 / 2) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 5 t₀)
      _ = 1 / 32 := by norm_num
  have hL : Measurable fun z : Cantor ↦ ty a (t₀ + 5) (η z) :=
    (measurable_ty a (t₀ + 5)).comp hη.measurable
  obtain ⟨n, hn⟩ := exists_forall_measureReal_ne_le hL (N := 2 ^ (t₀ + 5))
    (fun z ↦ code_lt _ _ _) (ε := 1 / 8) (by norm_num)
  refine ⟨t₀ + 5, n, fun j hj w hw ↦ ?_⟩
  have hcm : MeasurableSet (core a u θ η t₀) := measurableSet_core hθ.measurable hη.measurable t₀
  have hs : MeasurePreserving (shift θ η w) coin coin :=
    hη.comp ((measurePreserving_add w).comp hθ)
  have hLm : MeasurableSet {z : Cantor | ty a (t₀ + 5) (η z) ≠ ty a (t₀ + 5) (η (z + w))} :=
    (measurableSet_eq_fun hL (hL.comp (measurePreserving_add w).measurable)).compl
  have h1 : coin.real (core a u θ η t₀)ᶜ ≤ 1 / 16 := by
    rw [measureReal_compl hcm, probReal_univ]
    linarith
  have h2 : coin.real (shift θ η w ⁻¹' (core a u θ η t₀)ᶜ) ≤ 1 / 16 := by
    rw [measureReal_preimage hs hcm.compl]
    exact h1
  have h3 : coin.real (θ ⁻¹' {z : Cantor | ty a (t₀ + 5) (η z) ≠ ty a (t₀ + 5) (η (z + w))}) ≤
      1 / 8 := by
    rw [measureReal_preimage hθ hLm]
    exact hn w hw
  have h4 : ∀ᵐ y ∂coin, θ (shift θ η w y) = θ y + w :=
    ((measurePreserving_add w).comp hθ).quasiMeasurePreserving.ae hθη
  have h5 : coin.real univ ≤ coin.real (((same a u θ η t₀ w (t₀ + 5) ∪ (core a u θ η t₀)ᶜ) ∪
      shift θ η w ⁻¹' (core a u θ η t₀)ᶜ) ∪
      θ ⁻¹' {z : Cantor | ty a (t₀ + 5) (η z) ≠ ty a (t₀ + 5) (η (z + w))}) := by
    refine measureReal_le_of_ae ?_
    filter_upwards [h4, hηθ] with y hy hy' _
    by_cases k1 : y ∈ core a u θ η t₀
    · by_cases k2 : shift θ η w y ∈ core a u θ η t₀
      · by_cases k3 : ty a (t₀ + 5) (η (θ y)) = ty a (t₀ + 5) (η (θ y + w))
        · rw [hy'] at k3
          exact Or.inl (Or.inl (Or.inl ⟨⟨⟨k1, k2⟩, hy, hy'⟩, k3⟩))
        · exact Or.inr k3
      · exact Or.inl (Or.inr k2)
    · exact Or.inl (Or.inl (Or.inr k1))
  have h6 := measureReal_union_le (μ := coin) ((same a u θ η t₀ w (t₀ + 5) ∪
      (core a u θ η t₀)ᶜ) ∪ shift θ η w ⁻¹' (core a u θ η t₀)ᶜ)
    (θ ⁻¹' {z : Cantor | ty a (t₀ + 5) (η z) ≠ ty a (t₀ + 5) (η (z + w))})
  have h7 := measureReal_union_le (μ := coin) (same a u θ η t₀ w (t₀ + 5) ∪
    (core a u θ η t₀)ᶜ) (shift θ η w ⁻¹' (core a u θ η t₀)ᶜ)
  have h8 := measureReal_union_le (μ := coin) (same a u θ η t₀ w (t₀ + 5)) (core a u θ η t₀)ᶜ
  have h9 := measureReal_same_le_add (u := u) (w := w) ha hθ hη (Nat.le_add_right t₀ 5) hj
  have h10 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  rw [probReal_univ] at h5
  linarith

/-! ## The upper bound -/

theorem half_mul_le (hθ : MeasurePreserving θ coin coin) (hη : MeasurePreserving η coin coin)
    {n j : ℕ} (h : ∀ w : Cantor, (∀ m, m < n → w m = 0) →
      1 / 2 ≤ coin.real (same a u θ η t₀ w j)) :
    1 / 2 * coin.real {w : Cantor | ∀ m, m < n → w m = 0} ≤ (1 / 2) ^ j := by
  let S : Set (Cantor × Cantor) := {p | ty a j p.2 = ty a j (η (θ p.2 + p.1))}
  have h0 : Measurable fun p : Cantor × Cantor ↦ (θ p.2 + p.1 : Cantor) := by
    refine measurable_pi_lambda _ fun m ↦ ?_
    exact (measurable_of_countable fun z : ZMod 2 × ZMod 2 ↦ z.1 + z.2).comp
      (((measurable_pi_apply m).comp (hθ.measurable.comp measurable_snd)).prodMk
        ((measurable_pi_apply m).comp measurable_fst))
  have hS : MeasurableSet S := measurableSet_eq_fun ((measurable_ty a j).comp measurable_snd)
    ((measurable_ty a j).comp (hη.measurable.comp h0))
  have h1 : ENNReal.ofReal (1 / 2) * coin {w : Cantor | ∀ m, m < n → w m = 0} ≤
      (coin.prod coin) S := by
    rw [Measure.prod_apply hS, ← setLIntegral_const]
    refine (setLIntegral_mono (measurable_measure_prodMk_left hS) fun w hw ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_of_le_toReal ((h w hw).trans ?_)
    exact measureReal_mono (μ := coin) (s₂ := Prod.mk w ⁻¹' S) fun y hy ↦ hy.2
  have h2 : (coin.prod coin) S ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
    rw [Measure.prod_apply_symm hS]
    have h3 : ∀ y : Cantor, coin ((fun w ↦ (w, y)) ⁻¹' S) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
      intro y
      have h4 : (fun w : Cantor ↦ (w, y)) ⁻¹' S =
          (fun w : Cantor ↦ η (w + θ y)) ⁻¹' {z | ty a j z = ty a j y} := by
        ext w
        change ty a j y = ty a j (η (θ y + w)) ↔ ty a j (η (w + θ y)) = ty a j y
        rw [add_comm w (θ y), eq_comm]
      have h5 : MeasurePreserving (fun w : Cantor ↦ η (w + θ y)) coin coin :=
        hη.comp (measurePreserving_add (θ y))
      rw [h4, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      refine le_of_eq_of_le (measureReal_preimage h5 ?_) (measureReal_ty_eq_le a j (ty a j y))
      exact measurable_ty a j (measurableSet_singleton _)
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h2)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)] at h3

theorem false_of_core (ha : ∀ t, a t + t < a (t + 1)) (hθ : MeasurePreserving θ coin coin)
    (hη : MeasurePreserving η coin coin) (hηθ : ∀ᵐ y ∂coin, η (θ y) = y)
    (hθη : ∀ᵐ y ∂coin, θ (η y) = y) (hc : 1 - 1 / 16 ≤ coin.real (core a u θ η t₀)) : False := by
  obtain ⟨i, n, h⟩ := exists_half_le ha hθ hη hηθ hθη hc
  have h1 : 0 < 1 / 2 * coin.real {w : Cantor | ∀ m, m < n → w m = 0} :=
    mul_pos (by norm_num) (measureReal_zeros_pos n)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h1 (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := half_mul_le hθ hη (h (max i k) (le_max_left i k))
  have h3 : ((1 : ℝ) / 2) ^ max i k ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right i k)
  linarith

/-! ## The scale -/

/-- The scale for the rate `f`. -/
def scale (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => f (f (scale f t + t) + scale f t + t) + (f (scale f t + t) + scale f t + t) + 1

/-- A number between `scale f t + t` and `scale f (t + 1)`. -/
def reach (f : ℕ → ℕ) (t : ℕ) : ℕ := f (scale f t + t) + scale f t + t

theorem scale_succ (f : ℕ → ℕ) (t : ℕ) : scale f (t + 1) = f (reach f t) + reach f t + 1 := rfl

theorem scale_lt (f : ℕ → ℕ) (t : ℕ) : scale f t + t < scale f (t + 1) := by
  have h : scale f t + t ≤ reach f t := by
    unfold reach
    omega
  rw [scale_succ]
  omega

/-- **No rate for hierarchies.** -/
theorem noRate : NoRate := by
  refine ⟨isDyadicHierarchy_standard, fun f ↦ ⟨pull (scale f),
    isDyadicHierarchy_pull (scale_lt f), exists_pull_iff (scale_lt f),
    frequently_pull_eq (scale_lt f), ?_⟩⟩
  rintro ⟨θ, η, hθ, hη, hηθ, hθη, h⟩
  have h1 : ∀ t, f (scale f t + t) ≤ reach f t := by
    intro t
    unfold reach
    omega
  have h2 : ∀ t, f (reach f t) ≤ scale f (t + 1) := by
    intro t
    rw [scale_succ]
    omega
  have h3 : ∀ t, t ≤ reach f t := fun t ↦ Nat.le_add_left _ _
  obtain ⟨t₀, h4⟩ := exists_core (ae_eventually_good (scale_lt f) h1 h2 h3 hηθ h)
    (ε := 1 / 16) (by norm_num)
  exact false_of_core (scale_lt f) hθ hη hηθ hθη h4

end NoRateForHierarchies
