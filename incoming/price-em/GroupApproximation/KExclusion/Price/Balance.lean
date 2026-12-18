import GroupApproximation.KExclusion.Price.Tubes
import Mathlib.Probability.Independence.Integration

/-!
# Two independent bounds that are nearly equal

Let `x ≤ y₁ + y₂ + q` and `x ≤ y₃ + y₄ + q'`, where the mean of `x` is not negative, and where the
means of the `yᵢ` (cut off far out), of `q` and of `q'` are at most about zero.  Then both upper
bounds are nearly equal to `x`.  If the pair `y₁, y₂` is independent of the pair `y₃, y₄`, then each
of them is nearly equal to a constant, and this constant is nearly zero.  So `|x|` has a small mean
(`integral_abs_le_of_two_ways`).

If the second moment of `x` is one and large values of `x` are rare enough, the mean of `|x|` is not
small (`exists_le_integral_abs`).

This is the last step of a proof that prices have no cone of directions.  Going around in two ways
that do not meet is an idea of OpenAI, "Strict convexity and differentiability of the planar
exponential first-passage limit shape" (24 September 2026), and of S. Armstrong and A. Bou-Rabee,
"Geodesics and the limit shape in planar first-passage percolation" (28 November 2026), Part V, for
first passage percolation.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GroupApproximation.KExclusion.Price

/-! ### Means and tails -/

/-- A small moment of high order makes the mean small. -/
theorem integral_le_of_pow {f : Blocks → ℝ} (hf : HasMoments f) (h₀ : ∀ ω, 0 ≤ f ω) {k : ℕ}
    {I l : ℝ} (hl : 0 < l) (hI : ∫ ω, f ω ^ (k + 1) ∂blockLaw ≤ I) :
    ∫ ω, f ω ∂blockLaw ≤ l + I / l ^ k := by
  have hlk := pow_pos hl k
  have h₁ : ∀ ω, f ω ≤ l + f ω ^ (k + 1) / l ^ k := by
    intro ω
    have h₂ : 0 ≤ f ω ^ (k + 1) / l ^ k := div_nonneg (pow_nonneg (h₀ ω) _) hlk.le
    rcases le_total (f ω) l with h₃ | h₃
    · linarith
    · have h₄ : f ω ≤ f ω ^ (k + 1) / l ^ k := by
        rw [le_div_iff₀ hlk, pow_succ, mul_comm (f ω) (l ^ k)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le h₃ k) (h₀ ω)
      linarith
  have h₅ := (hf.integrable_pow (k + 1)).div_const (l ^ k)
  have h₆ := div_le_div_of_nonneg_right hI hlk.le
  calc ∫ ω, f ω ∂blockLaw ≤ ∫ ω, (l + f ω ^ (k + 1) / l ^ k) ∂blockLaw :=
        integral_mono hf.integrable ((integrable_const l).add h₅) h₁
    _ = l + (∫ ω, f ω ^ (k + 1) ∂blockLaw) / l ^ k := by
        rw [integral_add (integrable_const l) h₅, integral_div, integral_const, probReal_univ,
          one_smul]
    _ ≤ l + I / l ^ k := by linarith

/-- **What large values contribute to the second moment.** -/
theorem integral_large_le {f : Blocks → ℝ} (hf : HasMoments f) (h₀ : ∀ ω, 0 ≤ f ω) {κ C : ℝ}
    (hκ : 2 < κ) (hC : 0 ≤ C)
    (ht : ∀ u : ℝ, 0 < u → blockLaw.real {ω | u ≤ f ω} ≤ C * u ^ (-κ)) {K : ℝ} (hK : 0 < K) :
    ∫ ω, (if K ≤ f ω then f ω ^ 2 else 0) ∂blockLaw ≤
      4 * C / (1 - 2 ^ (2 - κ)) * K ^ (2 - κ) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ (2 - κ) := ⟨_, rfl⟩
  have q₁ : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * C / (1 - q) := ⟨_, rfl⟩
  have hD₀ : 0 ≤ D := by
    rw [hD]
    exact div_nonneg (by linarith) (by linarith)
  have hD₁ : D * (1 - q) = 4 * C := by
    rw [hD]
    exact div_mul_cancel₀ _ (sub_pos.2 q₁).ne'
  rw [← hq, ← hD]
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, ∀ u, J u =
      ∫ ω, (if u ≤ f ω then f ω ^ 2 else 0) ∂blockLaw := ⟨_, fun _ ↦ rfl⟩
  have ib : ∀ u : ℝ, Integrable (fun ω ↦ if u ≤ f ω then f ω ^ 2 else 0) blockLaw := by
    intro u
    refine (hf.integrable_pow 2).mono' (Measurable.ite (measurableSet_le measurable_const hf.1)
      (hf.1.pow_const 2) measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h₁ := sq_nonneg (f ω)
    split_ifs
    · exact (Real.norm_of_nonneg h₁).le
    · exact norm_zero.le.trans h₁
  -- from one scale to the next
  have step : ∀ u, 0 < u → J u ≤ 4 * C * u ^ (2 - κ) + J (2 * u) := by
    intro u hu
    have hs : MeasurableSet {ω | u ≤ f ω} := measurableSet_le measurable_const hf.1
    have i₁ : Integrable ({ω | u ≤ f ω}.indicator fun _ ↦ 4 * u ^ 2) blockLaw :=
      (integrable_const _).indicator hs
    have pw : ∀ ω, (if u ≤ f ω then f ω ^ 2 else 0) ≤
        {ω | u ≤ f ω}.indicator (fun _ ↦ 4 * u ^ 2) ω +
          (if 2 * u ≤ f ω then f ω ^ 2 else 0) := by
      intro ω
      by_cases h₁ : u ≤ f ω
      · have h₂ : ω ∈ {ω | u ≤ f ω} := h₁
        rw [if_pos h₁, Set.indicator_of_mem h₂]
        by_cases h₃ : 2 * u ≤ f ω
        · rw [if_pos h₃]
          linarith [sq_nonneg u]
        · rw [if_neg h₃]
          have h₄ := pow_le_pow_left₀ (h₀ ω) (not_le.1 h₃).le 2
          rw [mul_pow] at h₄
          linarith
      · have h₂ : ω ∉ {ω | u ≤ f ω} := h₁
        have h₃ : ¬ 2 * u ≤ f ω := fun h ↦ h₁ (by linarith)
        rw [if_neg h₁, if_neg h₃, Set.indicator_of_notMem h₂]
        exact (add_zero (0 : ℝ)).ge
    have e : u ^ (2 - κ) = u ^ 2 * u ^ (-κ) := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_two]
    have h₅ := mul_le_mul_of_nonneg_right (ht u hu) (by positivity : 0 ≤ 4 * u ^ 2)
    rw [hJ u, hJ (2 * u)]
    calc ∫ ω, (if u ≤ f ω then f ω ^ 2 else 0) ∂blockLaw
        ≤ ∫ ω, ({ω | u ≤ f ω}.indicator (fun _ ↦ 4 * u ^ 2) ω +
            (if 2 * u ≤ f ω then f ω ^ 2 else 0)) ∂blockLaw :=
          integral_mono (ib u) (i₁.add (ib (2 * u))) pw
      _ = blockLaw.real {ω | u ≤ f ω} * (4 * u ^ 2) +
            ∫ ω, (if 2 * u ≤ f ω then f ω ^ 2 else 0) ∂blockLaw := by
          rw [integral_add i₁ (ib (2 * u)), integral_indicator_const _ hs, smul_eq_mul]
      _ ≤ 4 * C * u ^ (2 - κ) + ∫ ω, (if 2 * u ≤ f ω then f ω ^ 2 else 0) ∂blockLaw := by
          rw [e]
          linarith
  -- through many scales
  have all : ∀ m : ℕ, J K - D * K ^ (2 - κ) ≤ J (2 ^ m * K) - D * (2 ^ m * K) ^ (2 - κ) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ m ih =>
      have h₁ : 0 < 2 ^ m * K := by positivity
      have h₂ := step _ h₁
      have h₃ : (2 * (2 ^ m * K)) ^ (2 - κ) = q * (2 ^ m * K) ^ (2 - κ) := by
        rw [Real.mul_rpow zero_le_two h₁.le, hq]
      have h₄ : (2 : ℝ) ^ (m + 1) * K = 2 * (2 ^ m * K) := by
        rw [pow_succ]
        ring
      have h₅ : D * (q * (2 ^ m * K) ^ (2 - κ)) =
          D * (2 ^ m * K) ^ (2 - κ) - 4 * C * (2 ^ m * K) ^ (2 - κ) := by
        rw [← hD₁]
        ring
      rw [h₄, h₃, h₅]
      linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ ω, f ω ^ 3 ∂blockLaw := ⟨_, rfl⟩
  have last : ∀ u, 0 < u → J u ≤ I / u := by
    intro u hu
    rw [hJ u, hI, ← integral_div]
    refine integral_mono (ib u) ((hf.integrable_pow 3).div_const u) fun ω ↦ ?_
    change (if u ≤ f ω then f ω ^ 2 else 0) ≤ f ω ^ 3 / u
    by_cases h₁ : u ≤ f ω
    · rw [if_pos h₁, le_div_iff₀ hu, pow_succ (f ω) 2]
      exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    · rw [if_neg h₁]
      exact div_nonneg (pow_nonneg (h₀ ω) 3) hu.le
  have main : ∀ m : ℕ, J K ≤ D * K ^ (2 - κ) + I / K * (1 / 2) ^ m := by
    intro m
    have h₁ : 0 < 2 ^ m * K := by positivity
    have h₂ := all m
    have h₃ := last _ h₁
    have h₄ : 0 ≤ D * (2 ^ m * K) ^ (2 - κ) := mul_nonneg hD₀ (Real.rpow_nonneg h₁.le _)
    have h₅ : I / (2 ^ m * K) = I / K * (1 / 2) ^ m := by
      rw [one_div_pow, div_mul_div_comm, mul_one, mul_comm K]
    rw [h₅] at h₃
    linarith
  have t : Tendsto (fun m : ℕ ↦ D * K ^ (2 - κ) + I / K * (1 / 2 : ℝ) ^ m) atTop
      (𝓝 (D * K ^ (2 - κ) + I / K * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _
  rw [mul_zero, add_zero] at t
  rw [← hJ K]
  exact ge_of_tendsto' t main

/-- A bound for the second moment from a bound for the tails. -/
theorem integral_sq_le_of_tail {f : Blocks → ℝ} (hf : HasMoments f) (h₀ : ∀ ω, 0 ≤ f ω) {κ C : ℝ}
    (hκ : 2 < κ) (hC : 0 ≤ C)
    (ht : ∀ u : ℝ, 0 < u → blockLaw.real {ω | u ≤ f ω} ≤ C * u ^ (-κ)) :
    ∫ ω, f ω ^ 2 ∂blockLaw ≤ 1 + 4 * C / (1 - 2 ^ (2 - κ)) := by
  have h₁ := integral_large_le hf h₀ hκ hC ht one_pos
  rw [Real.one_rpow, mul_one] at h₁
  have ib : Integrable (fun ω ↦ if 1 ≤ f ω then f ω ^ 2 else 0) blockLaw := by
    refine (hf.integrable_pow 2).mono' (Measurable.ite (measurableSet_le measurable_const hf.1)
      (hf.1.pow_const 2) measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h₂ := sq_nonneg (f ω)
    split_ifs
    · exact (Real.norm_of_nonneg h₂).le
    · exact norm_zero.le.trans h₂
  calc ∫ ω, f ω ^ 2 ∂blockLaw
      ≤ ∫ ω, (1 + (if 1 ≤ f ω then f ω ^ 2 else 0)) ∂blockLaw := by
        refine integral_mono (hf.integrable_pow 2) ((integrable_const 1).add ib) fun ω ↦ ?_
        change f ω ^ 2 ≤ 1 + (if 1 ≤ f ω then f ω ^ 2 else 0)
        by_cases h₂ : 1 ≤ f ω
        · rw [if_pos h₂]
          linarith
        · rw [if_neg h₂, add_zero]
          exact pow_le_one₀ (h₀ ω) (not_le.1 h₂).le
    _ = 1 + ∫ ω, (if 1 ≤ f ω then f ω ^ 2 else 0) ∂blockLaw := by
        rw [integral_add (integrable_const 1) ib, integral_const, probReal_univ, one_smul]
    _ ≤ 1 + 4 * C / (1 - 2 ^ (2 - κ)) := by linarith

/-! ### Independent and nearly equal -/

/-- **If `V` is independent of `U`, no function of `V` is closer to `U` than a constant.** -/
theorem integral_abs_sub_integral_le {U V : Blocks → ℝ} (hU : HasMoments U) (hV : HasMoments V)
    (hind : IndepFun U V blockLaw) :
    ∫ ω, |U ω - ∫ ω', V ω' ∂blockLaw| ∂blockLaw ≤ ∫ ω, |U ω - V ω| ∂blockLaw := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ ω, V ω ∂blockLaw := ⟨_, rfl⟩
  rw [← hc]
  -- the sign of `U - c`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun u ↦ if c ≤ u then 1 else -1 := ⟨_, rfl⟩
  have σ₀ : ∀ u, c ≤ u ∧ σ u = 1 ∨ u < c ∧ σ u = -1 := by
    intro u
    rw [hσ]
    rcases le_or_gt c u with h | h
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨h, if_neg (not_le.2 h)⟩
  have σ₁ : Measurable σ := by
    rw [hσ]
    exact Measurable.ite (measurableSet_Ici (a := c)) measurable_const measurable_const
  have σ₂ : ∀ u, |σ u| ≤ 1 := by
    intro u
    rcases σ₀ u with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have σ₃ : ∀ u, |u - c| = σ u * u - c * σ u := by
    intro u
    rcases σ₀ u with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₂, abs_of_nonneg (sub_nonneg.2 h₁)]
      ring
    · rw [h₂, abs_of_neg (sub_neg.2 h₁)]
      ring
  have σ₄ : ∀ u v, σ u * u - σ u * v ≤ |u - v| := by
    intro u v
    have h₁ : σ u * u - σ u * v = σ u * (u - v) := by ring
    rw [h₁]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (σ₂ u)
  have m₁ : Measurable fun ω ↦ σ (U ω) := σ₁.comp hU.1
  have i₁ : Integrable (fun ω ↦ σ (U ω)) blockLaw :=
    ((HasMoments.const 1).mono m₁ fun ω ↦ (σ₂ _).trans abs_one.ge).integrable
  have mul : ∀ f : Blocks → ℝ, HasMoments f → Integrable (fun ω ↦ σ (U ω) * f ω) blockLaw := by
    intro f hf
    refine (hf.mono (m₁.mul hf.1) fun ω ↦ ?_).integrable
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (σ₂ _)
  have h₁ : ∫ ω, σ (U ω) * V ω ∂blockLaw = (∫ ω, σ (U ω) ∂blockLaw) * c := by
    rw [hc]
    exact (hind.comp σ₁ measurable_id).integral_fun_mul_eq_mul_integral m₁.aestronglyMeasurable
      (measurable_id.comp hV.1).aestronglyMeasurable
  calc ∫ ω, |U ω - c| ∂blockLaw = ∫ ω, (σ (U ω) * U ω - c * σ (U ω)) ∂blockLaw :=
        integral_congr_ae (ae_of_all _ fun ω ↦ σ₃ (U ω))
    _ = ∫ ω, σ (U ω) * U ω ∂blockLaw - c * ∫ ω, σ (U ω) ∂blockLaw := by
        rw [integral_sub (mul U hU) (i₁.const_mul c), integral_const_mul]
    _ = ∫ ω, σ (U ω) * U ω ∂blockLaw - ∫ ω, σ (U ω) * V ω ∂blockLaw := by
        rw [h₁, mul_comm c]
    _ = ∫ ω, (σ (U ω) * U ω - σ (U ω) * V ω) ∂blockLaw :=
        (integral_sub (mul U hU) (mul V hV)).symm
    _ ≤ ∫ ω, |U ω - V ω| ∂blockLaw :=
        integral_mono ((mul U hU).sub (mul V hV)) (hU.sub hV).abs.integrable
          fun ω ↦ σ₄ (U ω) (V ω)

/-! ### Cutting off -/

theorem le_half_add {s : ℝ} (hs : 0 < s) (v : ℝ) : v ≤ s / 2 + v ^ 2 / (2 * s) := by
  have h₁ : v - s / 2 ≤ v ^ 2 / (2 * s) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (v - s)]
  linarith

theorem self_le_clip {s v : ℝ} (h : v ≤ s) : v ≤ clip s v :=
  (le_min le_rfl h).trans (le_max_right _ _)

theorem le_clip {s v : ℝ} (h : s ≤ v) : s ≤ clip s v :=
  (le_min h le_rfl).trans (le_max_right _ _)

theorem neg_max_le_clip {s : ℝ} (hs : 0 ≤ s) (v : ℝ) : -max (-v) 0 ≤ clip s v := by
  have h₁ := le_max_left (-v) 0
  have h₂ := le_max_right (-v) 0
  exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)

theorem hasMoments_clip {f : Blocks → ℝ} (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s) :
    HasMoments fun ω ↦ clip s (f ω) :=
  (HasMoments.const s).mono ((measurable_clip s).comp hf) fun ω ↦
    (abs_clip_le hs _).trans (le_abs_self s)

/-- The smaller of `x` and `s / 2`, against two summands that are cut off. -/
theorem min_le_clip_add {s x y y' q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (h : x ≤ y + y' + q) :
    min x (s / 2) ≤ clip s y + clip s y' +
      (q + (max (-y) 0 ^ 2 / (2 * s) + max (-y') 0 ^ 2 / (2 * s))) := by
  have p₁ : 0 ≤ max (-y) 0 ^ 2 / (2 * s) := by positivity
  have p₂ : 0 ≤ max (-y') 0 ^ 2 / (2 * s) := by positivity
  have h₁ := le_half_add hs (max (-y) 0)
  have h₂ := le_half_add hs (max (-y') 0)
  have h₃ := neg_max_le_clip hs.le y
  have h₄ := neg_max_le_clip hs.le y'
  rcases le_total y s with h₅ | h₅
  · rcases le_total y' s with h₆ | h₆
    · have h₇ := self_le_clip h₅
      have h₈ := self_le_clip h₆
      exact (min_le_left _ _).trans (by linarith)
    · have h₇ := le_clip h₆
      exact (min_le_right _ _).trans (by linarith)
  · have h₇ := le_clip h₅
    exact (min_le_right _ _).trans (by linarith)

/-- Cutting off after a change of the unit. -/
theorem clip_mul_le {s s' l v : ℝ} (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1) (hs' : s ≤ l * s') :
    clip s (l * v) ≤ l * clip s' v + max (-v) 0 ^ 2 / (2 * s) := by
  have p₁ : 0 ≤ max (-v) 0 ^ 2 / (2 * s) := by positivity
  have s₀ : 0 < s' := (mul_pos_iff_of_pos_left hl).1 (hs.trans_le hs')
  rcases le_total 0 v with h | h
  · have h₁ : 0 ≤ clip s' v := (le_min h s₀.le).trans (le_max_right _ _)
    have h₂ : 0 ≤ l * clip s' v := mul_nonneg hl.le h₁
    refine max_le (by linarith) ?_
    have h₃ : min (l * v) s ≤ l * clip s' v := by
      rcases le_total v s' with h₄ | h₄
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (self_le_clip h₄) hl.le)
      · exact (min_le_right _ _).trans
          (hs'.trans (mul_le_mul_of_nonneg_left (le_clip h₄) hl.le))
    linarith
  · have h₁ : l * v ≤ l * clip s' v :=
      mul_le_mul_of_nonneg_left (self_le_clip (h.trans s₀.le)) hl.le
    have h₂ : v ≤ l * v := by
      have h₃ := mul_le_mul_of_nonpos_right hl₁ h
      rwa [one_mul] at h₃
    have h₄ := le_half_add hs (max (-v) 0)
    have h₅ := le_max_left (-v) 0
    exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))

theorem integral_clip_mul_le {v : Blocks → ℝ} (hv : HasMoments v) {s s' l η C : ℝ} (hs : 0 < s)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hs' : s ≤ l * s') (hη : 0 ≤ η)
    (h : ∫ ω, clip s' (v ω) ∂blockLaw ≤ η) (hC : ∫ ω, max (-v ω) 0 ^ 2 ∂blockLaw ≤ C) :
    ∫ ω, clip s (l * v ω) ∂blockLaw ≤ η + C / (2 * s) := by
  have s₀ : 0 < s' := (mul_pos_iff_of_pos_left hl).1 (hs.trans_le hs')
  have i₁ := (hasMoments_clip hv.1 s₀.le).integrable.const_mul l
  have i₂ := (hv.neg.max_zero.integrable_pow 2).div_const (2 * s)
  have lv : HasMoments fun ω ↦ l * v ω := hv.mono (hv.1.const_mul l) fun ω ↦ by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_of_le_one_left (abs_nonneg _) hl₁
  have h₁ := div_le_div_of_nonneg_right hC (by linarith : 0 ≤ 2 * s)
  have h₂ := mul_le_mul_of_nonneg_left h hl.le
  have h₃ := mul_le_of_le_one_left hη hl₁
  calc ∫ ω, clip s (l * v ω) ∂blockLaw
      ≤ ∫ ω, (l * clip s' (v ω) + max (-v ω) 0 ^ 2 / (2 * s)) ∂blockLaw :=
        integral_mono (hasMoments_clip lv.1 hs.le).integrable (i₁.add i₂)
          fun ω ↦ clip_mul_le hs hl hl₁ hs'
    _ = l * ∫ ω, clip s' (v ω) ∂blockLaw + (∫ ω, max (-v ω) 0 ^ 2 ∂blockLaw) / (2 * s) := by
        rw [integral_add i₁ i₂, integral_const_mul, integral_div]
    _ ≤ η + C / (2 * s) := by linarith

/-! ### Two ways -/

/-- What one of the two ways gives. -/
theorem integral_abs_sub_clip_le {x y y' q : Blocks → ℝ} {s η C : ℝ} (hs : 0 < s)
    (hx : HasMoments x) (hy : HasMoments y) (hy' : HasMoments y') (hq : HasMoments q)
    (q₀ : ∀ ω, 0 ≤ q ω) (h : ∀ ω, x ω ≤ y ω + y' ω + q ω)
    (x₀ : -(C / (2 * s)) ≤ ∫ ω, min (x ω) (s / 2) ∂blockLaw)
    (c₁ : ∫ ω, clip s (y ω) ∂blockLaw ≤ η) (c₂ : ∫ ω, clip s (y' ω) ∂blockLaw ≤ η)
    (d₁ : ∫ ω, max (-y ω) 0 ^ 2 ∂blockLaw ≤ C) (d₂ : ∫ ω, max (-y' ω) 0 ^ 2 ∂blockLaw ≤ C)
    (hη : ∫ ω, q ω ∂blockLaw ≤ η) :
    ∫ ω, |min (x ω) (s / 2) - (clip s (y ω) + clip s (y' ω))| ∂blockLaw ≤
        4 * η + 5 * (C / (2 * s)) ∧
      -(η + 3 * (C / (2 * s))) ≤ ∫ ω, (clip s (y ω) + clip s (y' ω)) ∂blockLaw ∧
      ∫ ω, (clip s (y ω) + clip s (y' ω)) ∂blockLaw ≤ 2 * η := by
  have s₀ : 0 ≤ 2 * s := by linarith
  have hm : HasMoments fun ω ↦ min (x ω) (s / 2) := by
    refine (hx.abs.add (HasMoments.const (s / 2))).mono (hx.1.min measurable_const) fun ω ↦ ?_
    have h₁ := abs_nonneg (x ω)
    have h₂ := neg_abs_le (x ω)
    have h₃ := le_abs_self (x ω)
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_abs_self _)
    · exact le_min (by linarith) (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have u₁ := hasMoments_clip hy.1 hs.le
  have u₂ := hasMoments_clip hy'.1 hs.le
  have hU := u₁.add u₂
  have i₁ := (hy.neg.max_zero.integrable_pow 2).div_const (2 * s)
  have i₂ := (hy'.neg.max_zero.integrable_pow 2).div_const (2 * s)
  -- what is added
  obtain ⟨P, hP⟩ : ∃ P : Blocks → ℝ, P = fun ω ↦
      q ω + (max (-y ω) 0 ^ 2 / (2 * s) + max (-y' ω) 0 ^ 2 / (2 * s)) := ⟨_, rfl⟩
  have iP : Integrable P blockLaw := by
    rw [hP]
    exact hq.integrable.add (i₁.add i₂)
  have P₀ : ∀ ω, 0 ≤ P ω := by
    intro ω
    rw [hP]
    have h₁ : 0 ≤ max (-y ω) 0 ^ 2 / (2 * s) := by positivity
    have h₂ : 0 ≤ max (-y' ω) 0 ^ 2 / (2 * s) := by positivity
    have h₃ := q₀ ω
    change 0 ≤ q ω + (max (-y ω) 0 ^ 2 / (2 * s) + max (-y' ω) 0 ^ 2 / (2 * s))
    linarith
  have P₁ : ∫ ω, P ω ∂blockLaw ≤ η + 2 * (C / (2 * s)) := by
    have e : ∫ ω, P ω ∂blockLaw = ∫ ω, q ω ∂blockLaw +
        ((∫ ω, max (-y ω) 0 ^ 2 ∂blockLaw) / (2 * s) +
          (∫ ω, max (-y' ω) 0 ^ 2 ∂blockLaw) / (2 * s)) := by
      rw [hP, ← integral_div, ← integral_div, ← integral_add i₁ i₂]
      exact integral_add hq.integrable (i₁.add i₂)
    have h₁ := div_le_div_of_nonneg_right d₁ s₀
    have h₂ := div_le_div_of_nonneg_right d₂ s₀
    rw [e]
    linarith
  have pw : ∀ ω, min (x ω) (s / 2) ≤ clip s (y ω) + clip s (y' ω) + P ω := by
    intro ω
    rw [hP]
    exact min_le_clip_add hs (q₀ ω) (h ω)
  have eU : ∫ ω, (clip s (y ω) + clip s (y' ω)) ∂blockLaw =
      ∫ ω, clip s (y ω) ∂blockLaw + ∫ ω, clip s (y' ω) ∂blockLaw :=
    integral_add u₁.integrable u₂.integrable
  have h₁ : ∫ ω, min (x ω) (s / 2) ∂blockLaw ≤
      ∫ ω, (clip s (y ω) + clip s (y' ω)) ∂blockLaw + ∫ ω, P ω ∂blockLaw := by
    rw [← integral_add hU.integrable iP]
    exact integral_mono hm.integrable (hU.integrable.add iP) pw
  have j : Integrable (fun ω ↦ clip s (y ω) + clip s (y' ω) + 2 * P ω) blockLaw :=
    hU.integrable.add (iP.const_mul 2)
  refine ⟨?_, by linarith, by linarith⟩
  calc ∫ ω, |min (x ω) (s / 2) - (clip s (y ω) + clip s (y' ω))| ∂blockLaw
      ≤ ∫ ω, ((clip s (y ω) + clip s (y' ω)) + 2 * P ω - min (x ω) (s / 2)) ∂blockLaw := by
        refine integral_mono (hm.sub hU).abs.integrable (j.sub hm.integrable) fun ω ↦ ?_
        have h₂ := pw ω
        have h₃ := P₀ ω
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = ∫ ω, (clip s (y ω) + clip s (y' ω)) ∂blockLaw + 2 * ∫ ω, P ω ∂blockLaw -
          ∫ ω, min (x ω) (s / 2) ∂blockLaw := by
        rw [integral_sub j hm.integrable, integral_add hU.integrable (iP.const_mul 2),
          integral_const_mul]
    _ ≤ 4 * η + 5 * (C / (2 * s)) := by linarith

/-- **Two independent upper bounds with means of about zero.** -/
theorem integral_abs_le_of_two_ways {x y₁ y₂ y₃ y₄ q q' : Blocks → ℝ} {s η C : ℝ} (hs : 0 < s)
    (hx : HasMoments x) (m₁ : HasMoments y₁) (m₂ : HasMoments y₂) (m₃ : HasMoments y₃)
    (m₄ : HasMoments y₄) (hq : HasMoments q) (hq' : HasMoments q') (q₀ : ∀ ω, 0 ≤ q ω)
    (q₀' : ∀ ω, 0 ≤ q' ω) (w₁ : ∀ ω, x ω ≤ y₁ ω + y₂ ω + q ω)
    (w₂ : ∀ ω, x ω ≤ y₃ ω + y₄ ω + q' ω)
    (hind : IndepFun (fun ω ↦ clip s (y₁ ω) + clip s (y₂ ω))
      (fun ω ↦ clip s (y₃ ω) + clip s (y₄ ω)) blockLaw)
    (x₀ : 0 ≤ ∫ ω, x ω ∂blockLaw) (x₂ : ∫ ω, x ω ^ 2 ∂blockLaw ≤ C)
    (c₁ : ∫ ω, clip s (y₁ ω) ∂blockLaw ≤ η) (c₂ : ∫ ω, clip s (y₂ ω) ∂blockLaw ≤ η)
    (c₃ : ∫ ω, clip s (y₃ ω) ∂blockLaw ≤ η) (c₄ : ∫ ω, clip s (y₄ ω) ∂blockLaw ≤ η)
    (d₁ : ∫ ω, max (-y₁ ω) 0 ^ 2 ∂blockLaw ≤ C) (d₂ : ∫ ω, max (-y₂ ω) 0 ^ 2 ∂blockLaw ≤ C)
    (d₃ : ∫ ω, max (-y₃ ω) 0 ^ 2 ∂blockLaw ≤ C) (d₄ : ∫ ω, max (-y₄ ω) 0 ^ 2 ∂blockLaw ≤ C)
    (e₁ : ∫ ω, q ω ∂blockLaw ≤ η) (e₂ : ∫ ω, q' ω ∂blockLaw ≤ η) :
    ∫ ω, |x ω| ∂blockLaw ≤ 14 * η + 10 * (C / s) := by
  have s₀ : 0 < 2 * s := by linarith
  have eC : C / s = 2 * (C / (2 * s)) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C / (2 * s) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c := by
    rw [hc]
    exact div_nonneg ((integral_nonneg fun ω ↦ sq_nonneg (x ω)).trans x₂) s₀.le
  have x₃ : (∫ ω, x ω ^ 2 ∂blockLaw) / (2 * s) ≤ c := by
    rw [hc]
    exact div_le_div_of_nonneg_right x₂ s₀.le
  have ix := (hx.integrable_pow 2).div_const (2 * s)
  have hm : HasMoments fun ω ↦ min (x ω) (s / 2) := by
    refine (hx.abs.add (HasMoments.const (s / 2))).mono (hx.1.min measurable_const) fun ω ↦ ?_
    have h₁ := abs_nonneg (x ω)
    have h₂ := neg_abs_le (x ω)
    have h₃ := le_abs_self (x ω)
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_abs_self _)
    · exact le_min (by linarith) (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have pos : ∀ ω, 0 ≤ x ω ^ 2 / (2 * s) := fun ω ↦ div_nonneg (sq_nonneg _) s₀.le
  -- cutting `x` off changes little
  have h₁ : -(C / (2 * s)) ≤ ∫ ω, min (x ω) (s / 2) ∂blockLaw := by
    have h₂ : ∫ ω, x ω ∂blockLaw - (∫ ω, x ω ^ 2 ∂blockLaw) / (2 * s) ≤
        ∫ ω, min (x ω) (s / 2) ∂blockLaw := by
      rw [← integral_div, ← integral_sub hx.integrable ix]
      refine integral_mono (hx.integrable.sub ix) hm.integrable fun ω ↦ ?_
      have h₃ := pos ω
      have h₄ := le_half_add hs (x ω)
      exact le_min (by linarith) (by linarith)
    rw [← hc]
    linarith
  have h₂ : ∫ ω, |x ω| ∂blockLaw ≤ ∫ ω, |min (x ω) (s / 2)| ∂blockLaw + c := by
    refine le_trans ?_ (add_le_add le_rfl x₃)
    rw [← integral_div, ← integral_add hm.abs.integrable ix]
    refine integral_mono hx.abs.integrable (hm.abs.integrable.add ix) fun ω ↦ ?_
    change |x ω| ≤ |min (x ω) (s / 2)| + x ω ^ 2 / (2 * s)
    have h₃ := pos ω
    rcases le_total (x ω) (s / 2) with h₄ | h₄
    · rw [min_eq_left h₄]
      linarith
    · have h₅ := le_half_add hs (x ω)
      rw [min_eq_right h₄, abs_of_pos (half_pos hs), abs_of_nonneg ((half_pos hs).le.trans h₄)]
      exact h₅
  -- the two ways
  obtain ⟨a₁, -, -⟩ := integral_abs_sub_clip_le hs hx m₁ m₂ hq q₀ w₁ h₁ c₁ c₂ d₁ d₂ e₁
  obtain ⟨b₁, b₂, b₃⟩ := integral_abs_sub_clip_le hs hx m₃ m₄ hq' q₀' w₂ h₁ c₃ c₄ d₃ d₄ e₂
  have hU := (hasMoments_clip m₁.1 hs.le).add (hasMoments_clip m₂.1 hs.le)
  have hV := (hasMoments_clip m₃.1 hs.le).add (hasMoments_clip m₄.1 hs.le)
  have h₃ := integral_abs_sub_integral_le hU hV hind
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ∫ ω, (clip s (y₃ ω) + clip s (y₄ ω)) ∂blockLaw := ⟨_, rfl⟩
  rw [← hv] at b₂ b₃ h₃
  rw [← hc] at a₁ b₁ b₂
  have hη : 0 ≤ η := (integral_nonneg q₀).trans e₁
  have h₄ : ∫ ω, |clip s (y₁ ω) + clip s (y₂ ω) - (clip s (y₃ ω) + clip s (y₄ ω))| ∂blockLaw ≤
      ∫ ω, |min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω))| ∂blockLaw +
        ∫ ω, |min (x ω) (s / 2) - (clip s (y₃ ω) + clip s (y₄ ω))| ∂blockLaw := by
    rw [← integral_add (hm.sub hU).abs.integrable (hm.sub hV).abs.integrable]
    refine integral_mono (hU.sub hV).abs.integrable
      ((hm.sub hU).abs.integrable.add (hm.sub hV).abs.integrable) fun ω ↦ ?_
    have h₅ := abs_sub_le (clip s (y₁ ω) + clip s (y₂ ω)) (min (x ω) (s / 2))
      (clip s (y₃ ω) + clip s (y₄ ω))
    rw [abs_sub_comm (clip s (y₁ ω) + clip s (y₂ ω)) (min (x ω) (s / 2))] at h₅
    exact h₅
  have h₅ : ∫ ω, |min (x ω) (s / 2)| ∂blockLaw ≤
      ∫ ω, |min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω))| ∂blockLaw +
        ∫ ω, |clip s (y₁ ω) + clip s (y₂ ω) - v| ∂blockLaw + |v| := by
    have j₁ := (hm.sub hU).abs.integrable
    have j₂ := (hU.sub (HasMoments.const v)).abs.integrable
    have j₃ := ((hm.sub hU).abs.add (hU.sub (HasMoments.const v)).abs).integrable
    have h₆ : ∫ ω, (|min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω))| +
        |clip s (y₁ ω) + clip s (y₂ ω) - v| + |v|) ∂blockLaw =
          ∫ ω, |min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω))| ∂blockLaw +
            ∫ ω, |clip s (y₁ ω) + clip s (y₂ ω) - v| ∂blockLaw + |v| := by
      rw [integral_add j₃ (integrable_const _), integral_add j₁ j₂, integral_const,
        probReal_univ, one_smul]
    rw [← h₆]
    refine integral_mono hm.abs.integrable (j₃.add (integrable_const _)) fun ω ↦ ?_
    have h₇ := abs_add_three (min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω)))
      (clip s (y₁ ω) + clip s (y₂ ω) - v) v
    have h₈ : min (x ω) (s / 2) - (clip s (y₁ ω) + clip s (y₂ ω)) +
        (clip s (y₁ ω) + clip s (y₂ ω) - v) + v = min (x ω) (s / 2) := by ring
    rw [h₈] at h₇
    exact h₇
  have h₆ : |v| ≤ 2 * η + 3 * c := abs_le.2 ⟨by linarith, by linarith⟩
  rw [eC, ← hc]
  linarith

/-! ### The mean of `|x|` is not small -/

/-- **A variable of size one whose large values are rare has a mean size that is not small.** -/
theorem exists_le_integral_abs {κ C : ℝ} (hκ : 2 < κ) (hC : 0 ≤ C) {r : ℕ} (hr : 1 ≤ r) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ x : Blocks → ℝ, HasMoments x →
      (∀ u : ℝ, 0 < u → blockLaw.real {ω | u ≤ max (-x ω) 0} ≤ C * u ^ (-κ)) →
      ∫ ω, max (x ω) 0 ^ (2 * r + 2) ∂blockLaw ≤ C → ∫ ω, x ω ^ 2 ∂blockLaw = 1 →
        ζ ≤ ∫ ω, |x ω| ∂blockLaw := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * C / (1 - 2 ^ (2 - κ)) := ⟨_, rfl⟩
  have t : Tendsto (fun K : ℝ ↦ D * K ^ (-(κ - 2))) atTop (𝓝 (D * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul D
  rw [mul_zero] at t
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max K₀ (max 1 (4 * C)) := ⟨_, rfl⟩
  have K₁ : 1 ≤ K := by
    rw [hK]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have K₂ : 4 * C ≤ K := by
    rw [hK]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have K₃ : D * K ^ (2 - κ) ≤ 1 / 4 := by
    have h₁ := hK₀ K (by
      rw [hK]
      exact le_max_left _ _)
    have h₂ : -(κ - 2) = 2 - κ := by ring
    rw [h₂] at h₁
    exact h₁.le
  have K₄ : 0 < K := one_pos.trans_le K₁
  refine ⟨1 / (2 * K), by positivity, fun x hx ht hup h₂ ↦ ?_⟩
  have hn := hx.neg.max_zero
  have n₀ : ∀ ω, 0 ≤ max (-x ω) 0 := fun ω ↦ le_max_right _ _
  have h₃ := integral_large_le hn n₀ hκ hC ht K₄
  rw [← hD] at h₃
  have i₁ := hx.abs.integrable.const_mul K
  have i₂ : Integrable (fun ω ↦ if K ≤ max (-x ω) 0 then max (-x ω) 0 ^ 2 else 0) blockLaw := by
    refine (hn.integrable_pow 2).mono' (Measurable.ite (measurableSet_le measurable_const hn.1)
      (hn.1.pow_const 2) measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h₄ := sq_nonneg (max (-x ω) 0)
    split_ifs
    · exact (Real.norm_of_nonneg h₄).le
    · exact norm_zero.le.trans h₄
  have i₃ := (hx.max_zero.integrable_pow (2 * r + 2)).div_const K
  have i₄ : Integrable (fun ω ↦ K * |x ω| +
      (if K ≤ max (-x ω) 0 then max (-x ω) 0 ^ 2 else 0)) blockLaw := i₁.add i₂
  have pw : ∀ ω, x ω ^ 2 ≤ K * |x ω| + (if K ≤ max (-x ω) 0 then max (-x ω) 0 ^ 2 else 0) +
      max (x ω) 0 ^ (2 * r + 2) / K := by
    intro ω
    have p₁ : 0 ≤ K * |x ω| := mul_nonneg K₄.le (abs_nonneg _)
    have p₂ : (0 : ℝ) ≤ if K ≤ max (-x ω) 0 then max (-x ω) 0 ^ 2 else 0 := by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have p₃ : 0 ≤ max (x ω) 0 ^ (2 * r + 2) / K :=
      div_nonneg (pow_nonneg (le_max_right _ _) _) K₄.le
    rcases le_total |x ω| K with h₄ | h₄
    · have h₅ := mul_le_mul_of_nonneg_right h₄ (abs_nonneg (x ω))
      rw [abs_mul_abs_self, ← pow_two] at h₅
      linarith
    · rcases le_total 0 (x ω) with h₅ | h₅
      · rw [abs_of_nonneg h₅] at h₄
        have h₆ : x ω ^ 2 ≤ max (x ω) 0 ^ (2 * r + 2) / K := by
          rw [max_eq_left h₅, le_div_iff₀ K₄, pow_add, mul_comm]
          refine mul_le_mul_of_nonneg_right (h₄.trans ?_) (sq_nonneg _)
          exact le_self_pow₀ (K₁.trans h₄) (by omega)
        linarith
      · rw [abs_of_nonpos h₅] at h₄
        have h₆ : max (-x ω) 0 = -x ω := max_eq_left (by linarith)
        rw [h₆] at p₂ ⊢
        rw [if_pos h₄, neg_sq]
        linarith
  have h₄ : ∫ ω, x ω ^ 2 ∂blockLaw ≤ K * ∫ ω, |x ω| ∂blockLaw +
      ∫ ω, (if K ≤ max (-x ω) 0 then max (-x ω) 0 ^ 2 else 0) ∂blockLaw +
        (∫ ω, max (x ω) 0 ^ (2 * r + 2) ∂blockLaw) / K := by
    rw [← integral_const_mul, ← integral_div, ← integral_add i₁ i₂, ← integral_add i₄ i₃]
    exact integral_mono (hx.integrable_pow 2) (i₄.add i₃) pw
  have h₅ : (∫ ω, max (x ω) 0 ^ (2 * r + 2) ∂blockLaw) / K ≤ 1 / 4 := by
    rw [div_le_iff₀ K₄]
    linarith
  rw [h₂] at h₄
  rw [div_le_iff₀ (by linarith)]
  linarith

end GroupApproximation.KExclusion.Price
