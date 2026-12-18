import GroupApproximation.Growth.Law.AnyStartStatement
import GroupApproximation.Growth.Law.Converge
import GroupApproximation.Growth.Law.WalkStart

/-!
# Many starts at once, and random starts: proofs

If the comparison failed for starts in a compact set, for a sequence of scales, a subsequence of
these starts would converge, and `SameLimit` applies to it (`sameLimitControlled`).  A start made of
two random walks lies in one compact set up to a small probability (`sameLimitWalks`).

Relative to `ExclusionLimit`, a theorem of the literature that is not proved here.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace GroupApproximation.Growth.Law

/-- See `SameLimitControlled`. -/
theorem sameLimitControlled (hS : SameLimit) : SameLimitControlled := by
  intro H m n c k A ε δ pts g hc hk hδ hpts hε
  by_contra hcon
  have h1 : ∀ j : ℕ, ∃ ρ ≥ (j : ℝ) + 1, ∃ h : Front, curve ρ h ∈ Controlled A δ ∧
      ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω)
        (P' : Measure Ω') (X : ℝ≥0 → Ω → Front) (X' : ℝ≥0 → Ω' → Front),
        GrowsFrom P m c k h X ∧ GrowsFrom P' m c 0 h X' ∧
          ε < |meanAt P X (2 * ρ ^ 3) pts g - meanAt P' X' (2 * ρ ^ 3) pts g| := by
    intro j
    by_contra h2
    refine hcon ⟨(j : ℝ) + 1, fun ρ hρ h hh Ω Ω' mΩ mΩ' P P' X X' hX hX' ↦ ?_⟩
    by_contra h3
    exact h2 ⟨ρ, hρ, h, hh, Ω, Ω', mΩ, mΩ', P, P', X, X', hX, hX', not_le.1 h3⟩
  choose ρ hρ h hh Ω Ω' mΩ mΩ' P P' X X' hX hX' hbad using h1
  have ρ1 : ∀ j, 1 ≤ ρ j := fun j ↦ by linarith [hρ j, Nat.cast_nonneg (α := ℝ) j]
  have hρt : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by linarith [hρ j]) tendsto_natCast_atTop_atTop
  obtain ⟨f, -, φ, hφ, hlim⟩ := (isCompact_controlled A hδ).tendsto_subseq hh
  have hconv := startsConverge_of_curve (h := fun j ↦ h (φ j)) (fun j ↦ ρ1 (φ j))
    (hρt.comp hφ.tendsto_atTop) (fun j ↦ hh (φ j)) hlim
  have a1 := hS H m (c, k) ⟨hc, hk⟩ f _ _ hconv n pts hpts (fun j ↦ Ω (φ j)) (fun j ↦ mΩ (φ j))
    (fun j ↦ P (φ j)) (fun j ↦ X (φ j)) (fun j ↦ hX (φ j)) g
  have a2 := hS H m (c, 0) ⟨hc, le_rfl⟩ f _ _ hconv n pts hpts (fun j ↦ Ω' (φ j))
    (fun j ↦ mΩ' (φ j)) (fun j ↦ P' (φ j)) (fun j ↦ X' (φ j)) (fun j ↦ hX' (φ j)) g
  have a3 := (a1.sub a2).abs
  rw [sub_self, abs_zero] at a3
  obtain ⟨j, hj⟩ := (a3.eventually_lt_const hε).exists
  exact lt_asymm hj (hbad (φ j))

lemma abs_meanAt_le {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → Front) (T : ℝ) (pts : Fin n → ℝ × ℝ)
    (g : (Fin n → ℝ) →ᵇ ℝ) : |meanAt P X T pts g| ≤ ‖g‖ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω ↦ g fun i ↦ rescaled T (fun t ↦ X t ω) (pts i))
    (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
  rw [probReal_univ, mul_one] at h1
  exact h1

/-- See `SameLimitWalks`. -/
theorem sameLimitWalks (hS : SameLimit) (hM : CornerMeanOne) : SameLimitWalks := by
  intro H m n a b c k ε pts g hc hk hpts hε
  have hg : 0 ≤ ‖g‖ := norm_nonneg g
  obtain ⟨A, δ, hδ, hw⟩ := walks_controlled a b (ε := ε / (4 * (‖g‖ + 1))) (by positivity)
  obtain ⟨ρ₀, h1⟩ := sameLimitControlled hS H m n c k A (ε / 2) δ pts g hc hk hδ hpts
    (half_pos hε)
  refine ⟨max ρ₀ 1, fun ρ hρ N hN Ω Ω' mΩ mΩ' P P' X X' hX hX' ↦ ?_⟩
  have hρ₀ : ρ₀ ≤ ρ := (le_max_left _ _).trans hρ
  obtain ⟨s1, b1⟩ := hw ρ N ((le_max_right _ _).trans hρ)
  obtain ⟨D, hD⟩ : ∃ D : Front → ℝ, D = fun h ↦
      |meanAt (P h) (X h) (2 * ρ ^ 3) pts g - meanAt (P' h) (X' h) (2 * ρ ^ 3) pts g| := ⟨_, rfl⟩
  have D0 : ∀ h, 0 ≤ D h := fun h ↦ by
    rw [hD]
    exact abs_nonneg _
  have D1 : ∀ h, D h ≤ 2 * ‖g‖ := fun h ↦ by
    haveI := (hX h).prob
    haveI := (hX' h).prob
    have i1 := abs_le.1 (abs_meanAt_le (P h) (X h) (2 * ρ ^ 3) pts g)
    have i2 := abs_le.1 (abs_meanAt_le (P' h) (X' h) (2 * ρ ^ 3) pts g)
    rw [hD]
    exact abs_le.2 ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩
  have D2 : ∀ h, curve ρ h ∈ Controlled A δ → D h ≤ ε / 2 := fun h hh ↦ by
    rw [hD]
    exact h1 ρ hρ₀ h hh _ _ _ _ _ _ _ _ (hX h) (hX' h)
  obtain ⟨p, hp⟩ : ∃ p : Front → ℝ, p = fun h ↦
      if h 0 = 0 then boxWeight N (a / ρ) (b / ρ) h else 0 := ⟨_, rfl⟩
  have p1 : HasSum p 1 := by
    rw [hp]
    exact hM N (a / ρ) (b / ρ) hN
  have w0 : ∀ h, 0 ≤ boxWeight N (a / ρ) (b / ρ) h := Starts.weight_nonneg N _ _
  have bound : ∀ h, ‖p h * D h‖ ≤
      ε / 2 * p h + 2 * ‖g‖ * (boxWeight N (a / ρ) (b / ρ) h * astray A δ ρ h) := by
    intro h
    have t0 := mul_nonneg (w0 h) (astray_nonneg A δ ρ h)
    by_cases h0 : h 0 = 0
    · have e : p h = boxWeight N (a / ρ) (b / ρ) h := by
        rw [hp]
        exact if_pos h0
      rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w0 h) (D0 h))]
      by_cases hh : curve ρ h ∈ Controlled A δ
      · have i1 := mul_le_mul_of_nonneg_left (D2 h hh) (w0 h)
        have i2 := mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hg) t0
        linarith
      · have i1 := mul_le_mul_of_nonneg_left (D1 h) (w0 h)
        have i2 := mul_nonneg (half_pos hε).le (w0 h)
        have i3 : h ∈ Astray A δ ρ := ⟨h0, hh⟩
        rw [astray_of_mem i3, mul_one]
        linarith
    · have e : p h = 0 := by
        rw [hp]
        exact if_neg h0
      rw [e, zero_mul, norm_zero, mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hg) t0
  have key := tsum_of_norm_bounded ((p1.mul_left (ε / 2)).add (s1.hasSum.mul_left (2 * ‖g‖))) bound
  have fin : 2 * ‖g‖ * (ε / (4 * (‖g‖ + 1))) ≤ ε / 2 := by
    have i1 : 0 ≤ ε / (4 * (‖g‖ + 1)) := by positivity
    have i2 : ε / (4 * (‖g‖ + 1)) * (4 * (‖g‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hg)
  have total : ∑' h, p h * D h ≤ ε := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    linarith
  rw [hp, hD] at total
  exact total

end GroupApproximation.Growth.Law
