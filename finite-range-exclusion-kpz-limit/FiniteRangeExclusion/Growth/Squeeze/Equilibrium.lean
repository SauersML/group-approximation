/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Size
public import FiniteRangeExclusion.Growth.Rings.Moves
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Squeeze.Lower

/-!
# The squeeze in equilibrium

The lower half of the squeeze has an error that is a small multiple of two variances at the end, one
for the exclusion process and one for the rule itself.  In equilibrium each of them is at most a
constant times the width of the test functions, the roughness of the front and the size of the
fluctuations (`FlatEndValues`).  The size for the rule itself is not known in advance.  But for the
two indicators `h_0(0) ≥ 0` and `h_T(0) ≥ T / 2` the quantity `J` is this size, up to a constant
(`SizeFromJ`), so the same inequality bounds it by the size for the exclusion process, and the
small factor lets the unknown size be absorbed (`size_absorbed`).

* `equilibriumSqueeze_of`: the statement `EquilibriumSqueeze`. -/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Squeeze

theorem boxSize_nonneg (N m : ℕ) {c k T : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hT : 0 ≤ T) :
    0 ≤ boxSize N (grow N m 0 0 c k) T := by
  have hR : (grow N m 0 0 c k).Nonneg := boxRule_nonneg (by linarith) hc hk
  unfold boxSize cornerMean
  refine tsum_nonneg fun h ↦ ?_
  split_ifs
  · exact mul_nonneg (weight_nonneg N 0 0 h)
      (tsum_nonneg fun l ↦ mul_nonneg (Rings.weight_nonneg hR hT l) (abs_nonneg _))
  · exact le_rfl

/-- The size `w₁` for the rule is at most a multiple of the size `w₀` for the exclusion process, if
the factor `θ` in front of the error is at most `1 / 8`.  Here `x₀` and `x₁` are the values of `J`
for the two indicators. -/
theorem size_absorbed {w₀ w₁ x₀ x₁ θ η : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hθ : θ ≤ 1 / 8)
    (hη : η ≤ 1) (h0 : -(w₀ / 4) - 1 ≤ x₀) (h1 : x₁ ≤ -(w₁ / 4))
    (h : x₀ - θ * (4 + w₀ + w₁) - η ≤ x₁) : w₁ ≤ 3 * w₀ + 20 := by
  have h2 := mul_le_mul_of_nonneg_right hθ (by linarith : 0 ≤ 4 + w₀ + w₁)
  linarith

/-- The error of the lower half, once the size for the rule is absorbed. -/
theorem error_absorbed {w₀ w₁ s θ η ε : ℝ} (hw₀ : 0 ≤ w₀) (hs : 1 ≤ s) (hθ0 : 0 ≤ θ)
    (hθ : 44 * θ ≤ ε) (hη : 2 * η ≤ ε) (hε : 0 ≤ ε) (h : w₁ ≤ 3 * w₀ + 20) :
    θ * (2 * s + w₀ + w₁) + η ≤ ε * (s + w₀) := by
  have h1 : θ * (2 * s + w₀ + w₁) ≤ θ * (22 * (s + w₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ0
  have h2 := mul_le_mul_of_nonneg_right hθ (by linarith : 0 ≤ s + w₀)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s + w₀) hε
  linarith

/-- **The squeeze in equilibrium.** -/
theorem equilibriumSqueeze_of (hF : Falls) (hL : LowerSqueeze) (hT : TestRises)
    (hV : FlatEndValues) (hS : SizeFromJ) : EquilibriumSqueeze := by
  intro m c k ε hc hk hε
  obtain ⟨C, hC, hend⟩ := hV
  -- the asymmetry of the rule is made at least `1`
  obtain ⟨d, hd⟩ : ∃ d, d = max c 1 := ⟨_, rfl⟩
  have hcd : c ≤ d := by
    rw [hd]
    exact le_max_left c 1
  have hd0 : 0 ≤ d := hc.trans hcd
  have hd1 : max d 1 = d := by
    rw [hd]
    exact max_eq_left (le_max_right c 1)
  -- the small factor
  have hC1 : 0 < C + 1 := by linarith
  have hmin : 0 < min (ε / 44) (1 / 8) := lt_min (by linarith) (by norm_num)
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = min (ε / 44) (1 / 8) / (C + 1) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂]
    exact div_pos hmin hC1
  have hθ0 : 0 ≤ ε₂ * C := mul_nonneg hε₂0.le hC
  have hθ : ε₂ * C ≤ min (ε / 44) (1 / 8) := by
    have h1 : ε₂ * (C + 1) = min (ε / 44) (1 / 8) := by
      rw [hε₂]
      exact div_mul_cancel₀ _ hC1.ne'
    linarith
  have hθ1 : 44 * (ε₂ * C) ≤ ε := by linarith [hθ.trans (min_le_left _ _)]
  have hθ2 : ε₂ * C ≤ 1 / 8 := hθ.trans (min_le_right _ _)
  have hη : 0 < min 1 (ε / 2) := lt_min one_pos (by linarith)
  have hη1 : min 1 (ε / 2) ≤ 1 := min_le_left _ _
  have hη2 : 2 * min 1 (ε / 2) ≤ ε := by linarith [min_le_right 1 (ε / 2)]
  obtain ⟨c', hc', h1⟩ := hL m d k ε₂ hd0 hk hε₂0
  rw [hd1] at hc' h1
  have hc0 : 0 ≤ c' := hd0.trans hc'
  refine ⟨c', hcd.trans hc', fun T hT1 ↦ ?_⟩
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  -- the lower half for test functions, with the variances at the end put in
  have main : ∀ (A : Finset ℤ) (K : ℝ), 0 ≤ K → A.Nonempty → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ F G : Front → ℝ, IsTest A 0 K F → IsTest A (T / 2) K G →
        boxJ N 0 0 (grow N m 0 0 c' 0) [(F, T)] G -
            ε₂ * C * (2 * (1 + K + ∑ x ∈ A, √|(x : ℝ)|) + boxSize N (grow N m 0 0 c' 0) T +
              boxSize N (grow N m 0 0 d k) T) - min 1 (ε / 2) ≤
          boxJ N 0 0 (grow N m 0 0 d k) [(F, T)] G := by
    intro A K hK hA
    obtain ⟨D₁, hD₁⟩ := hT A 0 K hA
    obtain ⟨D₂, hD₂⟩ := hT A (T / 2) K hA
    obtain ⟨N₁, h2⟩ := h1 T (max D₁ D₂) _ hη
    obtain ⟨N₂, h3⟩ := hend m c' 0 T K A hc0 le_rfl hT0 hK hA
    obtain ⟨N₃, h4⟩ := hend m d k T K A hd0 hk hT0 hK hA
    refine ⟨max N₁ (max N₂ N₃), fun N hN F G hF1 hG1 ↦ ?_⟩
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN2 : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN3 : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have h5 : boxJ N 0 0 (grow N m 0 0 c' 0) [(F, T)] G -
          ε₂ * (∑' h, boxWeight N 0 0 h * ((grow N m 0 0 c' 0).semi T G h *
              (1 - (grow N m 0 0 c' 0).semi T G h)) +
            Real.exp (cornerRate 0 0 * T) * ∑' h, boxWeight N 0 0 h *
              ((growBack N m 0 0 d k).semi T F h * (1 - (growBack N m 0 0 d k).semi T F h))) -
          min 1 (ε / 2) ≤
        boxJ N 0 0 (grow N m 0 0 d k) [(F, T)] G :=
      h2 N hN1 0 0 T F G (by norm_num) (by norm_num) hT1 le_rfl
        (enlarge (hD₁ F hF1) (le_max_left _ _)) (enlarge (hD₂ G hG1) (le_max_right _ _))
    have e : Real.exp (cornerRate 0 0 * T) = 1 := by
      rw [cornerRate, sub_self, zero_div, zero_mul, Real.exp_zero]
    rw [e, one_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left
      (add_le_add (h3 N hN2 F G hF1 hG1).1 (h4 N hN3 F G hF1 hG1).2) hε₂0.le
    linarith
  intro A K hK hA
  obtain ⟨D₁, hD₁⟩ := hT A 0 K hA
  obtain ⟨D₂, hD₂⟩ := hT A (T / 2) K hA
  obtain ⟨N₁, h2⟩ := main A K hK hA
  obtain ⟨N₂, h3⟩ := main {0} 1 zero_le_one (Finset.singleton_nonempty 0)
  refine ⟨max (max N₁ N₂) 1, fun N hN F G hF1 hG1 ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have rF : Rising (max D₁ D₂) F := enlarge (hD₁ F hF1) (le_max_left _ _)
  have rG : Rising (max D₁ D₂) G := enlarge (hD₂ G hG1) (le_max_right _ _)
  have z1 : |(0 : ℝ)| ≤ 1 := by norm_num
  have z2 : |(0 : ℝ) - 0| ≤ 1 / 2 := by norm_num
  refine ⟨hF N m 0 0 c 0 c k T _ F G hN0 z1 z1 z2 hc le_rfl le_rfl hk hT0 rF rG, ?_⟩
  have h4 := hF N m 0 0 c k d k T _ F G hN0 z1 z1 z2 hc hk hcd le_rfl hT0 rF rG
  have h5 := h2 N hN1 F G hF1 hG1
  have h6 := h3 N hN2 (above 0) (above (T / 2)) (isTest_above 0) (isTest_above (T / 2))
  have e : ∑ x ∈ ({0} : Finset ℤ), √|(x : ℝ)| = 0 := by
    rw [Finset.sum_singleton, Int.cast_zero, abs_zero, Real.sqrt_zero]
  have e' : (2 : ℝ) * (1 + 1 + 0) = 4 := by norm_num
  rw [e, e'] at h6
  have w0 := boxSize_nonneg N m hc0 le_rfl hT0
  have w1 := boxSize_nonneg N m hd0 hk hT0
  have h7 := size_absorbed w0 w1 hθ2 hη1 (hS N m c' 0 T hN0 hc0 le_rfl hT0).1
    (hS N m d k T hN0 hd0 hk hT0).2 h6
  have hs : 0 ≤ ∑ x ∈ A, √|(x : ℝ)| := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h8 := error_absorbed w0 (by linarith : 1 ≤ 1 + K + ∑ x ∈ A, √|(x : ℝ)|) hθ0 hθ1 hη2 hε.le h7
  linarith

end FiniteRangeExclusion.Growth.Squeeze
