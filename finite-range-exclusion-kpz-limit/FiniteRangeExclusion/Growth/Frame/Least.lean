/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Frame.Size

/-!
# The rule without falls and without window moves fluctuates least

Falls and reversible window moves push the correlation `J` of increasing functions in one direction.
For two indicators `J` is minus a quarter of the size of the fluctuations, up to a constant.  So the
totally asymmetric exclusion process has the smallest fluctuations in the family, up to the constant
`4`, and a lower bound for it is a lower bound for every rule, with the same constant.

* `falls_of`: the statement `Falls`, from the interpolation between two rules and the two signs.
* `leastSize_of`: the statement `LeastSize`.
* `sizeFromBelow_of`: the statement `SizeFromBelow`, from the lower bound for one process.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace FiniteRangeExclusion.Growth

/-- `J` goes down when the asymmetry or the rate of the windows goes up. -/
theorem falls_of (hK : KeepsRising) (hC : Converges) (hI : Interpolation) (hP : FormsNonneg) :
    Falls := by
  intro N m a b c₀ k₀ c₁ k₁ t D F G hN ha hb hab hc₀ hk₀ hc hk ht hF hG
  have hc₁ : 0 ≤ c₁ := hc₀.trans hc
  have hk₁ : 0 ≤ k₁ := hk₀.trans hk
  have hF1 : ∀ h, 0 ≤ F h ∧ F h ≤ 1 := fun h ↦ ⟨hF.nonneg h, hF.le_one h⟩
  have hw : ∀ h, 0 ≤ boxWeight N a b h := by
    intro h
    have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos b
    unfold boxWeight
    split_ifs
    · positivity
    · exact le_rfl
  -- the functions that occur are in the class `Rising`
  obtain ⟨D₁, hD₁⟩ := hK m (1 + c₁ + k₁) D t
  have hV : ∀ c k s, 0 ≤ c → c ≤ c₁ → 0 ≤ k → k ≤ k₁ → 0 ≤ s → s ≤ t →
      Rising D₁ ((grow N m a b c k).semi s G) := fun c k s h1 h2 h3 h4 h5 h6 ↦
    (hD₁ N a b (1 + c) c k s F G ha hb (by linarith) (by linarith) h1 (by linarith) h3
      (by linarith) h5 h6 hF hG).1
  have hU : ∀ s, 0 ≤ s → s ≤ t → Rising D₁ ((growBack N m a b c₁ k₁).semi s F) :=
    fun s h5 h6 ↦ (hD₁ N a b c₁ (1 + c₁) k₁ s G F ha hb hc₁ (by linarith) (by linarith)
      (by linarith) hk₁ (by linarith) h5 h6 hG hF).1
  obtain ⟨D₂, hD₂⟩ := hK m (1 + c₁ + k₁) (max D D₁) t
  have hmax : ∀ {E : ℝ} {H : Front → ℝ}, Rising E H → E ≤ max D D₁ → Rising (max D D₁) H :=
    fun hH hE ↦ ⟨hH.mono, hH.nonneg, hH.le_one,
      fun h ↦ (hH.low h).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le),
      fun h ↦ (hH.high h).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)⟩
  have hsum : ∀ c k, 0 ≤ c → c ≤ c₁ → 0 ≤ k → k ≤ k₁ → Summable fun h ↦
      boxWeight N a b h * (F h * (grow N m a b c k).semi t G h - isUp h) := by
    intro c k h1 h2 h3 h4
    have h5 := (hD₂ N a b 0 0 0 0 F ((grow N m a b c k).semi t G) ha hb le_rfl (by linarith)
      le_rfl (by linarith) le_rfl (by linarith) le_rfl ht (hmax hF (le_max_left _ _))
      (hmax (hV c k t h1 h2 h3 h4 ht le_rfl) (le_max_right _ _))).2
    refine Summable.of_norm ((hC N a b D₂ _ hab h5).congr fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw h)]
  -- the difference of the two values of `J` is the integral of a function that is not negative
  obtain ⟨f, _, h1, h2⟩ :=
    hI N m a b c₀ k₀ c₁ k₁ t D F G hN hab hc₀ hk₀ hc₁ hk₁ ht hF.mono hF1 hG
  have h3 : 0 ≤ ∫ s in (0 : ℝ)..t, f s := by
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    have hU' := hU (t - s) (sub_nonneg.2 hs.2) (sub_le_self t hs.1)
    have hV' := hV c₀ k₀ s hc₀ hc hk₀ hk hs.1 hs.2
    obtain ⟨h4, h5, _⟩ := hP N m a b D₁ _ _ hab hU'.mono
      (fun h ↦ ⟨hU'.nonneg h, hU'.le_one h⟩) hV'
    exact (mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (sub_nonneg.2 hk) h5)
      (mul_nonneg (by linarith) h4))).trans ((h2 s hs).2 hc)
  rw [← h1] at h3
  have h4 : ∑' h, boxWeight N a b h * (F h * ((grow N m a b c₀ k₀).semi t G h -
        (grow N m a b c₁ k₁).semi t G h)) =
      boxJ N a b (grow N m a b c₀ k₀) [(F, t)] G - boxJ N a b (grow N m a b c₁ k₁) [(F, t)] G := by
    refine Eq.trans (tsum_congr fun h ↦ ?_)
      ((hsum c₀ k₀ hc₀ hc hk₀ hk).tsum_sub (hsum c₁ k₁ hc₁ le_rfl hk₁ le_rfl))
    change boxWeight N a b h * (F h * ((grow N m a b c₀ k₀).semi t G h -
        (grow N m a b c₁ k₁).semi t G h)) =
      boxWeight N a b h * (F h * (grow N m a b c₀ k₀).semi t G h - isUp h) -
        boxWeight N a b h * (F h * (grow N m a b c₁ k₁).semi t G h - isUp h)
    ring
  rw [h4] at h3
  exact sub_nonneg.1 h3

/-- The rule in which minima rise and nothing else happens fluctuates least. -/
theorem leastSize_of (hF : Falls) (hT : TestRises) (hS : SizeFromJ) : LeastSize := by
  intro N m c k T hN hc hk hT0
  obtain ⟨D₁, hD₁⟩ := hT {0} 0 1 (Finset.singleton_nonempty 0)
  obtain ⟨D₂, hD₂⟩ := hT {0} (T / 2) 1 (Finset.singleton_nonempty 0)
  have hmax : ∀ {E : ℝ} {H : Front → ℝ}, Rising E H → E ≤ max D₁ D₂ → Rising (max D₁ D₂) H :=
    fun hH hE ↦ ⟨hH.mono, hH.nonneg, hH.le_one,
      fun h ↦ (hH.low h).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le),
      fun h ↦ (hH.high h).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)⟩
  have h1 := hF N m 0 0 0 0 c k T (max D₁ D₂) (above 0) (above (T / 2)) hN (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl hc hk hT0
    (hmax (hD₁ _ (isTest_above 0)) (le_max_left _ _))
    (hmax (hD₂ _ (isTest_above (T / 2))) (le_max_right _ _))
  have h2 := (hS N m c k T hN hc hk hT0).1
  have h3 := (hS N m 0 0 T hN le_rfl le_rfl hT0).2
  linarith

/-- A lower bound for the totally asymmetric exclusion process is one for every rule of the family.
-/
theorem sizeFromBelow_of (hL : LeastSize) (hB : TasepFromBelow) : SizeFromBelow := by
  obtain ⟨κ, hκ, T₀, h1⟩ := hB
  have h2 : Tendsto (fun T : ℝ ↦ T ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨T₁, h3⟩ := eventually_atTop.1 (h2.eventually_ge_atTop (8 / κ))
  refine ⟨κ / 2, half_pos hκ, max (max T₀ T₁) 0, fun T hT ↦ ?_⟩
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : 0 ≤ T := (le_max_right _ _).trans hT
  obtain ⟨N₀, h4⟩ := h1 T hT0
  refine ⟨max N₀ 1, fun N hN m c k hc hk ↦ ?_⟩
  have h5 := h4 N ((le_max_left _ _).trans hN) m
  have h6 := hL N m c k T (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)) hc hk hT2
  have h7 : 8 ≤ T ^ (1 / 3 : ℝ) * κ := (div_le_iff₀ hκ).1 (h3 T hT1)
  linarith

end FiniteRangeExclusion.Growth
