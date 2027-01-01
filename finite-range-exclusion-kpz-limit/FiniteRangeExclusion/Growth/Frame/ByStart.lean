/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Corner.Ends
public import FiniteRangeExclusion.Growth.Rings.Rising

/-!
# The squeeze start by start

Let `Φ`, `Ψ` and `Ψ'` be the means of an increasing function `G` at the time `t`, as functions of
the start: for the rule with window moves, for the exclusion process with the same asymmetry, and
for one with a larger asymmetry.  They are increasing themselves, so the squeeze applies with these
functions in the start.

* The upper half, with `Φ` in the start, says `∫ Φ * (Ψ - Φ) ≥ 0`.
* The lower half, with `Ψ` in the start, says `∫ Ψ * (Ψ' - Φ) ≤` error.

Hence `∫ (Ψ - Φ) ^ 2 ≤ ∫ Ψ * (Ψ - Φ) ≤ ∫ |Ψ - Ψ'| +` error.  The error is a small multiple of two
variances, and each of them is at most the integral of `G`, or of `1 - G`, on its finite side.

A function `χ` cuts off the starts on the side where the weight grows.  For `b < a` it increases,
and `χ * Φ` and `χ * Ψ` take the places of `Φ` and `Ψ` in the start.  For `a < b` it decreases, and
these are `1 - χ * (1 - Φ)` and `1 - χ * (1 - Ψ)`.  In both cases the difference of the two
functions is `χ * (Ψ - Φ)`. -/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

/-- From masses to sums of real numbers. -/
theorem mul_tsum_le_of_mass {N : ℕ} {a b e K : ℝ} {f : Front → ℝ} (he : 0 < e) (hK : 0 ≤ K)
    (hf : ∀ h, 0 ≤ f h) (h : ENNReal.ofReal e * boxMass N a b f ≤ ENNReal.ofReal K) :
    e * ∑' g, boxWeight N a b g * f g ≤ K := by
  have h0 : ∀ g, 0 ≤ boxWeight N a b g * f g := fun g ↦
    mul_nonneg (Corner.boxWeight_nonneg N a b g) (hf g)
  have h1 : boxMass N a b f ≠ ∞ := by
    intro h2
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 he).ne'] at h
    exact absurd h (not_le.2 ENNReal.ofReal_lt_top)
  have h2 : Summable fun g ↦ boxWeight N a b g * f g := Corner.summable_of_mass h0 h1
  have h3 : boxMass N a b f = ENNReal.ofReal (∑' g, boxWeight N a b g * f g) :=
    (ENNReal.ofReal_tsum_of_nonneg h0 h2).symm
  rw [h3, ← ENNReal.ofReal_mul he.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff hK).1 h

/-- The difference of two functions of the class `Rising` is summable over all starts. -/
theorem summable_abs_sub (hC : Converges) {N : ℕ} {a b D D' : ℝ} (hab : |a - b| ≤ 1 / 2)
    {X Y : Front → ℝ} (hX : Rising D X) (hY : Rising D' Y) :
    Summable fun h ↦ boxWeight N a b h * |X h - Y h| := by
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (abs_nonneg _)) (fun h ↦ ?_)
    ((hC N a b _ _ hab hX).add (hC N a b _ _ hab hY))
  have h3 := abs_sub_le (X h) (isUp h) (Y h)
  rw [abs_sub_comm (isUp h) (Y h)] at h3
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h3 (hw h)

/-! ### Functions that are cut off -/

/-- `F` or `G`: this keeps the class `Rising`. -/
theorem Rising.union {D : ℝ} {F G : Front → ℝ} (hF : Rising D F) (hG : Rising D G) :
    Rising (2 * |D|) fun h ↦ 1 - (1 - F h) * (1 - G h) where
  mono h g hhg := by
    have h1 : F h ≤ F g := hF.mono hhg
    have h2 : G h ≤ G g := hG.mono hhg
    have h3 := mul_le_mul (sub_le_sub_left h1 1) (sub_le_sub_left h2 1)
      (sub_nonneg.2 (hG.le_one g)) (sub_nonneg.2 (hF.le_one h))
    exact sub_le_sub_left h3 1
  nonneg h := sub_nonneg.2 (mul_le_one₀ (sub_le_self 1 (hF.nonneg h))
    (sub_nonneg.2 (hG.le_one h)) (sub_le_self 1 (hG.nonneg h)))
  le_one h := sub_le_self 1 (mul_nonneg (sub_nonneg.2 (hF.le_one h)) (sub_nonneg.2 (hG.le_one h)))
  low h := by
    have h1 := (hF.weaken (le_abs_self D)).low h
    have h2 := (hG.weaken (le_abs_self D)).low h
    have h3 := mul_nonneg (hF.nonneg h) (hG.nonneg h)
    linarith
  high h := by
    have h1 := (hF.weaken (le_abs_self D)).high h
    have h2 : (1 - F h) * (1 - G h) ≤ 1 - F h :=
      mul_le_of_le_one_right (sub_nonneg.2 (hF.le_one h)) (sub_le_self 1 (hG.nonneg h))
    have h3 := sub_nonneg.2 (hF.le_one h)
    linarith

theorem one_sub_semi {I : Type*} [Fintype I] {R : Rings Front I} {X : Front → ℝ}
    (hX : Corner.InUnit X) (t : ℝ) (h : Front) :
    1 - R.semi t X h = R.semi t (fun g ↦ 1 - X g) h := by
  have e : (fun g ↦ 1 + -1 * X g) = fun g ↦ 1 - X g := funext fun g ↦ by ring
  have h1 := Rings.semi_affine (R := R) hX.tame 1 (-1) t h
  rw [e] at h1
  rw [h1]
  ring

section Cut

variable {D D' a b : ℝ} {F X : Front → ℝ}

theorem Cut.weaken (h : Cut D a b X) (hD : D ≤ D') : Cut D' a b X :=
  h.imp (fun h ↦ ⟨h.1, h.2.weaken hD⟩) fun h ↦ ⟨h.1, h.2.weaken hD⟩

theorem Cut.inUnit (h : Cut D a b X) : Corner.InUnit X := by
  intro g
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨h.nonneg g, h.le_one g⟩
  · have h1 : 0 ≤ 1 - X g := h.nonneg g
    have h2 : 1 - X g ≤ 1 := h.le_one g
    exact ⟨by linarith, by linarith⟩

theorem Cut.mul (hF : Cut D a b F) (hX : Cut D a b X) : Cut (2 * |D|) a b fun h ↦ F h * X h := by
  rcases hF with ⟨h1, hF⟩ | ⟨h1, hF⟩ <;> rcases hX with ⟨h2, hX⟩ | ⟨h2, hX⟩
  · exact Or.inl ⟨h1, hF.mul hX⟩
  · exact absurd h1 (lt_asymm h2)
  · exact absurd h1 (lt_asymm h2)
  · have h3 : Rising (2 * |D|) fun h ↦ 1 - (1 - (1 - F h)) * (1 - (1 - X h)) := hF.union hX
    have e : (fun h ↦ 1 - (1 - (1 - F h)) * (1 - (1 - X h))) = fun h ↦ 1 - F h * X h :=
      funext fun h ↦ by ring
    rw [e] at h3
    exact Or.inr ⟨h1, h3⟩

/-- A growth rule keeps this class too, uniformly in the box. -/
theorem cut_semi (hK : KeepsRising) (m : ℕ) (r D t₀ : ℝ) : ∃ D' : ℝ, D ≤ D' ∧
    ∀ (N : ℕ) (a b c k t : ℝ) (X : Front → ℝ), |a| ≤ 1 → |b| ≤ 1 → 0 ≤ c → 1 + c ≤ r → 0 ≤ k →
      k ≤ r → 0 ≤ t → t ≤ t₀ → Cut D a b X → Cut D' a b ((grow N m a b c k).semi t X) := by
  obtain ⟨D₁, h1⟩ := hK m r D t₀
  refine ⟨max D D₁, le_max_left _ _, fun N a b c k t X ha hb hc hcr hk hkr ht htt hX ↦ ?_⟩
  have keep : ∀ {Z : Front → ℝ}, Rising D Z → Rising D₁ ((grow N m a b c k).semi t Z) := fun hZ ↦
    (h1 N a b (1 + c) c k t _ _ ha hb (by linarith) hcr hc (by linarith) hk hkr ht htt hZ hZ).1
  have hu := hX.inUnit
  rcases hX with ⟨h2, hX⟩ | ⟨h2, hX⟩
  · exact Or.inl ⟨h2, (keep hX).weaken (le_max_right _ _)⟩
  · have h3 := keep hX
    have e : (grow N m a b c k).semi t (fun g ↦ 1 - X g) =
        fun h ↦ 1 - (grow N m a b c k).semi t X h := funext fun h ↦ (one_sub_semi hu t h).symm
    rw [e] at h3
    exact Or.inr ⟨h2, h3.weaken (le_max_right _ _)⟩

end Cut

/-! ### Sums over all starts after a rule has acted -/

section Sums

variable {N m : ℕ} {a b c k t : ℝ}

/-- A rule multiplies the weights. -/
theorem tsum_semi (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 ≤ t)
    {H : Front → ℝ} (hH : Summable fun h ↦ boxWeight N a b h * |H h|) :
    (Summable fun h ↦ boxWeight N a b h * |(grow N m a b c k).semi t H h|) ∧
      ∑' h, boxWeight N a b h * (grow N m a b c k).semi t H h =
        Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * H h := by
  obtain ⟨h1, h2⟩ := hA N m a b (1 + c) c k t 1 (fun _ ↦ 1) H hN (add_nonneg zero_le_one hc) hc hk
    ht (fun _ ↦ by simp) hH
  refine ⟨h1, ?_⟩
  have e : (1 + c - c) * cornerRate a b * t = cornerRate a b * t := by ring
  rw [e] at h2
  simpa only [Rings.semi_const, one_mul] using h2

/-- The case of a function that is not negative. -/
theorem hasSum_semi_of_nonneg (hA : AdjointRule) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (ht : 0 ≤ t) {H : Front → ℝ} (h0 : ∀ h, 0 ≤ H h ∧ H h ≤ 1)
    (hH : Summable fun h ↦ boxWeight N a b h * H h) :
    HasSum (fun h ↦ boxWeight N a b h * (grow N m a b c k).semi t H h)
      (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * H h) := by
  have hR : (grow N m a b c k).Nonneg := boxRule_nonneg (add_nonneg zero_le_one hc) hc hk
  obtain ⟨h1, h2⟩ := tsum_semi (m := m) (k := k) hA hN hc hk ht
    (hH.congr fun h ↦ by rw [abs_of_nonneg (h0 h).1])
  rw [← h2]
  exact (h1.congr fun h ↦ by rw [abs_of_nonneg (Rings.semi_mem hR ht h0 h).1]).hasSum

end Sums

/-! ### One interval of time -/

/-- **The squeeze start by start**, from its two halves for one interval of time. -/
theorem startByStart_of (hK : KeepsRising) (hC : Converges) (hA : AdjointRule) (hF : Falls)
    (hL : LowerSqueeze) : StartByStart := by
  intro m c k ε hc hk hε
  obtain ⟨c', hc', h1⟩ := hL m c k (ε / 2) hc hk (half_pos hε)
  have hcc : c ≤ c' := (le_max_left _ _).trans hc'
  have hc0 : 0 ≤ c' := hc.trans hcc
  have hm0 : 0 ≤ max c 1 := hc.trans (le_max_left _ _)
  refine ⟨c', hcc, fun t₀ D η hη ↦ ?_⟩
  obtain ⟨D₁, hD₁⟩ := hK m (1 + c' + k) D t₀
  obtain ⟨N₁, h2⟩ := h1 t₀ (2 * |max D D₁|) η hη
  refine ⟨max N₁ 1, fun N hN a b t M χ G ha hb ht htt hM hχ hG hmass ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ha1 : |a| ≤ 1 := ha.trans (by norm_num)
  have hb1 : |b| ≤ 1 := hb.trans (by norm_num)
  have hab : |a - b| ≤ 1 / 2 := by
    have h3 := abs_le.1 ha
    have h4 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  have hw : ∀ h, 0 ≤ boxWeight N a b h := Corner.boxWeight_nonneg N a b
  have uχ : Corner.InUnit χ := hχ.inUnit
  -- the case of an increasing function `G`
  have core : ∀ G : Front → ℝ, Rising D G →
      boxMass N a b (side a b G) ≤ ENNReal.ofReal M →
      ∑' h, boxWeight N a b h * (χ h *
          ((grow N m a b c 0).semi t G h - (grow N m a b c k).semi t G h) ^ 2) ≤
        ∑' h, boxWeight N a b h * (χ h *
          |(grow N m a b c 0).semi t G h - (grow N m a b c' 0).semi t G h|) +
        ε * (Real.exp (cornerRate a b * t) * M) + η := by
    intro G hG hside
    have hV : ∀ γ κ, 0 ≤ γ → γ ≤ c' → 0 ≤ κ → κ ≤ k →
        Rising (max D D₁) ((grow N m a b γ κ).semi t G) := fun γ κ h3 h4 h5 h6 ↦
      ((hD₁ N a b (1 + γ) γ κ t G G ha1 hb1 (by linarith) (by linarith) h3 (by linarith) h5
        (by linarith) ht0 htt hG hG).1).weaken (le_max_right _ _)
    have hJ : ∀ (γ κ : ℝ) (X : Front → ℝ), boxJ N a b (grow N m a b γ κ) [(X, t)] G =
        ∑' h, boxWeight N a b h * (X h * (grow N m a b γ κ).semi t G h - isUp h) :=
      fun _ _ _ ↦ rfl
    -- the three means
    obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (grow N m a b c k).semi t G := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (grow N m a b c 0).semi t G := ⟨_, rfl⟩
    obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ', Ψ' = (grow N m a b c' 0).semi t G := ⟨_, rfl⟩
    rw [← hΦ, ← hΨ, ← hΨ']
    have gΦ : Rising (max D D₁) Φ := by
      rw [hΦ]
      exact hV c k hc hcc hk le_rfl
    have gΨ : Rising (max D D₁) Ψ := by
      rw [hΨ]
      exact hV c 0 hc hcc le_rfl hk
    have gΨ' : Rising (max D D₁) Ψ' := by
      rw [hΨ']
      exact hV c' 0 hc0 le_rfl le_rfl hk
    have uG : Corner.InUnit G := fun h ↦ ⟨hG.nonneg h, hG.le_one h⟩
    have uΨ : Corner.InUnit Ψ := fun h ↦ ⟨gΨ.nonneg h, gΨ.le_one h⟩
    have uΨ' : Corner.InUnit Ψ' := fun h ↦ ⟨gΨ'.nonneg h, gΨ'.le_one h⟩
    -- the functions in the start
    obtain ⟨E, hE⟩ : ∃ E : (Front → ℝ) → Front → ℝ, ∀ X h,
        E X h = if b < a then χ h * X h else 1 - χ h * (1 - X h) :=
      ⟨fun X h ↦ if b < a then χ h * X h else 1 - χ h * (1 - X h), fun _ _ ↦ rfl⟩
    have rE : ∀ X : Front → ℝ, Rising (max D D₁) X → Rising (2 * |max D D₁|) (E X) := by
      intro X hX
      rcases hχ with ⟨i, j⟩ | ⟨i, j⟩
      · have e : E X = fun h ↦ χ h * X h := funext fun h ↦ by rw [hE, if_pos i]
        rw [e]
        exact (j.weaken (le_max_left _ _)).mul hX
      · have e : E X = fun h ↦ 1 - (1 - (1 - χ h)) * (1 - X h) := funext fun h ↦ by
          rw [hE, if_neg (lt_asymm i)]
          ring
        rw [e]
        exact (j.weaken (le_max_left _ _)).union hX
    have dE : ∀ h, E Ψ h - E Φ h = χ h * (Ψ h - Φ h) := by
      intro h
      rw [hE, hE]
      split_ifs <;> ring
    have big : max D D₁ ≤ 2 * |max D D₁| := by
      linarith [le_abs_self (max D D₁), abs_nonneg (max D D₁)]
    have uE : Corner.InUnit (E Ψ) := fun h ↦ ⟨(rE Ψ gΨ).nonneg h, (rE Ψ gΨ).le_one h⟩
    -- all sums converge
    have hs : ∀ {X Y : Front → ℝ}, Rising (2 * |max D D₁|) X → Rising (2 * |max D D₁|) Y →
        Summable fun h ↦ boxWeight N a b h * (X h * Y h - isUp h) := fun {X Y} hX hY ↦
      Summable.of_norm ((hC N a b _ _ hab (hX.mul hY)).congr fun h ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw h)])
    have hd : Summable fun h ↦ boxWeight N a b h * (χ h * |Ψ h - Ψ' h|) :=
      Summable.of_nonneg_of_le
        (fun h ↦ mul_nonneg (hw h) (mul_nonneg (uχ h).1 (abs_nonneg _)))
        (fun h ↦ mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (uχ h).2) (hw h))
        (summable_abs_sub hC hab gΨ gΨ')
    have e : (fun h ↦ boxWeight N a b h * (χ h * (Ψ h - Φ h) ^ 2)) = fun h ↦
        boxWeight N a b h * (E Ψ h * Ψ h - isUp h) - boxWeight N a b h * (E Ψ h * Φ h - isUp h) -
          boxWeight N a b h * (E Φ h * Ψ h - isUp h) +
          boxWeight N a b h * (E Φ h * Φ h - isUp h) :=
      funext fun h ↦ by linear_combination -(boxWeight N a b h * (Ψ h - Φ h)) * dE h
    have hq : HasSum (fun h ↦
        boxWeight N a b h * (E Ψ h * Ψ h - isUp h) - boxWeight N a b h * (E Ψ h * Φ h - isUp h) -
          boxWeight N a b h * (E Φ h * Ψ h - isUp h) +
          boxWeight N a b h * (E Φ h * Φ h - isUp h))
        (∑' h, boxWeight N a b h * (E Ψ h * Ψ h - isUp h) -
          ∑' h, boxWeight N a b h * (E Ψ h * Φ h - isUp h) -
          ∑' h, boxWeight N a b h * (E Φ h * Ψ h - isUp h) +
          ∑' h, boxWeight N a b h * (E Φ h * Φ h - isUp h)) :=
      (((hs (rE Ψ gΨ) (gΨ.weaken big)).hasSum.sub (hs (rE Ψ gΨ) (gΦ.weaken big)).hasSum).sub
        (hs (rE Φ gΦ) (gΨ.weaken big)).hasSum).add (hs (rE Φ gΦ) (gΦ.weaken big)).hasSum
    rw [← e] at hq
    -- the two halves of the squeeze
    have upper : ∑' h, boxWeight N a b h * (E Φ h * Φ h - isUp h) ≤
        ∑' h, boxWeight N a b h * (E Φ h * Ψ h - isUp h) := by
      have h3 := hF N m a b c 0 c k t (2 * |max D D₁|) (E Φ) G hN0 ha1 hb1 hab hc le_rfl le_rfl hk
        ht0 (rE Φ gΦ) (hG.weaken ((le_max_left _ _).trans big))
      rwa [hJ, hJ, ← hΦ, ← hΨ] at h3
    obtain ⟨U, hU⟩ : ∃ U, U = (growBack N m a b (max c 1) k).semi t (E Ψ) := ⟨_, rfl⟩
    have uU : Corner.InUnit U := by
      rw [hU]
      exact uE.semi (boxRule_nonneg hm0 (add_nonneg zero_le_one hm0) hk) ht0
    have lower : ∑' h, boxWeight N a b h * (E Ψ h * Ψ' h - isUp h) -
          ε / 2 * (∑' h, boxWeight N a b h * (Ψ' h * (1 - Ψ' h)) +
            Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (U h * (1 - U h))) - η ≤
        ∑' h, boxWeight N a b h * (E Ψ h * Φ h - isUp h) := by
      rw [hU, hΨ', hΦ]
      exact h2 N hN1 a b t (E Ψ) G ha hb ht htt (rE Ψ gΨ)
        (hG.weaken ((le_max_left _ _).trans big))
    -- what the two variances cost
    have pos : 0 ≤ Real.exp (cornerRate a b * (0 + t)) * M := mul_nonneg (Real.exp_pos _).le hM
    have cG : Corner.cost N a b (0 + t) G ≤
        ENNReal.ofReal (Real.exp (cornerRate a b * (0 + t)) * M) := by
      rw [Corner.cost, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' le_rfl hside
    have cΨ : Corner.cost N a b 0 Ψ ≤ Corner.cost N a b (0 + t) G := by
      rw [hΨ]
      exact Corner.cost_semi_le hA hN0 hc le_rfl ht0 0 uG
    have cΨ' : Corner.cost N a b 0 Ψ' ≤ Corner.cost N a b (0 + t) G := by
      rw [hΨ']
      exact Corner.cost_semi_le hA hN0 hc0 le_rfl ht0 0 uG
    have cE : Corner.cost N a b 0 (E Ψ) ≤ Corner.cost N a b 0 Ψ := by
      refine mul_le_mul' le_rfl (Corner.boxMass_mono fun h ↦ ?_)
      by_cases i : b < a
      · have e1 : side a b (E Ψ) h = E Ψ h := if_pos i
        have e2 : side a b Ψ h = Ψ h := if_pos i
        rw [e1, e2, hE, if_pos i]
        exact mul_le_of_le_one_left (uΨ h).1 (uχ h).2
      · have e1 : side a b (E Ψ) h = 1 - E Ψ h := if_neg i
        have e2 : side a b Ψ h = 1 - Ψ h := if_neg i
        rw [e1, e2, hE, if_neg i, sub_sub_cancel]
        exact mul_le_of_le_one_left (sub_nonneg.2 (uΨ h).2) (uχ h).2
    have cU : Corner.cost N a b (0 + t) U ≤ Corner.cost N a b 0 (E Ψ) := by
      rw [hU]
      exact Corner.cost_back_le hA hN0 hm0 hk ht0 0 uE
    have hV1 := mul_tsum_le_of_mass (Real.exp_pos _) pos
      (fun h ↦ mul_nonneg (uΨ' h).1 (sub_nonneg.2 (uΨ' h).2))
      ((Corner.variance_le_cost N a b 0 uΨ').trans (cΨ'.trans cG))
    have hU1 := mul_tsum_le_of_mass (Real.exp_pos _) pos
      (fun h ↦ mul_nonneg (uU h).1 (sub_nonneg.2 (uU h).2))
      ((Corner.variance_le_cost N a b (0 + t) uU).trans (cU.trans (cE.trans (cΨ.trans cG))))
    rw [mul_zero, Real.exp_zero, one_mul, zero_add] at hV1
    rw [zero_add] at hU1
    have cost := mul_le_mul_of_nonneg_left (add_le_add hV1 hU1) (half_pos hε).le
    -- the exclusion process with the larger asymmetry in the place of the rule
    have dist : ∑' h, boxWeight N a b h * (E Ψ h * Ψ h - isUp h) -
          ∑' h, boxWeight N a b h * (E Ψ h * Ψ' h - isUp h) ≤
        ∑' h, boxWeight N a b h * (χ h * |Ψ h - Ψ' h|) := by
      have h3 := (hs (rE Ψ gΨ) (gΨ.weaken big)).hasSum.sub
        (hs (rE Ψ gΨ) (gΨ'.weaken big)).hasSum
      by_cases i : b < a
      · refine hasSum_le (fun h ↦ ?_) h3 hd.hasSum
        have h4 : χ h * Ψ h * (Ψ h - Ψ' h) ≤ χ h * |Ψ h - Ψ' h| :=
          calc χ h * Ψ h * (Ψ h - Ψ' h) ≤ χ h * Ψ h * |Ψ h - Ψ' h| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (uχ h).1 (uΨ h).1)
            _ ≤ χ h * |Ψ h - Ψ' h| := mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (uχ h).1 (uΨ h).2) (abs_nonneg _)
        calc boxWeight N a b h * (E Ψ h * Ψ h - isUp h) -
              boxWeight N a b h * (E Ψ h * Ψ' h - isUp h)
            = boxWeight N a b h * (χ h * Ψ h * (Ψ h - Ψ' h)) := by
              rw [hE, if_pos i]
              ring
          _ ≤ boxWeight N a b h * (χ h * |Ψ h - Ψ' h|) := mul_le_mul_of_nonneg_left h4 (hw h)
      · -- here the two processes have the same mean over all starts
        have e1 : side a b G = fun h ↦ 1 - G h := funext fun h ↦ if_neg i
        have h5 : Summable fun h ↦ boxWeight N a b h * (1 - G h) := by
          rw [e1] at hside
          exact Corner.summable_of_mass
            (fun h ↦ mul_nonneg (hw h) (sub_nonneg.2 (uG h).2))
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hside)
        have h6 : ∀ γ, 0 ≤ γ → HasSum
            (fun h ↦ boxWeight N a b h * (1 - (grow N m a b γ 0).semi t G h))
            (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (1 - G h)) := by
          intro γ hγ
          have h7 := hasSum_semi_of_nonneg (m := m) (k := 0) hA hN0 hγ le_rfl ht0
            (H := fun h ↦ 1 - G h)
            (fun h ↦ ⟨sub_nonneg.2 (uG h).2, sub_le_self 1 (uG h).1⟩) h5
          have e2 : (fun h ↦ boxWeight N a b h * (1 - (grow N m a b γ 0).semi t G h)) =
              fun h ↦ boxWeight N a b h * (grow N m a b γ 0).semi t (fun g ↦ 1 - G g) h :=
            funext fun h ↦ by rw [one_sub_semi uG]
          rw [e2]
          exact h7
        have h8 := (h6 c' hc0).sub (h6 c hc)
        rw [← hΨ, ← hΨ', sub_self] at h8
        have h9 := h3.sub h8
        rw [sub_zero] at h9
        refine hasSum_le (fun h ↦ ?_) h9 hd.hasSum
        have h4 : χ h * (1 - Ψ h) * (Ψ' h - Ψ h) ≤ χ h * |Ψ h - Ψ' h| :=
          calc χ h * (1 - Ψ h) * (Ψ' h - Ψ h) ≤ χ h * (1 - Ψ h) * |Ψ h - Ψ' h| := by
                rw [abs_sub_comm]
                exact mul_le_mul_of_nonneg_left (le_abs_self _)
                  (mul_nonneg (uχ h).1 (sub_nonneg.2 (uΨ h).2))
            _ ≤ χ h * |Ψ h - Ψ' h| := mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (uχ h).1 (sub_le_self 1 (uΨ h).1)) (abs_nonneg _)
        calc boxWeight N a b h * (E Ψ h * Ψ h - isUp h) -
              boxWeight N a b h * (E Ψ h * Ψ' h - isUp h) -
              (boxWeight N a b h * (1 - Ψ' h) - boxWeight N a b h * (1 - Ψ h))
            = boxWeight N a b h * (χ h * (1 - Ψ h) * (Ψ' h - Ψ h)) := by
              rw [hE, if_neg i]
              ring
          _ ≤ boxWeight N a b h * (χ h * |Ψ h - Ψ' h|) := mul_le_mul_of_nonneg_left h4 (hw h)
    rw [hq.tsum_eq]
    linarith
  -- both cases
  have uG : Corner.InUnit G := hG.inUnit
  rcases hG with ⟨i, hG⟩ | ⟨i, hG⟩
  · have e : side a b G = G := funext fun h ↦ if_pos i
    exact core G hG (by rw [e]; exact hmass)
  · have e : side a b (fun h ↦ 1 - G h) = G := funext fun h ↦
      (if_neg (lt_asymm i)).trans (sub_sub_cancel 1 (G h))
    have h3 := core (fun h ↦ 1 - G h) hG (by rw [e]; exact hmass)
    have e1 : ∀ γ κ h, (grow N m a b γ κ).semi t (fun g ↦ 1 - G g) h =
        1 - (grow N m a b γ κ).semi t G h := fun γ κ h ↦ (one_sub_semi uG t h).symm
    have l1 : ∑' h, boxWeight N a b h * (χ h *
          ((grow N m a b c 0).semi t G h - (grow N m a b c k).semi t G h) ^ 2) =
        ∑' h, boxWeight N a b h * (χ h * ((grow N m a b c 0).semi t (fun g ↦ 1 - G g) h -
          (grow N m a b c k).semi t (fun g ↦ 1 - G g) h) ^ 2) :=
      tsum_congr fun h ↦ by
        rw [e1 c 0, e1 c k]
        ring
    have l2 : ∑' h, boxWeight N a b h * (χ h *
          |(grow N m a b c 0).semi t G h - (grow N m a b c' 0).semi t G h|) =
        ∑' h, boxWeight N a b h * (χ h * |(grow N m a b c 0).semi t (fun g ↦ 1 - G g) h -
          (grow N m a b c' 0).semi t (fun g ↦ 1 - G g) h|) :=
      tsum_congr fun h ↦ by
        rw [e1 c 0, e1 c' 0, sub_sub_sub_cancel_left, abs_sub_comm]
    rw [l1, l2]
    exact h3

end FiniteRangeExclusion.Growth
