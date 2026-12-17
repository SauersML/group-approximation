import Mathlib
import GroupApproximation.Growth.Corner.Ends
import GroupApproximation.Growth.Rings.Rising

/-!
# The squeeze start by start

Let `Φ`, `Ψ` and `Ψ'` be the means of an increasing function `G` at the time `t`, as functions of
the start: for the rule with window moves, for the exclusion process with the same asymmetry, and
for one with a larger asymmetry.  They are increasing themselves, so the squeeze applies with these
functions in the start.

* The upper half, with `Φ` in the start, says `∫ Φ * (Ψ - Φ) ≥ 0`.
* The lower half, with `Ψ` in the start, says `∫ Ψ * (Ψ' - Φ) ≤` error.

Hence `∫ (Ψ - Φ) ^ 2 ≤ ∫ Ψ * (Ψ - Φ) ≤ ∫ |Ψ - Ψ'| +` error.  The error is a small multiple of two
variances, and each of them is at most the integral of `G`, or of `1 - G`, on its finite side. -/

set_option autoImplicit false

open scoped ENNReal

namespace GroupApproximation.Growth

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
  obtain ⟨N₁, h2⟩ := h1 t₀ (max D D₁) η hη
  refine ⟨max N₁ 1, fun N hN a b t M G ha hb ht htt hM hG hside ↦ ?_⟩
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
  -- the three means and the backward function
  have hV : ∀ γ κ, 0 ≤ γ → γ ≤ c' → 0 ≤ κ → κ ≤ k →
      Rising D₁ ((grow N m a b γ κ).semi t G) := fun γ κ h3 h4 h5 h6 ↦
    (hD₁ N a b (1 + γ) γ κ t G G ha1 hb1 (by linarith) (by linarith) h3 (by linarith) h5
      (by linarith) ht0 htt hG hG).1
  have hJ : ∀ (γ κ : ℝ) (X : Front → ℝ), boxJ N a b (grow N m a b γ κ) [(X, t)] G =
      ∑' h, boxWeight N a b h * (X h * (grow N m a b γ κ).semi t G h - isUp h) :=
    fun _ _ _ ↦ rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (grow N m a b c k).semi t G := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (grow N m a b c 0).semi t G := ⟨_, rfl⟩
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ', Ψ' = (grow N m a b c' 0).semi t G := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (growBack N m a b (max c 1) k).semi t Ψ := ⟨_, rfl⟩
  change (Summable fun h ↦ boxWeight N a b h * ((grow N m a b c 0).semi t G h -
      (grow N m a b c k).semi t G h) ^ 2) ∧
    (Summable fun h ↦ boxWeight N a b h * |(grow N m a b c 0).semi t G h -
      (grow N m a b c' 0).semi t G h|) ∧
    ∑' h, boxWeight N a b h * ((grow N m a b c 0).semi t G h -
        (grow N m a b c k).semi t G h) ^ 2 ≤
      ∑' h, boxWeight N a b h * |(grow N m a b c 0).semi t G h -
        (grow N m a b c' 0).semi t G h| + ε * (Real.exp (cornerRate a b * t) * M) + η
  rw [← hΦ, ← hΨ, ← hΨ']
  have gG : Rising (max D D₁) G := hG.weaken (le_max_left _ _)
  have gΦ : Rising (max D D₁) Φ := by
    rw [hΦ]
    exact (hV c k hc hcc hk le_rfl).weaken (le_max_right _ _)
  have gΨ : Rising (max D D₁) Ψ := by
    rw [hΨ]
    exact (hV c 0 hc hcc le_rfl hk).weaken (le_max_right _ _)
  have gΨ' : Rising (max D D₁) Ψ' := by
    rw [hΨ']
    exact (hV c' 0 hc0 le_rfl le_rfl hk).weaken (le_max_right _ _)
  have uG : Corner.InUnit G := fun h ↦ ⟨hG.nonneg h, hG.le_one h⟩
  have uΨ : Corner.InUnit Ψ := fun h ↦ ⟨gΨ.nonneg h, gΨ.le_one h⟩
  have uΨ' : Corner.InUnit Ψ' := fun h ↦ ⟨gΨ'.nonneg h, gΨ'.le_one h⟩
  have uU : Corner.InUnit U := by
    rw [hU]
    exact uΨ.semi (boxRule_nonneg hm0 (add_nonneg zero_le_one hm0) hk) ht0
  -- all sums converge
  have hs : ∀ {X Y : Front → ℝ}, Rising (max D D₁) X → Rising (max D D₁) Y →
      Summable fun h ↦ boxWeight N a b h * (X h * Y h - isUp h) := fun {X Y} hX hY ↦
    Summable.of_norm ((hC N a b _ _ hab (hX.mul hY)).congr fun h ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw h)])
  have hd : ∀ {X Y : Front → ℝ}, Rising (max D D₁) X → Rising (max D D₁) Y →
      Summable fun h ↦ boxWeight N a b h * |X h - Y h| := fun hX hY ↦
    summable_abs_sub hC hab hX hY
  have e : (fun h ↦ boxWeight N a b h * (Ψ h - Φ h) ^ 2) = fun h ↦
      boxWeight N a b h * (Ψ h * Ψ h - isUp h) - boxWeight N a b h * (Ψ h * Φ h - isUp h) -
        boxWeight N a b h * (Φ h * Ψ h - isUp h) + boxWeight N a b h * (Φ h * Φ h - isUp h) :=
    funext fun h ↦ by ring
  have hq : HasSum (fun h ↦
      boxWeight N a b h * (Ψ h * Ψ h - isUp h) - boxWeight N a b h * (Ψ h * Φ h - isUp h) -
        boxWeight N a b h * (Φ h * Ψ h - isUp h) + boxWeight N a b h * (Φ h * Φ h - isUp h))
      (∑' h, boxWeight N a b h * (Ψ h * Ψ h - isUp h) -
        ∑' h, boxWeight N a b h * (Ψ h * Φ h - isUp h) -
        ∑' h, boxWeight N a b h * (Φ h * Ψ h - isUp h) +
        ∑' h, boxWeight N a b h * (Φ h * Φ h - isUp h)) :=
    (((hs gΨ gΨ).hasSum.sub (hs gΨ gΦ).hasSum).sub (hs gΦ gΨ).hasSum).add (hs gΦ gΦ).hasSum
  rw [← e] at hq
  refine ⟨hq.summable, hd gΨ gΨ', ?_⟩
  -- the two halves of the squeeze
  have upper : ∑' h, boxWeight N a b h * (Φ h * Φ h - isUp h) ≤
      ∑' h, boxWeight N a b h * (Φ h * Ψ h - isUp h) := by
    have h3 := hF N m a b c 0 c k t (max D D₁) Φ G hN0 ha1 hb1 hab hc le_rfl le_rfl hk ht0 gΦ gG
    rwa [hJ, hJ, ← hΦ, ← hΨ] at h3
  have lower : ∑' h, boxWeight N a b h * (Ψ h * Ψ' h - isUp h) -
        ε / 2 * (∑' h, boxWeight N a b h * (Ψ' h * (1 - Ψ' h)) +
          Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (U h * (1 - U h))) - η ≤
      ∑' h, boxWeight N a b h * (Ψ h * Φ h - isUp h) := by
    rw [hU, hΨ', hΦ]
    exact h2 N hN1 a b t Ψ G ha hb ht htt gΨ gG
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
  have cU : Corner.cost N a b (0 + t) U ≤ Corner.cost N a b 0 Ψ := by
    rw [hU]
    exact Corner.cost_back_le hA hN0 hm0 hk ht0 0 uΨ
  have hV1 := mul_tsum_le_of_mass (Real.exp_pos _) pos
    (fun h ↦ mul_nonneg (uΨ' h).1 (sub_nonneg.2 (uΨ' h).2))
    ((Corner.variance_le_cost N a b 0 uΨ').trans (cΨ'.trans cG))
  have hU1 := mul_tsum_le_of_mass (Real.exp_pos _) pos
    (fun h ↦ mul_nonneg (uU h).1 (sub_nonneg.2 (uU h).2))
    ((Corner.variance_le_cost N a b (0 + t) uU).trans (cU.trans (cΨ.trans cG)))
  rw [mul_zero, Real.exp_zero, one_mul, zero_add] at hV1
  rw [zero_add] at hU1
  have cost := mul_le_mul_of_nonneg_left (add_le_add hV1 hU1) (half_pos hε).le
  -- the exclusion process with the larger asymmetry in the place of the rule
  have dist : ∑' h, boxWeight N a b h * (Ψ h * Ψ h - isUp h) -
        ∑' h, boxWeight N a b h * (Ψ h * Ψ' h - isUp h) ≤
      ∑' h, boxWeight N a b h * |Ψ h - Ψ' h| := by
    rw [← (hs gΨ gΨ).tsum_sub (hs gΨ gΨ')]
    refine Summable.tsum_le_tsum (fun h ↦ ?_) ((hs gΨ gΨ).sub (hs gΨ gΨ')) (hd gΨ gΨ')
    have h3 : Ψ h * (Ψ h - Ψ' h) ≤ |Ψ h - Ψ' h| :=
      calc Ψ h * (Ψ h - Ψ' h) ≤ Ψ h * |Ψ h - Ψ' h| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (uΨ h).1
        _ ≤ |Ψ h - Ψ' h| := mul_le_of_le_one_left (abs_nonneg _) (uΨ h).2
    calc boxWeight N a b h * (Ψ h * Ψ h - isUp h) - boxWeight N a b h * (Ψ h * Ψ' h - isUp h)
        = boxWeight N a b h * (Ψ h * (Ψ h - Ψ' h)) := by ring
      _ ≤ boxWeight N a b h * |Ψ h - Ψ' h| := mul_le_mul_of_nonneg_left h3 (hw h)
  rw [hq.tsum_eq]
  linarith

end GroupApproximation.Growth
