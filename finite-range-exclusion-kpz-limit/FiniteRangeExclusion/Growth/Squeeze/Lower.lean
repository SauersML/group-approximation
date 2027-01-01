/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Rings.Semigroup
public import FiniteRangeExclusion.Growth.Squeeze.Integral

/-!
# The lower half of the squeeze

Let `R₁` be the rule with asymmetry `d ≥ 1` and window moves at rate `k`, and `R₀` the exclusion
process with asymmetry `d + 2 * k * C`.  By the interpolation between the two rules the difference
of their `J` is the integral over `s ∈ [0, t]` of `k * (windowForm - C * flipForm)`, for the
backward function `U` of `R₁` at the time `t - s` and the forward function `V` of `R₀` at the time
`s`.  The local comparison bounds the integrand by a small multiple of two energies.  One of the two
functions must have been moved for a short time.

* For `s ≥ δ₀` this is `V`.
* For `s ≤ δ₀` it is `U`, since then `t - s ≥ 1 / 2`; here `windowForm` is used as a symmetric form.

So each energy occurs at most twice (`integral_le_energies`), and it is at most twice the variance
at the end of the interval (`EnergyBound`).

* `squeeze_step`: the inequality for `d ≥ 1`.
* `lowerSqueeze_of`: the statement `LowerSqueeze`.  For a small asymmetry `c` the rule is first
  compared with the one with asymmetry `max c 1`, and this costs nothing (`Falls`). -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace FiniteRangeExclusion.Growth.Squeeze

theorem flipForm_comm (N : ℕ) (a b : ℝ) (F G : Front → ℝ) :
    flipForm N a b F G = flipForm N a b G F := by
  unfold flipForm
  refine Finset.sum_congr rfl fun y _ ↦ tsum_congr fun h ↦ ?_
  rw [mul_comm (flipDiff y F h)]

theorem weight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  have h1 := Real.cosh_pos a
  have h2 := Real.cosh_pos b
  unfold boxWeight
  split_ifs
  · positivity
  · exact le_rfl

theorem enlarge {D D' : ℝ} {F : Front → ℝ} (h : Rising D F) (hD : D ≤ D') : Rising D' F :=
  ⟨h.mono, h.nonneg, h.le_one,
    fun g ↦ (h.low g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le),
    fun g ↦ (h.high g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)⟩

theorem abs_cornerRate_le (a b : ℝ) : |cornerRate a b| ≤ 1 := by
  have h1 := abs_lt.1 (Real.abs_tanh_lt_one a)
  have h2 := abs_lt.1 (Real.abs_tanh_lt_one b)
  unfold cornerRate
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Half a unit in the exponent is less than a factor `2`. -/
theorem exp_le_two_mul {x y : ℝ} (h : x ≤ y + 1 / 2) : Real.exp x ≤ 2 * Real.exp y := by
  have h1 : 0 ≤ Real.exp (-(1 / 2)) - (-(1 / 2) + 1) := sub_nonneg.2 (Real.add_one_le_exp _)
  have h2 : Real.exp (y + 1 / 2) * Real.exp (-(1 / 2)) = Real.exp y := by
    rw [← Real.exp_add, add_neg_cancel_right]
  have h3 := Real.exp_le_exp.2 h
  have h4 := mul_nonneg (Real.exp_pos (y + 1 / 2)).le h1
  linarith

/-- The bound for the integrand at one time: `w` stands for `windowForm - C * flipForm`, and `p` and
`q` for the two energies. -/
theorem integrand_le {k ε e X Y E p q w : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε) (he : 0 ≤ e) (hX : 0 ≤ X)
    (hXY : X ≤ 2 * Y) (hXE : X ≤ E) (hq : 0 ≤ q) (hw : w ≤ ε * (p + q) + e) :
    X * (k * w) ≤ k * ε * (X * p + 2 * (Y * q)) + k * E * e := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hk) hX
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXY hq) (mul_nonneg hk hε)
  have h3 := mul_le_mul_of_nonneg_left hXE (mul_nonneg hk he)
  linarith

/-- **The lower half of the squeeze** for a rule with asymmetry `d ≥ 1`. -/
theorem squeeze_step (hK : KeepsRising) (hC : Converges) (hI : Interpolation) (hP : FormsNonneg)
    (hE : EnergyBound) (hM : Comparison) (m : ℕ) {d k ε : ℝ} (hd : 1 ≤ d) (hk : 0 ≤ k)
    (hε : 0 < ε) : ∃ c' : ℝ, d ≤ c' ∧ ∀ t₀ D η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (a b t : ℝ) (F G : Front → ℝ), |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 1 ≤ t → t ≤ t₀ →
      Rising D F → Rising D G →
      boxJ N a b (grow N m a b c' 0) [(F, t)] G -
          ε * (∑' h, boxWeight N a b h * ((grow N m a b c' 0).semi t G h *
              (1 - (grow N m a b c' 0).semi t G h)) +
            Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h *
              ((growBack N m a b d k).semi t F h * (1 - (growBack N m a b d k).semi t F h))) - η ≤
        boxJ N a b (grow N m a b d k) [(F, t)] G := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  -- the constant of the comparison, and the asymmetry of the exclusion process
  have hk6 : 0 < 6 * k + 1 := by linarith
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (6 * k + 1) := ⟨_, rfl⟩
  have he1 : 0 < ε₁ := by
    rw [hε₁]
    exact div_pos hε hk6
  have h6 : 6 * (k * ε₁) ≤ ε := by
    have h : ε₁ * (6 * k + 1) = ε := by
      rw [hε₁]
      exact div_mul_cancel₀ ε hk6.ne'
    linarith
  obtain ⟨C, hC0, hcomp⟩ := hM m 1 k ε₁ one_pos hk he1
  obtain ⟨c', hc'⟩ : ∃ c', c' = d + 2 * (k * C) := ⟨_, rfl⟩
  have hkC := mul_nonneg hk hC0
  have hdc : d ≤ c' := by linarith
  have hc0 : 0 ≤ c' := hd0.trans hdc
  obtain ⟨δ₀, hδ₀, hδ₀', hcomp₀⟩ := hcomp (1 + c') c' (by linarith) (hd.trans hdc)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨δ₁, hδ₁, hδ₁', hcomp₁⟩ := hcomp d (1 + d) hd (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨c', hdc, fun t₀ D η hη ↦ ?_⟩
  obtain ⟨D₁, hD₁⟩ := hK m (1 + c' + k) D t₀
  obtain ⟨D₂, hD₂⟩ := hK m (1 + c' + k) (max D D₁) t₀
  -- the error of the comparison
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp |t₀| := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hEdef]
    exact Real.exp_pos _
  have hkE : 0 ≤ k * E := mul_nonneg hk hE0.le
  have hkEt : 0 < k * E * |t₀| + 1 := by linarith [mul_nonneg hkE (abs_nonneg t₀)]
  obtain ⟨e, hedef⟩ : ∃ e, e = η / (k * E * |t₀| + 1) := ⟨_, rfl⟩
  have he : 0 < e := by
    rw [hedef]
    exact div_pos hη hkEt
  have hee : e * (k * E * |t₀| + 1) = η := by
    rw [hedef]
    exact div_mul_cancel₀ η hkEt.ne'
  obtain ⟨N₁, hN₁⟩ := hcomp₀ D₁ e he
  obtain ⟨N₂, hN₂⟩ := hcomp₁ D₁ e he
  refine ⟨max (max N₁ N₂) 1, fun N hN a b t F G ha hb ht htt hF hG ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have htt' : t ≤ |t₀| := htt.trans (le_abs_self t₀)
  have ha1 : |a| ≤ 1 := ha.trans (by norm_num)
  have hb1 : |b| ≤ 1 := hb.trans (by norm_num)
  have hab : |a - b| ≤ 1 / 2 := by
    have h3 := abs_le.1 ha
    have h4 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  have hw : ∀ h, 0 ≤ boxWeight N a b h := weight_nonneg N a b
  have hlam := abs_cornerRate_le a b
  have hshift : ∀ δ, 0 ≤ δ → δ ≤ 1 / 2 → |cornerRate a b * δ| ≤ 1 / 2 := by
    intro δ h3 h4
    rw [abs_mul, abs_of_nonneg h3]
    calc |cornerRate a b| * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hlam h3
      _ ≤ 1 / 2 := by rwa [one_mul]
  have hfac : ∀ s, 0 ≤ s → s ≤ t → Real.exp (cornerRate a b * (t - s)) ≤ E := by
    intro s h3 h4
    rw [hEdef]
    refine Real.exp_le_exp.2 ?_
    calc cornerRate a b * (t - s) ≤ 1 * (t - s) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlam) (sub_nonneg.2 h4)
      _ ≤ |t₀| := by linarith
  -- the forward function of the exclusion process, the backward function of the rule
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Front → ℝ, V = fun s ↦ (grow N m a b c' 0).semi s G := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → Front → ℝ, U = fun s ↦ (growBack N m a b d k).semi s F := ⟨_, rfl⟩
  have hVs : ∀ s, V s = (grow N m a b c' 0).semi s G := fun s ↦ congrFun hV s
  have hUs : ∀ s, U s = (growBack N m a b d k).semi s F := fun s ↦ congrFun hU s
  have tG : (grow N m a b c' 0).Tame G := Rings.tame_of_bounded (M := 1) fun h ↦
    abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hG.nonneg h), hG.le_one h⟩
  have tF : (growBack N m a b d k).Tame F := Rings.tame_of_bounded (M := 1) fun h ↦
    abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hF.nonneg h), hF.le_one h⟩
  have rV : ∀ s, 0 ≤ s → s ≤ t → Rising D₁ (V s) := by
    intro s h3 h4
    rw [hVs]
    exact (hD₁ N a b (1 + c') c' 0 s F G ha1 hb1 (by linarith) (by linarith) hc0 (by linarith)
      le_rfl (by linarith) h3 (h4.trans htt) hF hG).1
  have rU : ∀ s, 0 ≤ s → s ≤ t → Rising D₁ (U s) := by
    intro s h3 h4
    rw [hUs]
    exact (hD₁ N a b d (1 + d) k s G F ha1 hb1 hd0 (by linarith) (by linarith) (by linarith)
      hk (by linarith) h3 (h4.trans htt) hG hF).1
  have form : ∀ {B H : Front → ℝ}, Rising D₁ B → Rising D₁ H → 0 ≤ flipForm N a b B H ∧
      windowForm N m a b B H = windowForm N m a b H B := by
    intro B H h3 h4
    obtain ⟨h5, _, h7⟩ := hP N m a b D₁ B H hab h3.mono (fun h ↦ ⟨h3.nonneg h, h3.le_one h⟩) h4
    exact ⟨h5, h7 h3⟩
  -- the interpolation
  obtain ⟨f, hf, h1, h2⟩ := hI N m a b c' 0 d k t D F G hN0 hab hc0 le_rfl hd0 hk ht0 hF.mono
    (fun h ↦ ⟨hF.nonneg h, hF.le_one h⟩) hG
  have h3 : ∀ s ∈ Icc 0 t, f s ≤ Real.exp (cornerRate a b * (t - s)) *
      (k * (windowForm N m a b (U (t - s)) (V s) - C * flipForm N a b (U (t - s)) (V s))) := by
    intro s hs
    have h4 := (h2 s hs).1 hdc
    have h5 : (c' - d) / 2 = k * C := by
      rw [hc']
      ring
    rw [hUs, hVs]
    refine h4.trans (le_of_eq ?_)
    rw [h5]
    ring
  -- the energies
  have i1 : IntervalIntegrable (fun s ↦ flipForm N a b (V s) (V s)) volume 0 t := by
    rw [hV]
    exact (hE N m a b c' 0 t D G hN0 hab hc0 le_rfl ht0 hG).1.1
  have e1 : ∫ s in (0 : ℝ)..t, Real.exp (cornerRate a b * (t - s)) * flipForm N a b (V s) (V s) ≤
      2 * ∑' h, boxWeight N a b h * (V t h * (1 - V t h)) := by
    rw [hV]
    exact (hE N m a b c' 0 t D G hN0 hab hc0 le_rfl ht0 hG).1.2
  have i2 : IntervalIntegrable (fun s ↦ flipForm N a b (U s) (U s)) volume 0 t := by
    rw [hU]
    exact (hE N m a b d k t D F hN0 hab hd0 hk ht0 hF).2.1
  have e2 : ∫ s in (0 : ℝ)..t, Real.exp (cornerRate a b * s) * flipForm N a b (U s) (U s) ≤
      2 * (Real.exp (cornerRate a b * t) * ∑' h, boxWeight N a b h * (U t h * (1 - U t h))) := by
    rw [hU]
    exact (hE N m a b d k t D F hN0 hab hd0 hk ht0 hF).2.2
  have c1 : Continuous fun s : ℝ ↦ Real.exp (cornerRate a b * (t - s)) := by fun_prop
  have c2 : Continuous fun s : ℝ ↦ Real.exp (cornerRate a b * s) := by fun_prop
  have iv : IntervalIntegrable
      (fun s ↦ Real.exp (cornerRate a b * (t - s)) * flipForm N a b (V s) (V s)) volume 0 t :=
    i1.continuousOn_mul c1.continuousOn
  have iu : IntervalIntegrable
      (fun s ↦ Real.exp (cornerRate a b * s) * flipForm N a b (U s) (U s)) volume 0 t :=
    i2.continuousOn_mul c2.continuousOn
  -- for small times the backward function has been moved
  have early : ∀ s ∈ Icc 0 δ₀, f s ≤ k * ε₁ *
      (Real.exp (cornerRate a b * (t - s)) * flipForm N a b (V s) (V s) +
        2 * (Real.exp (cornerRate a b * (t - δ₁ - s)) *
          flipForm N a b (U (t - δ₁ - s)) (U (t - δ₁ - s)))) + k * E * e := by
    intro s hs
    have hs1 : s ≤ t := by linarith [hs.2]
    have hs2 : 0 ≤ t - δ₁ - s := by linarith [hs.2]
    have hs3 : t - δ₁ - s ≤ t := by linarith [hs.1]
    have r1 := rV s hs.1 hs1
    have r2 := rU (t - s) (sub_nonneg.2 hs1) (sub_le_self t hs.1)
    have r3 := rU (t - δ₁ - s) hs2 hs3
    have e3 : U (t - s) = (growBack N m a b d k).semi δ₁ (U (t - δ₁ - s)) := by
      have e4 : t - s = δ₁ + (t - δ₁ - s) := by ring
      rw [hUs, hUs, e4, Rings.semi_add tF]
    have h5 : windowForm N m a b (V s) (U (t - s)) ≤ C * flipForm N a b (V s) (U (t - s)) +
        ε₁ * (flipForm N a b (V s) (V s) +
          flipForm N a b (U (t - δ₁ - s)) (U (t - δ₁ - s))) + e := by
      rw [e3]
      exact hN₂ N hN2 a b k (V s) (U (t - δ₁ - s)) ha hb hk le_rfl r1 r3
    rw [(form r1 r2).2, flipForm_comm N a b (V s) (U (t - s))] at h5
    refine (h3 s ⟨hs.1, hs1⟩).trans (integrand_le hk he1.le he.le (Real.exp_pos _).le
      (exp_le_two_mul ?_) (hfac s hs.1 hs1) (form r3 r3).1 (by linarith))
    have h6 := (abs_le.1 (hshift δ₁ hδ₁.le hδ₁')).2
    have h7 : cornerRate a b * (t - s) =
        cornerRate a b * (t - δ₁ - s) + cornerRate a b * δ₁ := by ring
    linarith
  -- for all other times the forward function has been moved
  have late : ∀ s ∈ Icc δ₀ t, f s ≤ k * ε₁ *
      (Real.exp (cornerRate a b * (t - s)) * flipForm N a b (U (t - s)) (U (t - s)) +
        2 * (Real.exp (cornerRate a b * (t - (s - δ₀))) *
          flipForm N a b (V (s - δ₀)) (V (s - δ₀)))) + k * E * e := by
    intro s hs
    have hs0 : 0 ≤ s := hδ₀.le.trans hs.1
    have hs2 : 0 ≤ s - δ₀ := sub_nonneg.2 hs.1
    have hs3 : s - δ₀ ≤ t := by linarith [hs.2]
    have r2 := rU (t - s) (sub_nonneg.2 hs.2) (sub_le_self t hs0)
    have r3 := rV (s - δ₀) hs2 hs3
    have e3 : V s = (grow N m a b c' 0).semi δ₀ (V (s - δ₀)) := by
      have e4 : (grow N m a b c' 0).semi s G = (grow N m a b c' 0).semi (δ₀ + (s - δ₀)) G := by
        rw [add_sub_cancel]
      rw [hVs, hVs, e4, Rings.semi_add tG]
    have h5 : windowForm N m a b (U (t - s)) (V s) ≤ C * flipForm N a b (U (t - s)) (V s) +
        ε₁ * (flipForm N a b (U (t - s)) (U (t - s)) +
          flipForm N a b (V (s - δ₀)) (V (s - δ₀))) + e := by
      rw [e3]
      exact hN₁ N hN1 a b 0 (U (t - s)) (V (s - δ₀)) ha hb le_rfl hk r2 r3
    refine (h3 s ⟨hs0, hs.2⟩).trans (integrand_le hk he1.le he.le (Real.exp_pos _).le
      (exp_le_two_mul ?_) (hfac s hs0 hs.2) (form r3 r3).1 (by linarith))
    have h6 := (abs_le.1 (hshift δ₀ hδ₀.le hδ₀')).1
    have h7 : cornerRate a b * (t - s) =
        cornerRate a b * (t - (s - δ₀)) - cornerRate a b * δ₀ := by ring
    linarith
  have total := integral_le_energies hf iu iv
    (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (form (rU s hs.1 hs.2) (rU s hs.1 hs.2)).1)
    (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (form (rV s hs.1 hs.2) (rV s hs.1 hs.2)).1)
    (mul_nonneg hk he1.le) zero_le_two hδ₀.le hδ₁.le (by linarith) early late
  -- the variances at the end
  have pV : 0 ≤ ∑' h, boxWeight N a b h * (V t h * (1 - V t h)) := tsum_nonneg fun h ↦
    mul_nonneg (hw h) (mul_nonneg ((rV t ht0 le_rfl).nonneg h)
      (sub_nonneg.2 ((rV t ht0 le_rfl).le_one h)))
  have pU : 0 ≤ Real.exp (cornerRate a b * t) *
      ∑' h, boxWeight N a b h * (U t h * (1 - U t h)) :=
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun h ↦
      mul_nonneg (hw h) (mul_nonneg ((rU t ht0 le_rfl).nonneg h)
        (sub_nonneg.2 ((rU t ht0 le_rfl).le_one h))))
  have q1 := mul_le_mul_of_nonneg_left (add_le_add e2 e1) (mul_nonneg hk he1.le)
  have q2 := mul_le_mul_of_nonneg_right h6 (add_nonneg pV pU)
  have q3 : k * E * e * t ≤ η := by
    have q4 := mul_le_mul_of_nonneg_left htt' (mul_nonneg hkE he.le)
    linarith
  -- the difference of the two values of `J`
  have hJ : ∀ γ κ : ℝ, boxJ N a b (grow N m a b γ κ) [(F, t)] G =
      ∑' h, boxWeight N a b h * (F h * (grow N m a b γ κ).semi t G h - isUp h) := fun _ _ ↦ rfl
  have hsum : ∀ γ κ, 0 ≤ γ → γ ≤ c' → 0 ≤ κ → κ ≤ k → Summable fun h ↦
      boxWeight N a b h * (F h * (grow N m a b γ κ).semi t G h - isUp h) := by
    intro γ κ h4 h5 h7 h8
    have r1 := (hD₁ N a b (1 + γ) γ κ t F G ha1 hb1 (by linarith) (by linarith) h4 (by linarith)
      h7 (by linarith) ht0 htt hF hG).1
    have r2 := (hD₂ N a b 0 0 0 0 F ((grow N m a b γ κ).semi t G) ha1 hb1 le_rfl (by linarith)
      le_rfl (by linarith) le_rfl (by linarith) le_rfl (ht0.trans htt)
      (enlarge hF (le_max_left _ _)) (enlarge r1 (le_max_right _ _))).2
    refine Summable.of_norm ((hC N a b D₂ _ hab r2).congr fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw h)]
  have diff : ∑' h, boxWeight N a b h * (F h *
        ((grow N m a b c' 0).semi t G h - (grow N m a b d k).semi t G h)) =
      boxJ N a b (grow N m a b c' 0) [(F, t)] G - boxJ N a b (grow N m a b d k) [(F, t)] G := by
    rw [hJ, hJ, ← (hsum c' 0 hc0 le_rfl le_rfl hk).tsum_sub (hsum d k hd0 hdc hk le_rfl)]
    exact tsum_congr fun h ↦ by ring
  rw [← hVs t, ← hUs t]
  linarith

/-- **The lower half of the squeeze**, on one interval of time. -/
theorem lowerSqueeze_of (hK : KeepsRising) (hC : Converges) (hI : Interpolation)
    (hP : FormsNonneg) (hE : EnergyBound) (hM : Comparison) (hF : Falls) : LowerSqueeze := by
  intro m c k ε hc hk hε
  obtain ⟨c', hc', h1⟩ := squeeze_step hK hC hI hP hE hM m (le_max_right c 1) hk hε
  refine ⟨c', hc', fun t₀ D η hη ↦ ?_⟩
  obtain ⟨N₀, h2⟩ := h1 t₀ D η hη
  refine ⟨max N₀ 1, fun N hN a b t F G ha hb ht htt hF1 hG1 ↦ ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have hab : |a - b| ≤ 1 / 2 := by
    have h3 := abs_le.1 ha
    have h4 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  exact (h2 N ((le_max_left _ _).trans hN) a b t F G ha hb ht htt hF1 hG1).trans
    (hF N m a b c k (max c 1) k t D F G hN0 (ha.trans (by norm_num)) (hb.trans (by norm_num)) hab
      hc hk (le_max_left c 1) le_rfl (zero_le_one.trans ht) hF1 hG1)

end FiniteRangeExclusion.Growth.Squeeze
