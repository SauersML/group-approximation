/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 2: exponential norms

`ExpBound P X a` says that `E exp (|X| / a) ≤ 2`, that is, `|X|₁ ≤ a` in the notation of the paper.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Real
open scoped Topology

namespace ProximityRoutesKPZ
namespace Ch2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {a b : ℝ}

/-- The norm `|X|₁` is at most `a`. -/
structure ExpBound (P : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  meas : AEStronglyMeasurable X P
  integrable : Integrable (fun w => exp (|X w| / a)) P
  le_two : ∫ w, exp (|X w| / a) ∂P ≤ 2

lemma aesm_exp_abs (hX : AEStronglyMeasurable X P) (c : ℝ) :
    AEStronglyMeasurable (fun w => exp (|X w| / c)) P :=
  (continuous_exp.comp (continuous_abs.div_const c)).comp_aestronglyMeasurable hX

/-- A smaller variable satisfies the same bound, with a larger norm too. -/
lemma ExpBound.mono' (h : ExpBound P X a) (hY : AEStronglyMeasurable Y P) (hab : a ≤ b)
    (hle : ∀ᵐ w ∂P, |Y w| ≤ |X w|) : ExpBound P Y b := by
  have hb : 0 < b := h.pos.trans_le hab
  have key : ∀ᵐ w ∂P, exp (|Y w| / b) ≤ exp (|X w| / a) := by
    filter_upwards [hle] with w hw
    exact exp_le_exp.2 (div_le_div₀ (abs_nonneg _) hw h.pos hab)
  have hi : Integrable (fun w => exp (|Y w| / b)) P := by
    refine h.integrable.mono' (aesm_exp_abs hY b) ?_
    filter_upwards [key] with w hw
    rwa [norm_eq_abs, abs_exp]
  exact ⟨hb, hY, hi, (integral_mono_ae hi h.integrable key).trans h.le_two⟩

lemma ExpBound.mono (h : ExpBound P X a) (hab : a ≤ b) : ExpBound P X b :=
  h.mono' h.meas hab (ae_of_all _ fun _ => le_rfl)

/-- The mean of `|X|` is at most the norm. -/
lemma ExpBound.integrable_self (h : ExpBound P X a) : Integrable X P := by
  refine (h.integrable.const_mul a).mono' h.meas (ae_of_all _ fun w => ?_)
  have := add_one_le_exp (|X w| / a)
  have h2 : |X w| / a ≤ exp (|X w| / a) := by linarith
  rw [norm_eq_abs]
  rw [div_le_iff₀ h.pos] at h2
  linarith [h2, mul_comm a (exp (|X w| / a))]

lemma ExpBound.integral_abs_le (h : ExpBound P X a) : ∫ w, |X w| ∂P ≤ a := by
  have key : ∀ w, |X w| / a ≤ exp (|X w| / a) - 1 := fun w => by
    have := add_one_le_exp (|X w| / a)
    linarith
  have hi : Integrable (fun w => |X w| / a) P := h.integrable_self.abs.div_const a
  have h1 := integral_mono hi (h.integrable.sub (integrable_const 1)) key
  have h2 : ∫ w, (exp (|X w| / a) - 1) ∂P = (∫ w, exp (|X w| / a) ∂P) - 1 := by
    rw [integral_sub h.integrable (integrable_const 1)]
    simp
  have h3 : ∫ w, |X w| / a ∂P ≤ 1 := by
    have := h.le_two
    have h4 := h1.trans_eq h2
    linarith
  rw [integral_div, div_le_iff₀ h.pos, one_mul] at h3
  exact h3

/-- From a bound `C` for the exponential moment to the norm. -/
lemma ExpBound.of_moment {C : ℝ} {k : ℕ} (ha : 0 < a) (hX : AEStronglyMeasurable X P)
    (hi : Integrable (fun w => exp (|X w| / a)) P) (hC : ∫ w, exp (|X w| / a) ∂P ≤ C)
    (hk : 1 ≤ k) (hCk : C ≤ 2 ^ k) : ExpBound P X (k * a) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have key : ∀ w, exp (|X w| / (k * a))
      ≤ 2 * (1 - 1 / k) + (2 / (k * 2 ^ k)) * exp (|X w| / a) := by
    intro w
    set u := exp (|X w| / (k * a)) / 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hpow : u ^ k = exp (|X w| / a) / 2 ^ k := by
      rw [hu, div_pow, ← exp_nat_mul]
      congr 2
      field_simp
    have hb := one_add_mul_le_pow (a := u - 1) (by linarith) k
    rw [add_sub_cancel, hpow] at hb
    have h3 : u ≤ 1 + (exp (|X w| / a) / 2 ^ k - 1) / k := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hk0]
      linarith
    have h4 : exp (|X w| / (k * a)) = 2 * u := by rw [hu]; ring
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 zero_le_two).trans_eq ?_
    field_simp
    ring
  have hg : Integrable (fun w => 2 * (1 - 1 / (k : ℝ)) + (2 / (k * 2 ^ k)) * exp (|X w| / a)) P :=
    (integrable_const _).add (hi.const_mul _)
  have hi' : Integrable (fun w => exp (|X w| / (k * a))) P := by
    refine hg.mono' (aesm_exp_abs hX _) (ae_of_all _ fun w => ?_)
    rw [norm_eq_abs, abs_exp]
    exact key w
  refine ⟨mul_pos hk0 ha, hX, hi', ?_⟩
  refine (integral_mono hi' hg key).trans ?_
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul (2 / ((k : ℝ) * 2 ^ k))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h5 : (2 / (k * 2 ^ k)) * ∫ w, exp (|X w| / a) ∂P ≤ (2 / (k * 2 ^ k)) * 2 ^ k :=
    mul_le_mul_of_nonneg_left (hC.trans hCk) (by positivity)
  have h6 : (2 / ((k : ℝ) * 2 ^ k)) * 2 ^ k = 2 * (1 / k) := by field_simp
  linarith

/-- The triangle inequality. -/
lemma ExpBound.add (hX : ExpBound P X a) (hY : ExpBound P Y b) :
    ExpBound P (fun w => X w + Y w) (a + b) := by
  have ha := hX.pos
  have hb := hY.pos
  have hab : 0 < a + b := add_pos ha hb
  have key : ∀ w, exp (|X w + Y w| / (a + b))
      ≤ a / (a + b) * exp (|X w| / a) + b / (a + b) * exp (|Y w| / b) := by
    intro w
    have h1 : |X w + Y w| / (a + b)
        ≤ a / (a + b) * (|X w| / a) + b / (a + b) * (|Y w| / b) := by
      have e : a / (a + b) * (|X w| / a) + b / (a + b) * (|Y w| / b)
          = (|X w| + |Y w|) / (a + b) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hab.le
    refine (exp_le_exp.2 h1).trans ?_
    have := convexOn_exp.2 (Set.mem_univ (|X w| / a)) (Set.mem_univ (|Y w| / b))
      (show 0 ≤ a / (a + b) by positivity) (show 0 ≤ b / (a + b) by positivity)
      (by field_simp)
    simpa only [smul_eq_mul] using this
  have hg := (hX.integrable.const_mul (a / (a + b))).add (hY.integrable.const_mul (b / (a + b)))
  have hm : AEStronglyMeasurable (fun w => X w + Y w) P := hX.meas.add hY.meas
  have hi : Integrable (fun w => exp (|X w + Y w| / (a + b))) P := by
    refine hg.mono' (aesm_exp_abs hm _) (ae_of_all _ fun w => ?_)
    rw [norm_eq_abs, abs_exp]
    exact key w
  refine ⟨hab, hm, hi, (integral_mono hi hg key).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hX.integrable.const_mul _) (hY.integrable.const_mul _), integral_const_mul,
    integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hX.le_two (show 0 ≤ a / (a + b) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hY.le_two (show 0 ≤ b / (a + b) by positivity)
  have h3 : a / (a + b) * 2 + b / (a + b) * 2 = 2 := by field_simp
  linarith

/-- The tail of a variable with a bounded norm. -/
lemma ExpBound.tail (h : ExpBound P X a) (u : ℝ) :
    P.real {w | u ≤ |X w|} ≤ 2 * exp (-(u / a)) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun w => (exp_pos (|X w| / a)).le)
    h.integrable (exp (u / a))
  have hsub : P.real {w | u ≤ |X w|} ≤ P.real {w | exp (u / a) ≤ exp (|X w| / a)} :=
    measureReal_mono fun w (hw : u ≤ |X w|) =>
      exp_le_exp.2 (div_le_div_of_nonneg_right hw h.pos.le)
  have h1 : exp (u / a) * P.real {w | u ≤ |X w|} ≤ 2 :=
    (mul_le_mul_of_nonneg_left hsub (exp_pos _).le).trans (hm.trans h.le_two)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith [mul_comm (P.real {w | u ≤ |X w|}) (exp (u / a))]

/-- The maximum of `N` variables of norm at most `a` has norm at most `a (log₂ N + 2)`. -/
lemma ExpBound.sup {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Z : ι → Ω → ℝ}
    (h : ∀ i ∈ s, ExpBound P (Z i) a) :
    ExpBound P (fun w => s.sup' hs fun i => |Z i w|) ((Nat.log 2 s.card + 2 : ℕ) * a) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have ha := (h i₀ hi₀).pos
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  set M : Ω → ℝ := fun w => s.sup' hs fun i => |Z i w| with hM
  have hM0 : ∀ w, 0 ≤ M w := fun w =>
    (abs_nonneg (Z i₀ w)).trans (Finset.le_sup' (fun i => |Z i w|) hi₀)
  have hMm : AEStronglyMeasurable M P := by
    have : AEMeasurable (s.sup' hs fun i w => |Z i w|) P :=
      Finset.sup'_induction (p := fun g : Ω → ℝ => AEMeasurable g P) hs _
        (fun _ hf _ hg => AEMeasurable.sup' hf hg)
        (fun i hi => continuous_abs.measurable.comp_aemeasurable (h i hi).meas.aemeasurable)
    refine this.aestronglyMeasurable.congr (ae_of_all _ fun w => ?_)
    rw [Finset.sup'_apply]
  have key : ∀ w, exp (|M w| / a) ≤ ∑ i ∈ s, exp (|Z i w| / a) := by
    intro w
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hs fun i => |Z i w|
    rw [abs_of_nonneg (hM0 w), show M w = |Z j w| from he]
    exact Finset.single_le_sum (f := fun i => exp (|Z i w| / a)) (fun _ _ => (exp_pos _).le) hj
  have hsum : Integrable (fun w => ∑ i ∈ s, exp (|Z i w| / a)) P :=
    integrable_finsetSum s fun i hi => (h i hi).integrable
  have hi : Integrable (fun w => exp (|M w| / a)) P := by
    refine hsum.mono' (aesm_exp_abs hMm _) (ae_of_all _ fun w => ?_)
    rw [norm_eq_abs, abs_exp]
    exact key w
  refine ExpBound.of_moment (C := 2 * s.card) ha hMm hi ?_ (by omega) ?_
  · refine (integral_mono hi hsum key).trans ?_
    rw [integral_finsetSum s fun i hi => (h i hi).integrable]
    refine (Finset.sum_le_sum fun i hi => (h i hi).le_two).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have h1 : s.card < 2 ^ (Nat.log 2 s.card + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : 2 * s.card ≤ 2 ^ (Nat.log 2 s.card + 2) := by
      rw [pow_succ 2 (Nat.log 2 s.card + 1)]
      omega
    exact_mod_cast h2

/-- A bound which holds for every norm above `a` holds for `a`. -/
lemma ExpBound.of_forall_gt (ha : 0 < a) (hX : AEStronglyMeasurable X P)
    (h : ∀ b, a < b → ExpBound P X b) : ExpBound P X a := by
  set c : ℕ → ℝ := fun n => a + 1 / (n + 1) with hc
  have hac : ∀ n, a < c n := fun n => by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    simp only [hc]
    linarith
  have hcl : Tendsto c atTop (𝓝 a) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [hc] using this.const_add a
  set F : ℕ → Ω → ENNReal := fun n w => ENNReal.ofReal (exp (|X w| / c n)) with hF
  have hFm : ∀ n, AEMeasurable (F n) P := fun n =>
    (aesm_exp_abs hX _).aemeasurable.ennreal_ofReal
  have hlim : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (ENNReal.ofReal (exp (|X w| / a)))) := by
    intro w
    refine ENNReal.tendsto_ofReal ((continuous_exp.tendsto _).comp ?_)
    exact tendsto_const_nhds.div hcl ha.ne'
  have hbound : ∀ n, ∫⁻ w, F n w ∂P ≤ 2 := by
    intro n
    have hn := h _ (hac n)
    rw [← ofReal_integral_eq_lintegral_ofReal hn.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
    exact (ENNReal.ofReal_le_ofReal hn.le_two).trans_eq (by simp)
  have h2 : ∫⁻ w, ENNReal.ofReal (exp (|X w| / a)) ∂P ≤ 2 := by
    have e : (fun w => ENNReal.ofReal (exp (|X w| / a))) = fun w => liminf (fun n => F n w) atTop :=
      funext fun w => (hlim w).liminf_eq.symm
    rw [e]
    refine (lintegral_liminf_le' hFm).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hm := aesm_exp_abs hX a
  have hnn : 0 ≤ᵐ[P] fun w => exp (|X w| / a) := ae_of_all _ fun _ => (exp_pos _).le
  have hi : Integrable (fun w => exp (|X w| / a)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm hnn).1
      (ne_top_of_le_ne_top (by simp) h2)
  refine ⟨ha, hX, hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact (ENNReal.toReal_mono (by simp) h2).trans_eq (by simp)

/-- A linear tail bound gives a norm which is linear in the shift: from
`P (K (d + t) < X) ≤ B exp (-c t)` for `t ≥ 1` to `|X|₁ ≤ C (d + 1)`. -/
lemma exists_expBound_of_tail {K B c : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (d : ℝ), Measurable X → (∀ w, 0 ≤ X w) → 0 ≤ d →
      (∀ t : ℝ, 1 ≤ t → P {w | K * (d + t) < X w} ≤ ENNReal.ofReal (B * exp (-c * t))) →
      ExpBound P X (C * (d + 1)) := by
  set r : ℝ := exp (-c / 2) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.2 (by linarith)
  set S : ℝ := ∑' n : ℕ, r ^ (n + 1) with hS
  have hSs : Summable fun n : ℕ => r ^ (n + 1) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set A : ℝ := 1 + B * S with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hB hS0)
  have hl2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  set D : ℝ := c / (2 * log 2) + log A / log 2 + 2 with hD
  have hD0 : 0 < D := by
    have : 0 ≤ log A := log_nonneg hA1
    positivity
  set a₀ : ℝ := 2 * K / c with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  refine ⟨D * a₀, mul_pos hD0 ha₀0, fun Ω _ P _ X d hX hX0 hd htail => ?_⟩
  set E : ℕ → Set Ω := fun n => {w | K * (d + (n + 1)) < X w} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_lt measurable_const hX
  set e : ℕ → ℝ := fun n => exp (c * (d + (n + 2)) / 2) with he
  have hθ : ∀ x : ℝ, |x| / a₀ = c * (|x| / K) / 2 := fun x => by
    rw [ha₀]; field_simp
  have key : ∀ w, ENNReal.ofReal (exp (|X w| / a₀))
      ≤ ENNReal.ofReal (exp (c * (d + 1) / 2))
        + ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (e n)) w := by
    intro w
    have hmono : ∀ y : ℝ, X w ≤ K * y → exp (|X w| / a₀) ≤ exp (c * y / 2) := by
      intro y hy
      rw [exp_le_exp, hθ, abs_of_nonneg (hX0 w)]
      have : X w / K ≤ y := by rw [div_le_iff₀ hK]; linarith [mul_comm K y]
      gcongr
    by_cases h0 : X w ≤ K * (d + 1)
    · exact (ENNReal.ofReal_le_ofReal (hmono _ h0)).trans le_self_add
    · have hex : ∃ n : ℕ, X w ≤ K * (d + (n + 2)) := by
        obtain ⟨n, hn⟩ := exists_nat_ge (X w / K)
        refine ⟨n, ?_⟩
        rw [div_le_iff₀ hK] at hn
        nlinarith
      classical
      set n := Nat.find hex with hn
      have h1 : X w ≤ K * (d + (n + 2)) := Nat.find_spec hex
      have h2 : w ∈ E n := by
        change K * (d + (n + 1)) < X w
        rcases Nat.eq_zero_or_pos n with h3 | h3
        · rw [h3, Nat.cast_zero, zero_add]
          exact not_le.1 h0
        · have h4 := Nat.find_min hex (show n - 1 < n by omega)
          have h5 : ((n - 1 : ℕ) : ℝ) + 2 = n + 1 := by
            rw [Nat.cast_sub h3]; push_cast; ring
          rw [h5] at h4
          exact not_le.1 h4
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
      rw [Set.indicator_of_mem h2]
      exact ENNReal.ofReal_le_ofReal (hmono _ h1)
  have hterm : ∀ n : ℕ, ENNReal.ofReal (e n) * P (E n)
      ≤ ENNReal.ofReal (exp (c * (d + 1) / 2) * B * r ^ (n + 1)) := by
    intro n
    have h1 := htail (n + 1) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    have h2 : e n * exp (-c * (n + 1)) = exp (c * (d + 1) / 2) * r ^ (n + 1) := by
      rw [he, hr, ← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    linear_combination B * h2
  have hsum : ∫⁻ w, ENNReal.ofReal (exp (|X w| / a₀)) ∂P
      ≤ ENNReal.ofReal (exp (c * (d + 1) / 2) * A) := by
    refine (lintegral_mono key).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n => (measurable_const.indicator (hEm n)).aemeasurable]
    have h1 : ∑' n : ℕ, ∫⁻ w, (E n).indicator (fun _ => ENNReal.ofReal (e n)) w ∂P
        ≤ ∑' n : ℕ, ENNReal.ofReal (exp (c * (d + 1) / 2) * B * r ^ (n + 1)) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [lintegral_indicator_const (hEm n)]
      exact hterm n
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hSs.mul_left _),
      tsum_mul_left] at h1
    refine (add_le_add le_rfl h1).trans_eq ?_
    rw [← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
    congr 1
    rw [hA, hS]
    ring
  have hm := aesm_exp_abs (P := P) hX.aestronglyMeasurable a₀
  have hnn : 0 ≤ᵐ[P] fun w => exp (|X w| / a₀) := ae_of_all _ fun _ => (exp_pos _).le
  have hi : Integrable (fun w => exp (|X w| / a₀)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm hnn).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  have hC : ∫ w, exp (|X w| / a₀) ∂P ≤ exp (c * (d + 1) / 2) * A := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  set k : ℕ := ⌈c * (d + 1) / (2 * log 2) + log A / log 2⌉₊ + 1 with hk
  have hlA : 0 ≤ log A := log_nonneg hA1
  have hx0 : 0 ≤ c * (d + 1) / (2 * log 2) + log A / log 2 := by positivity
  have hkge : c * (d + 1) / (2 * log 2) + log A / log 2 ≤ k := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_succ _
  have hkle : (k : ℝ) ≤ D * (d + 1) := by
    have h1 := (Nat.ceil_lt_add_one hx0).le
    have h2 : (k : ℝ) ≤ c * (d + 1) / (2 * log 2) + log A / log 2 + 2 := by
      rw [hk]; push_cast; linarith
    refine h2.trans ?_
    have h3 : D * (d + 1) = c * (d + 1) / (2 * log 2) + log A / log 2 * (d + 1) + 2 * (d + 1) := by
      rw [hD]; ring
    have h4 : log A / log 2 ≤ log A / log 2 * (d + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hCk : exp (c * (d + 1) / 2) * A ≤ 2 ^ k := by
    have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
    rw [← log_le_log_iff (mul_pos (exp_pos _) hA0) (by positivity), log_mul (exp_pos _).ne' hA0.ne',
      log_exp, log_pow]
    have h1 := mul_le_mul_of_nonneg_right hkge hl2.le
    have h2 : (c * (d + 1) / (2 * log 2) + log A / log 2) * log 2 = c * (d + 1) / 2 + log A := by
      field_simp
    linarith
  have := ExpBound.of_moment (k := k) ha₀0 hX.aestronglyMeasurable hi hC (by omega) hCk
  refine this.mono ?_
  have := mul_le_mul_of_nonneg_right hkle ha₀0.le
  linarith [show D * (d + 1) * a₀ = D * a₀ * (d + 1) by ring]

/-- The norm `|X|₁`. -/
noncomputable def expNorm (P : Measure Ω) (X : Ω → ℝ) : ℝ := sInf {a | ExpBound P X a}

lemma expNorm_nonneg : 0 ≤ expNorm P X := Real.sInf_nonneg fun _ h => h.pos.le

lemma ExpBound.expNorm_le (h : ExpBound P X a) : expNorm P X ≤ a :=
  csInf_le ⟨0, fun _ h => h.pos.le⟩ h

/-- The norm is attained. -/
lemma ExpBound.expBound_expNorm (h : ExpBound P X a) (hn : 0 < expNorm P X) :
    ExpBound P X (expNorm P X) := by
  refine ExpBound.of_forall_gt hn h.meas fun b hb => ?_
  obtain ⟨c, hc, hcb⟩ := (csInf_lt_iff (s := {a | ExpBound P X a}) ⟨0, fun _ h => h.pos.le⟩
    ⟨a, h⟩).1 hb
  exact ExpBound.mono hc hcb.le

lemma ExpBound.integral_abs_le_expNorm (h : ExpBound P X a) : ∫ w, |X w| ∂P ≤ expNorm P X :=
  le_csInf ⟨a, h⟩ fun _ hb => ExpBound.integral_abs_le hb

end Ch2
end ProximityRoutesKPZ
