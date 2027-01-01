/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.ASide
public import FiniteRangeExclusion.Tasep.WalkSide
public import FiniteRangeExclusion.Tasep.Riemann
public import FiniteRangeExclusion.Tasep.HitAE
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The scaling limit of the kernel

The Riemann sum over the starting point of the walk converges to the integral of the product of
the two limits, with a bound that is integrable in both variables of the kernel.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace FiniteRangeExclusion.Tasep

open Donsker Airy

theorem integrable_exp_neg_abs_half : Integrable fun a : ℝ => Real.exp (-|a| / 2) := by
  have h1 : IntegrableOn (fun a : ℝ => Real.exp (-|a| / 2)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun (fun a ha => ?_)
      measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 ha)]
    congr 1
    ring
  have h2 : IntegrableOn (fun a : ℝ => Real.exp (-|a| / 2)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (b := 1 / 2) (by norm_num)).congr_fun (fun a ha => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 ha)]
    congr 1
    ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

theorem abs_Afun_eq {r : ℝ} (hr : 0 < r) (t : ℝ) (m : ℕ) (x : ℤ) :
    |Afun t m x| = ‖core (m + 1) (-x - (m + 1 : ℕ)) t r‖ := by
  rw [← Afun_eq_core hr t m x, Complex.norm_real, Real.norm_eq_abs]

/-- The combination of the two bounds under the sum. -/
theorem kernel_product_bound {c L y z : ℝ} (hc : 2 ≤ c) (hL : 0 ≤ L) (hy : -L ≤ y) :
    Real.exp (-c * (z + y) + |z + y| / 2) * Real.exp ((c + 2) * min z 0)
      ≤ Real.exp ((c + 1) * L) * Real.exp (-y) * Real.exp (-|z| / 2) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hcL : 0 ≤ (c + 1) * L := mul_nonneg (by linarith) hL
  rcases le_total 0 z with hz | hz
  · rw [min_eq_right hz, abs_of_nonneg hz, mul_zero, add_zero]
    rcases le_total 0 (z + y) with h | h
    · rw [abs_of_nonneg h]
      have h1 : 0 ≤ (c - 3 / 2) * (z + y) := mul_nonneg (by linarith) h
      linarith
    · rw [abs_of_nonpos h]
      have h1 : (c - 1 / 2) * -(z + y) ≤ (c - 1 / 2) * L :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : z ≤ L := by linarith
      linarith
  · rw [min_eq_left hz, abs_of_nonpos hz]
    rcases le_total 0 (z + y) with h | h
    · rw [abs_of_nonneg h]
      have h1 : 0 ≤ (c - 3 / 2) * (z + y) := mul_nonneg (by linarith) h
      have h2 : (c + 2) * z ≤ 3 / 2 * z := mul_le_mul_of_nonpos_right (by linarith) hz
      linarith
    · rw [abs_of_nonpos h]
      have h1 : (c - 1 / 2) * -(z + y) ≤ (c - 1 / 2) * (L - z) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith

variable {α : Type*} {l : Filter α}

/-- **The scaling limit of the main term of the kernel**, with its domination. -/
theorem tendsto_kernel_main [l.IsCountablyGenerated] {δ t : α → ℝ} {m m' : α → ℕ}
    {v v' c : α → ℤ} {y : α → ℕ → ℤ} {h : ℝ → ℝ} {T Xp U Xq U' C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hδ : ∀ i, 0 < δ i) (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hXp : Tendsto (fun i => δ i ^ 2 * (t i / 4 - m i)) l (𝓝 Xp))
    (hU : Tendsto (fun i => δ i * (t i / 2 - (v i - c i) - 2 * m i)) l (𝓝 U))
    (hXq : Tendsto (fun i => δ i ^ 2 * (t i / 4 - m' i)) l (𝓝 Xq))
    (hU' : Tendsto (fun i => δ i * (t i / 2 - (v' i - c i) - 2 * m' i)) l (𝓝 U'))
    (hh : Continuous h)
    (hy : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
      |δ i * (y i j + 2 * j - c i) - h (δ i ^ 2 * j)| < e)
    (hyb : ∀ᶠ i in l, ∀ j ≤ m' i, |δ i * (y i j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j)) :
    (∀ L : ℝ, 0 ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ k k' : ℤ,
      -L ≤ δ i * k → -L ≤ δ i * k' →
      |(δ i)⁻¹ * ∑' w : ℤ, Afun (t i) (m i) (v i - k - w)
          * walkSum (y i) (Bfun (t i) (m' i) (v' i - k')) (m' i + 1) 0 w|
        ≤ K * Real.exp (-(δ i * k)) * Real.exp (-(δ i * k') / 2)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : ℝ≥0 → Ω → ℝ}, StandardBM P W →
      Tendsto (fun i => (δ i)⁻¹ * ∑' w : ℤ, Afun (t i) (m i) (v i - w)
          * walkSum (y i) (Bfun (t i) (m' i) (v' i)) (m' i + 1) 0 w) l
        (𝓝 (∫ a : ℝ, S T Xp (U + a)
          * ∫ ω, limitVal h (fun σ z => clip M (S T (-Xq - σ) (U' + z))) a
              (twoSided (√2) W ω) ∂(P.prod P))) := by
  -- the walk side
  have hXw : Tendsto (fun i => δ i ^ 2 * (t i / 4 - (v' i - c i) - m' i)) l (𝓝 (-Xq)) := by
    have h1 := (h0.mul hU').sub hXq
    rw [zero_mul, zero_sub] at h1
    exact h1.congr fun i => by ring
  obtain ⟨hwb, Mw, hMw, hwl⟩ := tendsto_walk_side hT hC hδ h0 htime hXw hU' hh hy hyb
  -- the Poisson side
  set cA : ℝ := |Xp| / T + 2 with hcA
  have hcA2 : 2 ≤ cA := by
    have : 0 ≤ |Xp| / T := div_nonneg (abs_nonneg _) hT.le
    linarith
  have hcAT : T ≤ T * cA + Xp := by
    have e : T * cA = |Xp| + 2 * T := by
      rw [hcA]
      field_simp
    have := neg_abs_le Xp
    linarith
  set q : α → ℤ := fun i => c i - v i - m i - 1 with hq
  have htwo : Tendsto (fun i => δ i ^ 2 * (t i / 4 - (m i + 1 : ℕ))) l (𝓝 Xp) := by
    have h1 := hXp.sub (h0.pow 2)
    rw [zero_pow two_ne_zero, sub_zero] at h1
    refine h1.congr fun i => ?_
    push_cast
    ring
  have hpow : Tendsto (fun i => δ i ^ 3 * ((m i + 1 : ℕ) : ℝ)) l (𝓝 (T / 2)) := by
    have h1 := (htime.div_const 4).sub (h0.mul htwo)
    have e : 2 * T / 4 - 0 * Xp = T / 2 := by ring
    rw [e] at h1
    exact h1.congr fun i => by ring
  have hone : ∀ (n : α → ℤ) (a : ℝ), Tendsto (fun i => δ i * n i) l (𝓝 a) →
      Tendsto (fun i => δ i * (t i / 2 - (m i + 1 : ℕ) + (q i + n i : ℤ))) l (𝓝 (U + a)) := by
    intro n a hn
    have h1 := (hU.sub (h0.const_mul 2)).add hn
    rw [mul_zero, sub_zero] at h1
    refine h1.congr fun i => ?_
    simp only [hq]
    push_cast
    ring
  have hsc : ∀ (n : α → ℤ) (a : ℝ), Tendsto (fun i => δ i * n i) l (𝓝 a) →
      Scaling l δ (fun i => m i + 1) (fun i => q i + n i) t T Xp (U + a) :=
    fun n a hn => ⟨.of_forall hδ, h0, htime, hpow, htwo, hone n a hn⟩
  have hsc0 : Scaling l δ (fun i => m i + 1) q t T Xp U := by
    have := hsc (fun _ => 0) 0 (by simpa using tendsto_const_nhds)
    simpa using this
  obtain ⟨MA, hMA, hA⟩ := exists_bound_core_exp hsc0 hT (by linarith : 1 ≤ cA) hcAT
  have hAb : ∀ᶠ i in l, ∀ k w : ℤ, (δ i)⁻¹ * |Afun (t i) (m i) (v i - k - w)|
      ≤ MA * Real.exp (-cA * (δ i * (w - c i) + δ i * k)
        + |δ i * (w - c i) + δ i * k| / 2) := by
    filter_upwards [hA] with i hi k w
    have hr : 0 < 1 - cA * δ i := by linarith [hi.1]
    rw [abs_Afun_eq hr]
    have e : -(v i - k - w) - ((m i + 1 : ℕ) : ℤ) = q i + (w - c i + k) := by
      simp only [hq]
      push_cast
      ring
    rw [e]
    refine (hi.2 (w - c i + k)).trans_eq ?_
    have e2 : δ i * ((w - c i + k : ℤ) : ℝ) = δ i * (w - c i) + δ i * k := by
      push_cast
      ring
    rw [e2]
  have hint := integrable_exp_neg_abs_half
  -- the lattice sum of the weights
  have hlat : ∀ (d : ℝ) (c' : ℤ), 0 < d → d ≤ 1 →
      Summable (fun w : ℤ => Real.exp (-|d * (w - c')| / 2)) ∧
      d * ∑' w : ℤ, Real.exp (-|d * (w - c')| / 2)
        ≤ Real.exp (1 / 2) * ∫ a : ℝ, Real.exp (-|a| / 2) := by
    intro d c' hd hd1
    set f : ℤ → ℝ := fun w => Real.exp (-|d * (w - c')| / 2) with hf
    have hb : ∀ z : ℝ, f (c' + ⌊z / d⌋) ≤ Real.exp (1 / 2) * Real.exp (-|z| / 2) := by
      intro z
      have e : d * (((c' + ⌊z / d⌋ : ℤ) : ℝ) - c') = d * ⌊z / d⌋ := by
        push_cast
        ring
      have h1 : |z - d * ⌊z / d⌋| ≤ 1 := by
        have e1 : z - d * ⌊z / d⌋ = d * Int.fract (z / d) := by
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ hd.ne']
        rw [e1, abs_of_nonneg (mul_nonneg hd.le (Int.fract_nonneg _))]
        exact (mul_le_of_le_one_right hd.le (Int.fract_lt_one _).le).trans hd1
      have h2 := abs_sub_abs_le_abs_sub z (d * ⌊z / d⌋)
      simp only [hf]
      rw [e, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hfi : Integrable fun z : ℝ => f (c' + ⌊z / d⌋) := by
      refine (hint.const_mul (Real.exp (1 / 2))).mono'
        (measurable_step f c' d).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hb z
    have hs := hasSum_step f c' hd hfi
    refine ⟨(summable_mul_left_iff hd.ne').1 hs.summable, ?_⟩
    rw [← tsum_mul_left, hs.tsum_eq, ← integral_const_mul]
    exact integral_mono hfi (hint.const_mul _) hb
  -- domination
  have hdom : ∀ L : ℝ, 0 ≤ L → ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧ ∀ᶠ i in l,
      δ i ≤ 1 ∧ (∀ k k' w : ℤ, -L ≤ δ i * k → -L ≤ δ i * k' →
        |((δ i)⁻¹ * Afun (t i) (m i) (v i - k - w))
          * ((δ i)⁻¹ * walkSum (y i) (Bfun (t i) (m' i) (v' i - k')) (m' i + 1) 0 w)|
          ≤ K * Real.exp (-(δ i * k)) * Real.exp (-(δ i * k') / 2)
            * Real.exp (-|δ i * (w - c i)| / 2)) ∧ K' = K := by
    intro L hL
    obtain ⟨Kw, hKw, hwbd⟩ := hwb L (cA + 2) hL (by linarith)
    refine ⟨MA * Kw * Real.exp ((cA + 1) * L), MA * Kw * Real.exp ((cA + 1) * L),
      by positivity, by positivity, ?_⟩
    filter_upwards [hAb, hwbd, h0.eventually_le_const one_pos] with i ha hw hd1
    refine ⟨hd1, fun k k' w hk hk' => ?_, rfl⟩
    have hd := hδ i
    rw [abs_mul]
    have h1 : |(δ i)⁻¹ * Afun (t i) (m i) (v i - k - w)|
        = (δ i)⁻¹ * |Afun (t i) (m i) (v i - k - w)| := by
      rw [abs_mul, abs_inv, abs_of_pos hd]
    rw [h1]
    refine (mul_le_mul (ha k w) (hw k' hk' w) (abs_nonneg _) (by positivity)).trans ?_
    have h2 := kernel_product_bound (z := δ i * (w - c i)) hcA2 hL hk
    have e : MA * Real.exp (-cA * (δ i * (w - c i) + δ i * k)
          + |δ i * (w - c i) + δ i * k| / 2)
        * (Kw * Real.exp (-(δ i * k') / 2) * Real.exp ((cA + 2) * min (δ i * (w - c i)) 0))
        = MA * Kw * Real.exp (-(δ i * k') / 2)
          * (Real.exp (-cA * (δ i * (w - c i) + δ i * k) + |δ i * (w - c i) + δ i * k| / 2)
            * Real.exp ((cA + 2) * min (δ i * (w - c i)) 0)) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  refine ⟨fun L hL => ?_, Mw, hMw, fun {Ω} _ P _ W hW => ?_⟩
  · obtain ⟨K, -, hK, -, hd⟩ := hdom L hL
    set I := ∫ a : ℝ, Real.exp (-|a| / 2) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => Real.exp_nonneg _
    refine ⟨K * (Real.exp (1 / 2) * I), by positivity, ?_⟩
    filter_upwards [hd] with i hi k k' hk hk'
    have hd0 := hδ i
    obtain ⟨hls, hlb⟩ := hlat (δ i) (c i) hd0 hi.1
    set E := K * Real.exp (-(δ i * k)) * Real.exp (-(δ i * k') / 2) with hE
    have hE0 : 0 ≤ E := by positivity
    have e : (δ i)⁻¹ * ∑' w : ℤ, Afun (t i) (m i) (v i - k - w)
          * walkSum (y i) (Bfun (t i) (m' i) (v' i - k')) (m' i + 1) 0 w
        = δ i * ∑' w : ℤ, ((δ i)⁻¹ * Afun (t i) (m i) (v i - k - w))
          * ((δ i)⁻¹ * walkSum (y i) (Bfun (t i) (m' i) (v' i - k')) (m' i + 1) 0 w) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      field_simp
    rw [e, abs_mul, abs_of_pos hd0]
    have h1 := tsum_of_norm_bounded (hls.mul_left E).hasSum fun w => by
      rw [Real.norm_eq_abs]
      exact hi.2.1 k k' w hk hk'
    rw [Real.norm_eq_abs, tsum_mul_left] at h1
    refine (mul_le_mul_of_nonneg_left h1 hd0.le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hlb hE0).trans_eq ?_
    rw [hE]
    ring
  · obtain ⟨K, -, hK, -, hd⟩ := hdom 0 le_rfl
    have hae := ae_ae_continuousAt_hit (P := P.prod P)
      (g := fun ω (σ : ℝ≥0) => twoSided (√2) W ω σ - h σ)
      (fun σ => by
        unfold twoSided
        exact ((((hW.measurable _).comp measurable_fst).add
          ((hW.measurable _).comp measurable_snd)).const_mul _).sub_const _)
      (fun ω => ((isRandomPath_twoSided hW (√2)).continuous ω |>.comp
        NNReal.continuous_coe).sub (hh.comp NNReal.continuous_coe))
    set f : α → ℤ → ℝ := fun i w => ((δ i)⁻¹ * Afun (t i) (m i) (v i - w))
      * ((δ i)⁻¹ * walkSum (y i) (Bfun (t i) (m' i) (v' i)) (m' i + 1) 0 w) with hf
    have hlim : Tendsto (fun i => δ i * ∑' w, f i w) l
        (𝓝 (∫ a : ℝ, S T Xp (U + a)
          * ∫ ω, limitVal h (fun σ z => clip Mw (S T (-Xq - σ) (U' + z))) a
              (twoSided (√2) W ω) ∂(P.prod P))) := by
      refine tendsto_lattice_sum (c := c)
        (G := fun a => K * Real.exp (1 / 2) * Real.exp (-|a| / 2)) (.of_forall hδ)
        (hint.const_mul _) ?_ ?_
      · filter_upwards [hd] with i hi z
        have hd0 := hδ i
        have h1 := hi.2.1 0 0 (c i + ⌊z / δ i⌋) (by simp) (by simp)
        simp only [sub_zero, Int.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
          zero_div] at h1
        refine h1.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : δ i * (((c i + ⌊z / δ i⌋ : ℤ) : ℝ) - c i) = δ i * ⌊z / δ i⌋ := by
          push_cast
          ring
        have h2 : |z - δ i * ⌊z / δ i⌋| ≤ 1 := by
          have e1 : z - δ i * ⌊z / δ i⌋ = δ i * Int.fract (z / δ i) := by
            rw [Int.fract, mul_sub, mul_div_cancel₀ _ hd0.ne']
          rw [e1, abs_of_nonneg (mul_nonneg hd0.le (Int.fract_nonneg _))]
          exact (mul_le_of_le_one_right hd0.le (Int.fract_lt_one _).le).trans hi.1
        have h3 := abs_sub_abs_le_abs_sub z (δ i * ⌊z / δ i⌋)
        rw [e]
        linarith
      · filter_upwards [hae] with a ha
        have hn : Tendsto (fun i => δ i * (⌊a / δ i⌋ : ℤ)) l (𝓝 a) := by
          have h1 : Tendsto (fun i => a - δ i * Int.fract (a / δ i)) l (𝓝 (a - 0)) := by
            refine tendsto_const_nhds.sub (squeeze_zero (fun i => ?_) (fun i => ?_) h0)
            · exact mul_nonneg (hδ i).le (Int.fract_nonneg _)
            · exact mul_le_of_le_one_right (hδ i).le (Int.fract_lt_one _).le
          rw [sub_zero] at h1
          refine h1.congr fun i => ?_
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ (hδ i).ne']
          ring
        have hw : Tendsto (fun i => δ i * (((c i + ⌊a / δ i⌋ : ℤ) : ℝ) - c i)) l (𝓝 a) :=
          hn.congr fun i => by
            push_cast
            ring
        have hB := hwl a (fun i => c i + ⌊a / δ i⌋) hw hW ha
        have hS := (hsc (fun i => ⌊a / δ i⌋) a hn).tendsto_core_S hT
        have hAl : Tendsto (fun i => (δ i)⁻¹ * Afun (t i) (m i) (v i - (c i + ⌊a / δ i⌋))) l
            (𝓝 (S T Xp (U + a))) := by
          refine hS.congr' ?_
          have h1 : ∀ᶠ i in l, line T Xp * δ i < 1 := by
            have := h0.const_mul (line T Xp)
            rw [mul_zero] at this
            exact this.eventually_lt_const one_pos
          filter_upwards [h1] with i hi
          have hr : 0 < 1 - line T Xp * δ i := by linarith
          have e : q i + ⌊a / δ i⌋
              = -(v i - (c i + ⌊a / δ i⌋)) - ((m i + 1 : ℕ) : ℤ) := by
            simp only [hq]
            push_cast
            ring
          rw [e, ← Afun_eq_core hr, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        exact hAl.mul hB
    refine hlim.congr fun i => ?_
    have hd0 := (hδ i).ne'
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [hf]
    field_simp

end FiniteRangeExclusion.Tasep
