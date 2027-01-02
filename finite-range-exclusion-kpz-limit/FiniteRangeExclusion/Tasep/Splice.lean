/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Continuum
public import FiniteRangeExclusion.Tasep.TwoSided
public import FiniteRangeExclusion.Tasep.HitBound

/-!
# The one sided kernel of shifted data is the two sided kernel

Brownian scattering from the time `-L`, paired with the Airy kernel at that time, equals the
expression of Matetski, Quastel and Remenik that splits the barrier at the time `0`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Airy Donsker

/-- A function that is small on the left is integrable against steep enough exponentials. -/
theorem LeftSmall.exists_integrable_mul_exp {a : ℝ → ℝ} (ha : LeftSmall a) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ ∀ l, l0 ≤ l → Integrable fun v => |a v| * Real.exp (-(l * v)) := by
  obtain ⟨C, M, hC, hM, h⟩ := ha.bound
  refine ⟨M + 1, by linarith, fun l hl => ?_⟩
  obtain ⟨D, hD⟩ := ha.left (l + 1) (by linarith)
  have hI : Integrable fun v : ℝ => Real.exp (-|v|) := by
    refine integrable_exp_neg_abs_half'.mono'
      (Real.continuous_exp.comp continuous_abs.neg).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 (by linarith [abs_nonneg v])
  refine (hI.const_mul (max C D)).mono' ((ha.measurable.norm.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  have hm : 0 ≤ max C D := hC.trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
  rcases le_or_gt v 0 with hv | hv
  · refine (mul_le_mul_of_nonneg_right ((hD v hv).trans (mul_le_mul_of_nonneg_right
      (le_max_right C D) (Real.exp_nonneg _))) (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, abs_of_nonpos hv]
    congr 2
    ring
  · refine (mul_le_mul_of_nonneg_right ((h v).trans (mul_le_mul_of_nonneg_right
      (le_max_left C D) (Real.exp_nonneg _))) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add, abs_of_pos hv]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hm
    have := mul_le_mul_of_nonneg_right (show M + 1 ≤ l from hl) hv.le
    linarith

theorem tendsto_div_succ (T : ℝ≥0) :
    Tendsto (fun i : ℕ => T / ((i : ℝ≥0) + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (T : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop _
  rw [← NNReal.tendsto_coe]
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_zero] using h

theorem continuous_airyValue {t : ℝ} (ht : 0 < t) (y u c : ℝ) :
    Continuous (Function.uncurry fun (τ : ℝ≥0) (p : ℝ) => S t (y - ((τ : ℝ) - c)) (u - p)) := by
  have h1 : Continuous fun q : ℝ≥0 × ℝ => (y - ((q.1 : ℝ) - c), u - q.2) := by fun_prop
  exact (continuous_S ht).comp h1

theorem measurable_scatter (s : ℝ≥0) (c : ℝ) {b : ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hB : ∀ j, Measurable (B j)) (n j : ℕ) : Measurable (scatter s c b B n j) := by
  induction n generalizing j with
  | zero => exact (hB j).indicator measurableSet_Iic
  | succ n ih =>
    exact ((hB j).indicator measurableSet_Iic).add
      ((measurable_shift (ih (j + 1))).indicator measurableSet_Ioi)

/-- **Splitting the barrier at the time `0`.** -/
theorem integral_mul_scatterBM {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : StandardBM P W) {t : ℝ} (ht : 0 < t)
    (x x' u u' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ y, |h y| ≤ A * (1 + |y|))
    {L R : ℝ≥0} (hL : 0 < L) (hR : 0 < R) :
    ∫ v, S t (-x - L) (u - v)
        * scatterBM P W (fun y => h ((y : ℝ) - L)) (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p))
            (L + R) v
      = ∫ w, (scatterBM P W (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) L w
              * S t x' (u' - w)
          + S t (-x) (u - w)
              * scatterBM P W (fun y => h y) (fun y p => S t (x' - y) (u' - p)) R w
          - scatterBM P W (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) L w
            * scatterBM P W (fun y => h y) (fun y p => S t (x' - y) (u' - p)) R w) := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  set Hb : ℝ := A * (1 + (L + R)) with hHb
  have hhb : ∀ y : ℝ, |y| ≤ L + R → h y ≤ Hb := fun y hy =>
    (le_abs_self _).trans ((hA y).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) hA0))
  -- the bounds for the values at hitting times
  obtain ⟨C1, hC1, b1⟩ := exists_abs_S_le_cubic ht (x' + L)
    (A := |u'| + A * (1 + L)) (by positivity)
  obtain ⟨C2, hC2, b2⟩ := exists_abs_S_le_cubic ht (-x) (A := |u| + A) (by positivity)
  obtain ⟨C3, hC3, b3⟩ := exists_abs_S_le_cubic ht x' (A := |u'| + A) (by positivity)
  set K : ℝ := max C1 (max C2 C3) with hK
  have hK0 : 0 ≤ K := hC1.trans (le_max_left _ _)
  have drop : ∀ (C τ z : ℝ), 0 ≤ C → C ≤ K → 0 ≤ τ →
      z ≤ C * Real.exp (-(τ ^ 3 / (3 * t ^ 2))) → z ≤ K := by
    intro C τ z hC hCK hτ hz
    refine hz.trans (le_trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)) hCK)
    have : 0 ≤ τ ^ 3 / (3 * t ^ 2) := by positivity
    linarith
  have lin : ∀ (z q B τ : ℝ), 0 ≤ B → 0 ≤ τ → q ≤ |z| * 0 + B * (1 + τ) → ∀ p, p ≤ q →
      -((|z| + B) * (1 + τ)) ≤ z - p := by
    intro z q B τ _ hτ hq p hp
    have h1 := neg_abs_le z
    have h2 : 0 ≤ |z| * τ := mul_nonneg (abs_nonneg z) hτ
    have h3 : (|z| + B) * (1 + τ) = |z| + |z| * τ + B * (1 + τ) := by ring
    rw [mul_zero, zero_add] at hq
    linarith
  -- the grid
  set s : ℕ → ℝ≥0 := fun i => L / (i + 1) with hs
  set N : ℕ → ℕ := fun i => i + 1 with hN
  set M : ℕ → ℕ := fun i => ⌊R / s i⌋₊ with hM
  have hs0 : ∀ i, 0 < s i := fun i => div_pos hL (by positivity)
  have hsz : Tendsto s atTop (𝓝 0) := by
    exact tendsto_div_succ L
  have hNs : ∀ i, (N i : ℝ≥0) * s i = L := by
    intro i
    simp only [hN, hs, Nat.cast_add_one]
    exact mul_div_cancel₀ L (by positivity)
  have hNsR : ∀ i, (N i : ℝ) * (s i : ℝ) = L := fun i => by
    exact_mod_cast congrArg NNReal.toReal (hNs i)
  have hMle : ∀ i, (M i : ℝ≥0) * s i ≤ R := fun i =>
    (le_div_iff₀ (hs0 i)).1 (Nat.floor_le zero_le)
  have hMs : Tendsto (fun i => (M i : ℝ≥0) * s i) atTop (𝓝 R) := by
    have hge : ∀ i, R - s i ≤ (M i : ℝ≥0) * s i := by
      intro i
      rw [tsub_le_iff_right]
      have h1 := (div_lt_iff₀ (hs0 i)).1 (Nat.lt_floor_add_one (R / s i))
      rw [add_mul, one_mul] at h1
      exact h1.le
    have h1 : Tendsto (fun i => R - s i) atTop (𝓝 R) := by
      have := (tendsto_const_nhds (x := R)).sub hsz
      rwa [tsub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hge hMle
  have hMNs : Tendsto (fun i => ((M i + N i : ℕ) : ℝ≥0) * s i) atTop (𝓝 (L + R)) := by
    rw [add_comm L R]
    refine (hMs.add_const L).congr fun i => ?_
    rw [Nat.cast_add, add_mul, hNs]
  have hMN : ∀ i k, k ≤ M i + N i → (k : ℝ≥0) * s i ≤ L + R := by
    intro i k hk
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le).trans ?_
    rw [Nat.cast_add, add_mul, hNs, add_comm L R]
    exact add_le_add (hMle i) le_rfl
  have hNk : ∀ i k, k ≤ N i → (k : ℝ≥0) * s i ≤ L := fun i k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le).trans_eq (hNs i)
  have hMk : ∀ i k, k ≤ M i → (k : ℝ≥0) * s i ≤ R := fun i k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le).trans (hMle i)
  -- the three barriers and values
  set βG : ℝ≥0 → ℝ := fun y => h ((y : ℝ) - L) with hβG
  set VG : ℝ≥0 → ℝ → ℝ := fun y p => S t (x' - ((y : ℝ) - L)) (u' - p) with hVG
  set βm : ℝ≥0 → ℝ := fun y => h (-(y : ℝ)) with hβm
  set Vm : ℝ≥0 → ℝ → ℝ := fun y p => S t (-x - y) (u - p) with hVm
  set βp : ℝ≥0 → ℝ := fun y => h y with hβp
  set Vp : ℝ≥0 → ℝ → ℝ := fun y p => S t (x' - y) (u' - p) with hVp
  have hβGc : Continuous βG := hh.comp (NNReal.continuous_coe.sub continuous_const)
  have hβmc : Continuous βm := hh.comp NNReal.continuous_coe.neg
  have hβpc : Continuous βp := hh.comp NNReal.continuous_coe
  have hVGc : Continuous (Function.uncurry VG) := continuous_airyValue ht x' u' L
  have hVmc : Continuous (Function.uncurry Vm) := by
    have := continuous_airyValue ht (-x) u 0
    simpa only [sub_zero] using this
  have hVpc : Continuous (Function.uncurry Vp) := by
    have := continuous_airyValue ht x' u' 0
    simpa only [sub_zero] using this
  have hHG : ∀ i k, k ≤ M i + N i → βG (k * s i) ≤ Hb := by
    intro i k hk
    refine hhb _ (abs_le.2 ⟨?_, ?_⟩)
    · have := ((k : ℝ≥0) * s i).coe_nonneg
      have := R.coe_nonneg
      linarith
    · have : (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) ≤ L + R := by exact_mod_cast hMN i k hk
      have := L.coe_nonneg
      linarith
  have hHm : ∀ i k, k ≤ N i → βm (k * s i) ≤ Hb := by
    intro i k hk
    refine hhb _ ?_
    rw [abs_neg, NNReal.abs_eq]
    have : (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) ≤ L := by exact_mod_cast hNk i k hk
    have := R.coe_nonneg
    linarith
  have hHp : ∀ i k, k ≤ M i → βp (k * s i) ≤ Hb := by
    intro i k hk
    refine hhb _ ?_
    rw [NNReal.abs_eq]
    have : (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) ≤ R := by exact_mod_cast hMk i k hk
    have := L.coe_nonneg
    linarith
  have hVGb : ∀ i k, k ≤ M i + N i → ∀ p ≤ βG (k * s i), |VG (k * s i) p| ≤ K := by
    intro i k _ p hp
    set τ : ℝ := (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) with hτ
    have hτ0 : 0 ≤ τ := NNReal.coe_nonneg _
    have e : VG (k * s i) p = S t (x' + L - τ) (u' - p) := by
      simp only [hVG, ← hτ]
      congr 1
      ring
    rw [e]
    refine drop C1 τ _ hC1 (le_max_left _ _) hτ0 (b1 τ _ hτ0 ?_)
    refine lin u' (βG (k * s i)) (A * (1 + L)) τ (by positivity) hτ0 ?_ p hp
    have h1 : βG (k * s i) ≤ A * (1 + |τ - L|) := (le_abs_self _).trans (hA _)
    have h2 : |τ - L| ≤ τ + L := abs_le.2 ⟨by linarith [L.coe_nonneg], by linarith [L.coe_nonneg]⟩
    have h3 : A * (1 + |τ - L|) ≤ A * ((1 + L) * (1 + τ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [mul_nonneg L.coe_nonneg hτ0]
    have h4 : A * ((1 + L) * (1 + τ)) = A * (1 + L) * (1 + τ) := by ring
    rw [mul_zero, zero_add]
    linarith
  have hVmb : ∀ i k, k ≤ N i → ∀ p ≤ βm (k * s i), |Vm (k * s i) p| ≤ K := by
    intro i k _ p hp
    set τ : ℝ := (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) with hτ
    have hτ0 : 0 ≤ τ := NNReal.coe_nonneg _
    refine drop C2 τ _ hC2 ((le_max_left _ _).trans (le_max_right _ _)) hτ0 (b2 τ _ hτ0 ?_)
    refine lin u (βm (k * s i)) A τ hA0 hτ0 ?_ p hp
    have h1 : βm (k * s i) ≤ A * (1 + |-τ|) := (le_abs_self _).trans (hA _)
    rw [abs_neg, abs_of_nonneg hτ0] at h1
    rw [mul_zero, zero_add]
    exact h1
  have hVpb : ∀ i k, k ≤ M i → ∀ p ≤ βp (k * s i), |Vp (k * s i) p| ≤ K := by
    intro i k _ p hp
    set τ : ℝ := (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) with hτ
    have hτ0 : 0 ≤ τ := NNReal.coe_nonneg _
    refine drop C3 τ _ hC3 ((le_max_right _ _).trans (le_max_right _ _)) hτ0 (b3 τ _ hτ0 ?_)
    refine lin u' (βp (k * s i)) A τ hA0 hτ0 ?_ p hp
    have h1 : βp (k * s i) ≤ A * (1 + |τ|) := (le_abs_self _).trans (hA _)
    rw [abs_of_nonneg hτ0] at h1
    rw [mul_zero, zero_add]
    exact h1
  -- the grid functionals
  set Gi : ℕ → ℝ → ℝ := fun i => scatter (s i) (√2) (fun k => βG (k * s i))
    (fun k => VG (k * s i)) (M i + N i) 0 with hGi
  set Mi : ℕ → ℝ → ℝ := fun i => scatter (s i) (√2) (fun k => βm (k * s i))
    (fun k => Vm (k * s i)) (N i) 0 with hMi
  set Pi : ℕ → ℝ → ℝ := fun i => scatter (s i) (√2) (fun k => βp (k * s i))
    (fun k => Vp (k * s i)) (M i) 0 with hPi
  set a : ℝ → ℝ := fun v => S t (-x - L) (u - v) with ha'
  set Aw : ℝ → ℝ := fun w => S t (-x) (u - w) with hAw
  set Bw : ℝ → ℝ := fun w => S t x' (u' - w) with hBw
  have hgrid : ∀ i, ∫ v, a v * Gi i v
      = ∫ w, (Mi i w * Bw w + Aw w * Pi i w - Mi i w * Pi i w) := by
    intro i
    have h1 := integral_mul_scatter_twoSided (s := s i) ht x x' u u' h (M i) (N i)
    have c1 : ∀ k : ℕ, ((k : ℝ) - (N i)) * (s i : ℝ) = (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) - L := by
      intro k
      rw [sub_mul, hNsR, NNReal.coe_mul, NNReal.coe_natCast]
    have c2 : ∀ k : ℕ, (k : ℝ) * (s i : ℝ) = (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) := by
      intro k
      rw [NNReal.coe_mul, NNReal.coe_natCast]
    simp only [c1, hNsR i] at h1
    simp only [c2] at h1
    exact h1
  -- integrability facts
  have hsn : ∀ (i n : ℕ) (T : ℝ≥0), (n : ℝ≥0) * s i ≤ T → (s i : ℝ) * n ≤ T := by
    intro i n T hn
    rw [mul_comm]
    exact_mod_cast hn
  have bnd : ∀ (l : ℝ), 0 ≤ l → ∀ (i n : ℕ) (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ),
      (∀ k, k ≤ n → b k ≤ Hb) → (∀ k, k ≤ n → ∀ v ≤ b k, |B k v| ≤ K) →
      (n : ℝ≥0) * s i ≤ L + R → ∀ v, |scatter (s i) (√2) b B n 0 v|
        ≤ K * Real.exp (l * Hb) * Real.exp (l ^ 2 * (L + R)) * Real.exp (-(l * v)) := by
    intro l hl i n b B hb hB hn v
    refine (abs_scatter_le (s i) (H := Hb) (K := K) hK0 hl n 0
      (fun k _ hk => hb k (by omega)) (fun k _ hk => hB k (by omega)) v).trans ?_
    have e : K * Real.exp (l * (Hb - v)) = K * Real.exp (l * Hb) * Real.exp (-(l * v)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg hK0 (Real.exp_nonneg _))) (Real.exp_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    have := hsn i n (L + R) hn
    exact_mod_cast this
  have ha : LeftSmall a := leftSmall_S ht _ _
  have hAs : LeftSmall Aw := leftSmall_S ht _ _
  have hBs : LeftSmall Bw := leftSmall_S ht _ _
  obtain ⟨la, hla0, hla⟩ := ha.exists_integrable_mul_exp
  obtain ⟨lA, hlA0, hlA⟩ := hAs.exists_integrable_mul_exp
  obtain ⟨lB, _, hlB⟩ := hBs.exists_integrable_mul_exp
  have hTm : Tendsto (fun i => (N i : ℝ≥0) * s i) atTop (𝓝 L) := by
    simp only [hNs]
    exact tendsto_const_nhds
  have mGi : ∀ i, Measurable (Gi i) := fun i => measurable_scatter (s i) (√2)
    (fun k => (hVGc.comp (continuous_const.prodMk continuous_id)).measurable) _ _
  have mMi : ∀ i, Measurable (Mi i) := fun i => measurable_scatter (s i) (√2)
    (fun k => (hVmc.comp (continuous_const.prodMk continuous_id)).measurable) _ _
  have mPi : ∀ i, Measurable (Pi i) := fun i => measurable_scatter (s i) (√2)
    (fun k => (hVpc.comp (continuous_const.prodMk continuous_id)).measurable) _ _
  -- the left side
  have hLlim : Tendsto (fun i => ∫ v, a v * Gi i v) atTop
      (𝓝 (∫ v, a v * scatterBM P W βG VG (L + R) v)) := by
    set c : ℝ := K * Real.exp (la * Hb) * Real.exp (la ^ 2 * (L + R)) with hc
    refine tendsto_integral_of_dominated_convergence
      (fun v => c * (|a v| * Real.exp (-(la * v))))
      (fun i => (ha.measurable.mul (mGi i)).aestronglyMeasurable)
      ((hla la le_rfl).const_mul c) (fun i => ae_of_all _ fun v => ?_) ?_
    · have hMNi : ((M i + N i : ℕ) : ℝ≥0) * s i ≤ L + R := hMN i _ le_rfl
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_left (bnd la hla0 i _ _ _ (hHG i) (hVGb i) hMNi v)
        (abs_nonneg _)).trans_eq ?_
      rw [hc]
      ring
    · filter_upwards [ae_tendsto_scatter hW hβGc hVGc hK0 hs0 hsz (add_pos hL hR) hMNs hHG hVGb]
        with v hv
      exact hv.const_mul _
  -- the right side
  have hRlim : Tendsto (fun i => ∫ w, (Mi i w * Bw w + Aw w * Pi i w - Mi i w * Pi i w)) atTop
      (𝓝 (∫ w, (scatterBM P W βm Vm L w * Bw w + Aw w * scatterBM P W βp Vp R w
        - scatterBM P W βm Vm L w * scatterBM P W βp Vp R w))) := by
    set l : ℝ := max lA lB + 1 with hl
    have hl0 : 0 < l := by
      have := le_max_left lA lB
      linarith
    set c : ℝ := K * Real.exp (l * Hb) * Real.exp (l ^ 2 * (L + R)) with hc
    have hc0 : 0 ≤ c := by positivity
    set D : ℝ → ℝ := fun w => |(Iic (h 0)).indicator Aw w * Bw w|
      + c * (|Bw w| * Real.exp (-(l * w))) + c * (|Aw w| * Real.exp (-(l * w)))
      + c * c * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w with hD
    have hDi : Integrable D := by
      have i1 : Integrable fun w => |(Iic (h 0)).indicator Aw w * Bw w| :=
        ((hAs.indicator_Iic (h 0)).integrable_mul hBs.toExpGrowth).abs
      have i2 : Integrable fun w => c * (|Bw w| * Real.exp (-(l * w))) :=
        (hlB l (by linarith [le_max_right lA lB])).const_mul c
      have i3 : Integrable fun w => c * (|Aw w| * Real.exp (-(l * w))) :=
        (hlA l (by linarith [le_max_left lA lB])).const_mul c
      have i4 : Integrable fun w => c * c
          * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w :=
        ((exp_neg_integrableOn_Ioi (h 0) (by linarith : 0 < 2 * l)).integrable_indicator
          measurableSet_Ioi).const_mul (c * c)
      exact ((i1.add i2).add i3).add i4
    refine tendsto_integral_of_dominated_convergence D
      (fun i => (((mMi i).mul hBs.measurable).add (hAs.measurable.mul (mPi i))).sub
        ((mMi i).mul (mPi i)) |>.aestronglyMeasurable) hDi
      (fun i => ae_of_all _ fun w => ?_) ?_
    · have hnM : (M i : ℝ≥0) * s i ≤ L + R := (hMle i).trans le_add_self
      have hnN : (N i : ℝ≥0) * s i ≤ L + R := (hNs i).le.trans le_self_add
      have bm := bnd l hl0.le i _ _ _ (hHm i) (hVmb i) hnN w
      have bp := bnd l hl0.le i _ _ _ (hHp i) (hVpb i) hnM w
      have p1 : 0 ≤ |(Iic (h 0)).indicator Aw w * Bw w| := abs_nonneg _
      have p2 : 0 ≤ c * (|Bw w| * Real.exp (-(l * w))) := by positivity
      have p3 : 0 ≤ c * (|Aw w| * Real.exp (-(l * w))) := by positivity
      have p4 : 0 ≤ c * c * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w :=
        mul_nonneg (mul_nonneg hc0 hc0) (indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)
      rw [Real.norm_eq_abs, hD]
      dsimp only
      rcases le_or_gt w (h 0) with hw | hw
      · have e1 : Mi i w = Aw w := by
          have h0 : βm (((0 : ℕ) : ℝ≥0) * s i) = h 0 := by simp [hβm]
          have := scatter_of_le (s i) (√2) (b := fun k => βm (k * s i))
            (B := fun k => Vm (k * s i)) (N i) 0 (v := w) (by rw [h0]; exact hw)
          rw [hMi]
          dsimp only
          rw [this]
          simp [hVm, hAw]
        have e2 : Pi i w = Bw w := by
          have h0 : βp (((0 : ℕ) : ℝ≥0) * s i) = h 0 := by simp [hβp]
          have := scatter_of_le (s i) (√2) (b := fun k => βp (k * s i))
            (B := fun k => Vp (k * s i)) (M i) 0 (v := w) (by rw [h0]; exact hw)
          rw [hPi]
          dsimp only
          rw [this]
          simp [hVp, hBw]
        have e3 : Aw w * Bw w + Aw w * Bw w - Aw w * Bw w = Aw w * Bw w := by ring
        rw [e1, e2, e3, indicator_of_mem (mem_Iic.2 hw)] at *
        linarith
      · have e4 : Real.exp (-(l * w)) * Real.exp (-(l * w)) = Real.exp (-(2 * l) * w) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have q1 : |Mi i w * Bw w| ≤ c * (|Bw w| * Real.exp (-(l * w))) := by
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_right bm (abs_nonneg _)).trans_eq ?_
          rw [hc]
          ring
        have q2 : |Aw w * Pi i w| ≤ c * (|Aw w| * Real.exp (-(l * w))) := by
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left bp (abs_nonneg _)).trans_eq ?_
          rw [hc]
          ring
        have q3 : |Mi i w * Pi i w| ≤ c * c * Real.exp (-(2 * l) * w) := by
          rw [abs_mul, ← e4]
          refine (mul_le_mul bm bp (abs_nonneg _) ((abs_nonneg _).trans bm)).trans_eq ?_
          rw [hc]
          ring
        rw [indicator_of_mem (mem_Ioi.2 hw)]
        refine (abs_sub _ _).trans ?_
        have := abs_add_le (Mi i w * Bw w) (Aw w * Pi i w)
        linarith
    · filter_upwards [ae_tendsto_scatter hW hβmc hVmc hK0 hs0 hsz hL hTm hHm hVmb,
        ae_tendsto_scatter hW hβpc hVpc hK0 hs0 hsz hR hMs hHp hVpb] with w h1 h2
      exact ((h1.mul_const _).add (h2.const_mul _)).sub (h1.mul h2)
  simp only [hgrid] at hLlim
  exact tendsto_nhds_unique hLlim hRlim

end FiniteRangeExclusion.Tasep
