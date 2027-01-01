/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Energy.BoxRule

/-!
# Energy of the growth rule in a box

`energy_bound` is the statement `EnergyBound` of the frame: the energy that the forward function
spends in the flips at the inner sites is at most twice its variance at the end, and the same holds
for the backward function.  The only input is that the sums converge (`Converges`).

`flipForm N a b F F` is the energy of `Energy/Statement.lean`, as a real number (`flipForm_self`).
The forward function belongs to the rates `1 + c` and `c`, the backward function to `c` and `1 + c`;
in both cases the two rates add up to at least one.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped ENNReal

namespace FiniteRangeExclusion.Growth

variable {N m : ℕ} {a b p q k : ℝ}

theorem flipDiff_sq (y : ℤ) (F : Front → ℝ) (h : Front) :
    flipDiff y F h * flipDiff y F h = (F (h.flip y) - F h) ^ 2 := by
  unfold flipDiff
  by_cases hv : h.Valley y
  · have e1 : h.up y = h.flip y := if_pos hv
    have e2 : h.down y = h := if_neg (Front.not_peak_of_valley hv)
    rw [e1, e2]
    ring
  · have e1 : h.up y = h := if_neg hv
    by_cases hp : h.Peak y
    · have e2 : h.down y = h.flip y := if_pos hp
      rw [e1, e2]
      ring
    · have e2 : h.down y = h := if_neg hp
      rw [e1, e2, Front.flip_eq_self hv hp]
      ring

/-- The form of the flips on the diagonal. -/
theorem flipForm_self (N : ℕ) (a b : ℝ) (F : Front → ℝ) : flipForm N a b F F =
    ∑ y : Inner N, (Energy.mass (boxWeight N a b) fun h ↦ (F (h.flip y) - F h) ^ 2).toReal := by
  refine sum_congr rfl fun y _ ↦ ?_
  unfold Energy.mass
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  refine tsum_congr fun h ↦ ?_
  rw [flipDiff_sq,
    ENNReal.toReal_ofReal (mul_nonneg (Front.boxWeight_nonneg N a b h) (sq_nonneg _))]

theorem flipForm_self_nonneg (N : ℕ) (a b : ℝ) (F : Front → ℝ) : 0 ≤ flipForm N a b F F := by
  rw [flipForm_self]
  exact sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem ofReal_flipForm_le (N : ℕ) (a b : ℝ) (F : Front → ℝ) :
    ENNReal.ofReal (flipForm N a b F F) ≤
      Energy.energy (boxWeight N a b) (fun (y : Inner N) h ↦ h.flip y) F := by
  rw [flipForm_self, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  exact sum_le_sum fun y _ ↦ ENNReal.ofReal_toReal_le

theorem measurable_flipForm {I : Type*} [Fintype I] (R : Rings Front I) (N : ℕ) (a b : ℝ)
    {G : Front → ℝ} {M : ℝ} (hG : ∀ h, |G h| ≤ M) :
    Measurable fun s ↦ flipForm N a b (R.semi s G) (R.semi s G) := by
  have h0 : ∀ h, Continuous fun s ↦ R.semi s G h := fun h ↦
    continuous_iff_continuousAt.2 fun s ↦
      (Rings.hasDerivAt_semi (Rings.tame_of_bounded hG) s h).continuousAt
  have e : (fun s ↦ flipForm N a b (R.semi s G) (R.semi s G)) = fun s ↦ ∑ y : Inner N,
      (Energy.mass (boxWeight N a b)
        fun h ↦ (R.semi s G (h.flip y) - R.semi s G h) ^ 2).toReal :=
    funext fun s ↦ flipForm_self N a b _
  rw [e]
  exact Finset.measurable_sum _ fun y _ ↦ (Energy.measurable_mass (countable_boxWeight N a b)
    fun h ↦ (((h0 _).sub (h0 h)).pow 2).measurable).ennreal_toReal

/-- The bound for one rule in the box, with real numbers. -/
theorem flipForm_bound (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (hpq : 1 ≤ p + q)
    {t : ℝ} (ht : 0 ≤ t) {G : Front → ℝ} (hG : ∀ h, 0 ≤ G h ∧ G h ≤ 1)
    (hS : Summable fun h ↦ boxWeight N a b h *
      ((boxRule N m a b p q k).semi t G h * (1 - (boxRule N m a b p q k).semi t G h))) :
    IntervalIntegrable (fun s ↦ flipForm N a b ((boxRule N m a b p q k).semi s G)
      ((boxRule N m a b p q k).semi s G)) volume 0 t ∧
    ∫ s in (0 : ℝ)..t, Real.exp ((p - q) * cornerRate a b * (t - s)) *
        flipForm N a b ((boxRule N m a b p q k).semi s G) ((boxRule N m a b p q k).semi s G) ≤
      2 * ∑' h, boxWeight N a b h *
        ((boxRule N m a b p q k).semi t G h * (1 - (boxRule N m a b p q k).semi t G h)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = boxRule N m a b p q k := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (p - q) * cornerRate a b := ⟨_, rfl⟩
  have hg := growsAt_boxRule (k := k) hN m a b hp hq hk
  have hf := hasFlips_boxRule N m a b hp hq hk
  rw [← hR, ← hlam] at hg
  rw [← hR] at hf hS ⊢
  rw [← hlam]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s =
      Real.exp (lam * (t - s)) * flipForm N a b (R.semi s G) (R.semi s G) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W =
      ∑' h, boxWeight N a b h * (R.semi t G h * (1 - R.semi t G h)) := ⟨_, rfl⟩
  have hφ' : φ = fun s ↦
      Real.exp (lam * (t - s)) * flipForm N a b (R.semi s G) (R.semi s G) := funext hφ
  have hV := Rings.semi_mem hg.rates ht hG
  have hW1 : ∀ h, 0 ≤ boxWeight N a b h * (R.semi t G h * (1 - R.semi t G h)) := fun h ↦
    mul_nonneg (hg.nonneg h) (mul_nonneg (hV h).1 (sub_nonneg.2 (hV h).2))
  have hW0 : 0 ≤ 2 * W := by
    rw [hW]
    exact mul_nonneg zero_le_two (tsum_nonneg hW1)
  have φ0 : ∀ s, 0 ≤ φ s := fun s ↦ by
    rw [hφ]
    exact mul_nonneg (Real.exp_pos _).le (flipForm_self_nonneg N a b _)
  have hexp : Continuous fun s ↦ Real.exp (lam * (t - s)) := by fun_prop
  have φm : Measurable φ := by
    rw [hφ']
    exact hexp.measurable.mul
      (measurable_flipForm R N a b fun h ↦ Energy.abs_le_one_of_mem (hG h))
  have hmass : 2 * Energy.mass (boxWeight N a b) (fun h ↦ R.semi t G h - R.semi t G h ^ 2) =
      ENNReal.ofReal (2 * W) := by
    have e : Energy.mass (boxWeight N a b) (fun h ↦ R.semi t G h - R.semi t G h ^ 2) =
        ENNReal.ofReal W := by
      rw [hW, ENNReal.ofReal_tsum_of_nonneg hW1 hS]
      refine tsum_congr fun h ↦ ?_
      congr 1
      ring
    rw [e, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hb : ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (φ s) ≤ ENNReal.ofReal (2 * W) := by
    obtain ⟨E, hE⟩ : ∃ E, E = ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (Real.exp (lam * (t - s))) *
        Energy.energy (boxWeight N a b) (fun (y : Inner N) h ↦ h.flip y) (R.semi s G) := ⟨_, rfl⟩
    have h1 : ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (φ s) ≤ E := by
      rw [hE]
      refine lintegral_mono fun s ↦ ?_
      rw [hφ, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' le_rfl (ofReal_flipForm_le N a b _)
    have h2 := Energy.energyBound (countable_boxWeight N a b) hg hf G hG t ht
    rw [← hE, hmass] at h2
    calc ∫⁻ s in Set.Icc 0 t, ENNReal.ofReal (φ s) ≤ 1 * E := by rwa [one_mul]
      _ ≤ ENNReal.ofReal (p + q) * E := mul_le_mul' (ENNReal.one_le_ofReal.2 hpq) le_rfl
      _ ≤ _ := h2
  have hint : IntegrableOn φ (Set.Icc 0 t) :=
    ⟨φm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall φ0)).2
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hφi : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hint.mono_set Set.Ioc_subset_Icc_self)
  constructor
  · have hexp' : Continuous fun s ↦ Real.exp (-(lam * (t - s))) := by fun_prop
    have h1 := hφi.continuousOn_mul hexp'.continuousOn
    have e : (fun s ↦ Real.exp (-(lam * (t - s))) * φ s) =
        fun s ↦ flipForm N a b (R.semi s G) (R.semi s G) := by
      funext s
      rw [hφ, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [e] at h1
    exact h1
  · rw [← hφ', ← hW, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      ← ENNReal.ofReal_le_ofReal_iff hW0,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall φ0)]
    exact hb

/-- The variance at the end is summable. -/
theorem summable_variance (hC : Converges) (hab : |a - b| ≤ 1 / 2) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) {t D : ℝ} (ht : 0 ≤ t) {G : Front → ℝ} (hG : Rising D G) :
    Summable fun h ↦ boxWeight N a b h *
      ((boxRule N m a b p q k).semi t G h * (1 - (boxRule N m a b p q k).semi t G h)) := by
  have h1 := hG.semi (N := N) (m := m) (a := a) (b := b) (r := p + q + k) hp (by linarith) hq
    (by linarith) hk (by linarith) ht
  have hw := Front.boxWeight_nonneg N a b
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h)
    (mul_nonneg (h1.nonneg h) (sub_nonneg.2 (h1.le_one h)))) (fun h ↦ ?_) (hC N a b _ _ hab h1)
  have h2 : isUp h = 0 ∨ isUp h = 1 := by
    unfold isUp
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h3 := Energy.sub_sq_le (u := (boxRule N m a b p q k).semi t G h) h2
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h3) (hw h)
  ring

/-- **Energy in the box**, forwards and backwards in time. -/
theorem energy_bound (hC : Converges) : EnergyBound := by
  intro N m a b c k t D G hN hab hc hk ht hG
  have hG' : ∀ h, 0 ≤ G h ∧ G h ≤ 1 := fun h ↦ ⟨hG.nonneg h, hG.le_one h⟩
  have hc' : 0 ≤ 1 + c := by linarith
  constructor
  · have h1 := flipForm_bound (m := m) hN hc' hc hk (by linarith) ht hG'
      (summable_variance (N := N) (m := m) hC hab hc' hc hk ht hG)
    have e : (1 + c - c) * cornerRate a b = cornerRate a b := by ring
    rw [e] at h1
    exact h1
  · have h1 := flipForm_bound (m := m) hN hc hc' hk (by linarith) ht hG'
      (summable_variance (N := N) (m := m) hC hab hc hc' hk ht hG)
    refine ⟨h1.1, ?_⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, ∀ s, Φ s = flipForm N a b
        ((growBack N m a b c k).semi s G) ((growBack N m a b c k).semi s G) := ⟨_, fun _ ↦ rfl⟩
    have e : ∀ s, Real.exp (cornerRate a b * s) * Φ s = Real.exp (cornerRate a b * t) *
        (Real.exp ((c - (1 + c)) * cornerRate a b * (t - s)) * Φ s) := by
      intro s
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h2 := mul_le_mul_of_nonneg_left h1.2 (Real.exp_pos (cornerRate a b * t)).le
    rw [← intervalIntegral.integral_const_mul, mul_left_comm] at h2
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s _ ↦ ?_)) h2
    have e' := e s
    rw [hΦ] at e'
    exact e'

end FiniteRangeExclusion.Growth
