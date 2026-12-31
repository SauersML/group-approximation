/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.MoveOne

/-!
# Proposition 8.1 of chapter 1

The second moment of the difference of the costs from two sources changes by little when one source
moves by one step, unless many cells have a contact.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Explore

open PoissonContent

/-- **Proposition 8.1.** The contents `c` of the cells are independent, and `Law.glue c` is the
Poisson process (`PoissonContent.isPoisson`). The map is cut to the strip of width `N`, and `F c a`
is the cost from the point `(0, a)` to the right face. The constants depend on `μ` and `K` only. -/
theorem exists_move_one (μ K : ℝ) (μ1 : 1 ≤ μ) (K1 : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ,
    ∀ (E : Set ℂ → ℂ → ℂ → Prop), IsNetworkRule E → ∀ (N : ℕ), 0 < N → ∀ a b : ℤ,
      ENNReal.ofReal ((∫ c, (F E N μ K c a - F E N μ K c b) ^ 2 ∂P0)
          - ∫ c, (F E N μ K c (a + 1) - F E N μ K c b) ^ 2 ∂P0)
        ≤ ENNReal.ofReal C * ∑' L : ℕ, if j₀ + 2 ≤ L then
            ENNReal.ofReal (sa L ^ 5 * Real.exp (-(sc (L - 3) ^ 2 / 4)))
              * (contactInt E N μ K a b L + ENNReal.ofReal (sa L ^ 22))
          else 0 := by
  obtain ⟨CR, hCR, j₁, main⟩ := change_le
  obtain ⟨j₀, hj₁, price, hμ⟩ : ∃ j₀, j₁ ≤ j₀ ∧ 1000 * K ≤ sa j₀ ∧ μ ≤ sa j₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1000 * K + μ) (one_lt_two (α := ℝ))
    have big : 1000 * K + μ ≤ sa (max n j₁) := by
      have s1 : (2 : ℝ) ^ n ≤ sa n := by
        rw [sa_eq]
        have : (0 : ℝ) ≤ 2 ^ n := by positivity
        linarith
      exact hn.le.trans (s1.trans (sa_mono (le_max_left _ _)))
    exact ⟨max n j₁, le_max_right _ _, by linarith, by linarith⟩
  set C1 : ℝ := max (2 * CR) (Real.exp (sc (j₀ - 1) ^ 2 / 4)) with hC1
  have C10 : 0 < C1 := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨3600 * C1, by positivity, j₀, ?_⟩
  intro E hE N hN a b
  have valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩ := ⟨μ1, K1, Nat.cast_nonneg N⟩
  set B := window K a b with hB
  have typ := ae_typical hE valid
  have face : ∀ x : ℤ, (edge x).re = 0 := fun _ => rfl
  -- measurable versions of the events, jointly in the delay
  have ex : ∀ (q : ℤ × ℤ) (L : ℕ), ∃ D D' : Set (ℝ × Contents), MeasurableSet D ∧
      MeasurableSet D' ∧ ∀ p : ℝ × Contents, Connected ⟨E, Law.glue p.2, (N : ℝ), μ, K⟩ →
        (p ∈ D ↔ Contact ⟨E, Law.glue p.2, (N : ℝ), μ, K⟩ (pair a b p.1) (xc q) (sa L ^ 7)
          ((sa L ^ 7) ^ 6)) ∧
        (p ∈ D' ↔ Special ⟨E, Law.glue p.2, (N : ℝ), μ, K⟩ (pair a b p.1) (xc q)
          (sa L ^ 7)) := fun q L =>
    exists_measurable_contact PoissonContent.randomPoints hE valid (α := ℝ × Contents)
      measurable_snd (o₁ := edge a) (o₂ := edge b) (face a) (face b) (c₁ := fun _ => 0)
      (c₂ := fun p => p.1) measurable_const measurable_fst (xc q) (sa L ^ 7) ((sa L ^ 7) ^ 6)
  choose D D' Dm D'm hD using ex
  set Rg : ℤ × ℤ → ℕ → Set (ℝ × Contents) := fun q L =>
    {p | p.2 ∈ {c : Contents | Reg (Law.glue c) L q}} with hRg
  have Rm : ∀ q L, MeasurableSet (Rg q L) := fun q L =>
    ((measurableSet_in isPoisson0 L q).inter (measurableSet_out isPoisson0 L q)).preimage
      measurable_snd
  set Cm : ℤ × ℤ → ℕ → ℝ → ℝ≥0∞ := fun q L t => P0 (Prod.mk t ⁻¹' (Rg q L ∩ D q L)) with hCm
  set Sm : ℤ × ℤ → ℕ → ℝ → ℝ≥0∞ := fun q L t => P0 (Prod.mk t ⁻¹' (D' q L)) with hSm
  have Cmm : ∀ q L, Measurable (Cm q L) := fun q L =>
    measurable_measure_prodMk_left ((Rm q L).inter (Dm q L))
  have Smm : ∀ q L, Measurable (Sm q L) := fun q L => measurable_measure_prodMk_left (D'm q L)
  have Ceq : ∀ q L t, Cm q L t = P0 {c | Reg (Law.glue c) L q ∧
      Contact (mapOf E N μ K (Law.glue c)) (pair a b t) (xc q) (sa L ^ 7)
        ((sa L ^ 7) ^ 6)} := by
    intro q L t
    refine measure_congr ?_
    filter_upwards [typ] with c tc
    exact and_congr Iff.rfl (hD q L (t, c) tc.1).1
  have trace : ∀ q L t, P0 {c | Trace (mapOf E N μ K (Law.glue c)) (pair a b t) L q}
      ≤ Cm q L t + Sm q L t := by
    intro q L t
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [typ] with c tc
    rintro ⟨reg, contact | special⟩
    · exact Or.inl ⟨reg, (hD q L (t, c) tc.1).1.2 contact⟩
    · exact Or.inr ((hD q L (t, c) tc.1).2.2 special)
  -- the coefficient of a cell and a scale
  set k : ℤ × ℤ → ℕ → ℝ≥0∞ := fun q L =>
    if (0 ≤ q.1 ∧ q.1 < N) ∧ j₀ + 2 ≤ L then
      ENNReal.ofReal (sa L ^ 5) * (2 * weight CR j₀ L) else 0 with hk
  set H : ℝ → ℝ≥0∞ := fun t => ∑' q, ∑' L, k q L * (Cm q L t + Sm q L t) with hH
  have bound : ∀ᵐ t : ℝ, ENNReal.ofReal (change E N μ K a b t) ≤ H t := by
    filter_upwards [ae_tie hE valid a b] with t tie
    refine (main E hE N hN μ K valid j₀ hj₁ price hμ a b t tie).trans ?_
    refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun L => ?_
    simp only [hk]
    split
    · simp only [mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (trace q L t) _) _) _
    · exact zero_le
  -- the integral of the bound
  have Hm : ∀ q L, Measurable fun t => k q L * (Cm q L t + Sm q L t) :=
    fun q L => ((Cmm q L).add (Smm q L)).const_mul _
  have intH : ∫⁻ t in Icc (-B) B, H t
      = ∑' L, ∑' q, k q L * ((∫⁻ t in Icc (-B) B, Cm q L t)
          + ∫⁻ t in Icc (-B) B, Sm q L t) := by
    rw [hH, lintegral_tsum fun q => (measurable_series fun L => Hm q L).aemeasurable,
      ENNReal.tsum_comm]
    refine tsum_congr fun q => ?_
    rw [lintegral_tsum fun L => (Hm q L).aemeasurable]
    refine tsum_congr fun L => ?_
    rw [lintegral_const_mul _ (f := fun t => Cm q L t + Sm q L t) ((Cmm q L).add (Smm q L)),
      lintegral_add_left (Cmm q L)]
  -- the exceptional case
  set cell : ℤ × ℤ → ℕ → ℤ → ℝ≥0∞ := fun q L x =>
    if dist (edge x) (xc q) ≤ sa L ^ 7 then 1 else 0 with hcell
  have special : ∀ q L, ∫⁻ t in Icc (-B) B, Sm q L t
      ≤ ENNReal.ofReal (2 * sa L ^ 7) * (cell q L a + cell q L b) := by
    intro q L
    set h := sa L ^ 7 with hh
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [hSm, ← Measure.prod_apply (D'm q L), Measure.prod_apply_symm (D'm q L)]
    refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2 * h)
      * (cell q L a + cell q L b)) ?_) (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [typ] with c tc
    set dd := d (mapOf E N μ K (Law.glue c)) (edge a) (edge b) with hdd
    have sub : (fun t => (t, c)) ⁻¹' D' q L
        ⊆ (if dist (edge a) (xc q) ≤ h then Icc (-dd - h) (-dd + h) else ∅)
          ∪ (if dist (edge b) (xc q) ≤ h then Icc (dd - h) (dd + h) else ∅) := by
      intro t ht
      have s := (hD q L (t, c) tc.1).2.1 ht
      rcases s with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · left
        change dist (edge a) (xc q) ≤ h at s2
        change |0 - t - dd| ≤ h at s1
        rw [if_pos s2]
        rw [abs_le] at s1
        exact ⟨by linarith, by linarith⟩
      · right
        change dist (edge b) (xc q) ≤ h at s2
        change |t - 0 - dd| ≤ h at s1
        rw [if_pos s2]
        rw [abs_le] at s1
        exact ⟨by linarith, by linarith⟩
    have len : ∀ (P : Prop) [Decidable P] (x : ℝ),
        volume (if P then Icc (x - h) (x + h) else ∅)
          = ENNReal.ofReal (2 * h) * if P then 1 else 0 := by
      intro P _ x
      split
      · rw [Real.volume_Icc, mul_one]
        congr 1
        ring
      · rw [measure_empty, mul_zero]
    refine (measure_mono sub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
    rw [len, len, mul_add]
  have count : ∀ (L : ℕ) (x : ℤ), ∑' q, cell q L x
      ≤ ENNReal.ofReal (225 * (sa L ^ 7) ^ 2) := by
    intro L x
    set h := sa L ^ 7 with hh
    have h1 : 1 ≤ h := one_le_pow₀ (one_le_sa L)
    set s := nbr (Law.tileOf (edge x)) (h + 3) with hs
    have out : ∀ q ∉ s, cell q L x = 0 := by
      intro q qs
      refine if_neg fun c => qs (mem_nbr.2 ?_)
      have d1 := dist_le_of_csq (tile_subset_csq (Law.tileOf (edge x))
        (show edge x ∈ Law.tile (Law.tileOf (edge x)) from rfl))
      have d2 := dist_triangle (xc q) (edge x) (xc (Law.tileOf (edge x)))
      rw [dist_comm (xc q) (edge x)] at d2
      linarith
    rw [tsum_eq_sum out]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun q _ => ?_).trans ?_
    · simp only [hcell]
      split
      exacts [le_rfl, zero_le]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((card_nbr_le _ (by linarith)).trans ?_)
    have le : 2 * (h + 3) + 7 ≤ 15 * h := by linarith
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (h + 3) + 7) le 2
    linarith [show (15 * h) ^ 2 = 225 * h ^ 2 by ring]
  -- the sum over the cells at one scale
  have scale : ∀ L, ∑' q, k q L * ((∫⁻ t in Icc (-B) B, Cm q L t)
        + ∫⁻ t in Icc (-B) B, Sm q L t)
      ≤ if j₀ + 2 ≤ L then
          ENNReal.ofReal (1800 * C1)
            * (ENNReal.ofReal (sa L ^ 5 * Real.exp (-(sc (L - 3) ^ 2 / 4)))
              * (contactInt E N μ K a b L + ENNReal.ofReal (sa L ^ 22)))
        else 0 := by
    intro L
    split
    swap
    · rename_i c
      refine le_of_eq (ENNReal.tsum_eq_zero.2 fun q => ?_)
      simp only [hk]
      rw [if_neg (fun h => c h.2), zero_mul]
    rename_i c
    set h := sa L ^ 7 with hh
    have h1 : 1 ≤ h := one_le_pow₀ (one_le_sa L)
    set strip : ℤ × ℤ → Prop := fun q => 0 ≤ q.1 ∧ q.1 < N with hstrip
    have s5 : 0 ≤ sa L ^ 5 := pow_nonneg (le_trans zero_le_one (one_le_sa L)) _
    set e := Real.exp (-(sc (L - 3) ^ 2 / 4)) with he
    have wle : weight CR j₀ L ≤ ENNReal.ofReal (C1 * e) := by
      unfold weight
      split
      · rename_i eq
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have l3 : L - 3 = j₀ - 1 := by omega
        have one : Real.exp (sc (j₀ - 1) ^ 2 / 4) * e = 1 := by
          rw [he, l3, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [← one]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have each : ∀ q, k q L * ((∫⁻ t in Icc (-B) B, Cm q L t) + ∫⁻ t in Icc (-B) B, Sm q L t)
        ≤ ENNReal.ofReal (sa L ^ 5) * (2 * ENNReal.ofReal (C1 * e))
          * ((if strip q then ∫⁻ t in Icc (-B) B, Cm q L t else 0)
            + ENNReal.ofReal (2 * h) * (cell q L a + cell q L b)) := by
      intro q
      simp only [hk]
      by_cases sq : strip q
      · rw [if_pos (show (0 ≤ q.1 ∧ q.1 < N) ∧ j₀ + 2 ≤ L from ⟨sq, c⟩), if_pos sq]
        exact mul_le_mul' (mul_le_mul_right (mul_le_mul_right wle _) _)
          (add_le_add le_rfl (special q L))
      · rw [if_neg (fun h => sq h.1), zero_mul]
        exact zero_le
    refine (ENNReal.tsum_le_tsum each).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add]
    have J : ∑' q, (if strip q then ∫⁻ t in Icc (-B) B, Cm q L t else 0)
        = contactInt E N μ K a b L := by
      unfold contactInt
      rw [← hB, lintegral_tsum]
      · refine tsum_congr fun q => ?_
        by_cases sq : strip q
        · rw [if_pos sq]
          refine lintegral_congr fun t => ?_
          simp only [if_pos (show 0 ≤ q.1 ∧ q.1 < N from sq)]
          exact Ceq q L t
        · rw [if_neg sq]
          refine (lintegral_zero.symm.trans (lintegral_congr fun t => ?_))
          simp only [if_neg (show ¬ (0 ≤ q.1 ∧ q.1 < N) from sq)]
      · intro q
        by_cases sq : strip q
        · refine (Cmm q L).aemeasurable.congr (ae_of_all _ fun t => ?_)
          simp only [if_pos (show 0 ≤ q.1 ∧ q.1 < N from sq)]
          exact Ceq q L t
        · refine (measurable_const : Measurable fun _ : ℝ => (0 : ℝ≥0∞)).aemeasurable.congr
            (ae_of_all _ fun t => ?_)
          simp only [if_neg (show ¬ (0 ≤ q.1 ∧ q.1 < N) from sq)]
    have Sp : ENNReal.ofReal (2 * h) * (∑' q, cell q L a + ∑' q, cell q L b)
        ≤ ENNReal.ofReal (900 * sa L ^ 22) := by
      refine (mul_le_mul_right (add_le_add (count L a) (count L b)) _).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have p : sa L ^ 21 ≤ sa L ^ 22 := pow_le_pow_right₀ (one_le_sa L) (by norm_num)
      have e3 : h ^ 3 = sa L ^ 21 := by rw [hh, ← pow_mul]
      have e4 : 2 * h * (225 * h ^ 2 + 225 * h ^ 2) = 900 * h ^ 3 := by ring
      rw [← hh, e4, e3]
      linarith
    rw [J]
    refine (mul_le_mul_right (add_le_add le_rfl Sp) _).trans ?_
    have s22 : 0 ≤ sa L ^ 22 := pow_nonneg (le_trans zero_le_one (one_le_sa L)) _
    have nine : contactInt E N μ K a b L + ENNReal.ofReal (900 * sa L ^ 22)
        ≤ 900 * (contactInt E N μ K a b L + ENNReal.ofReal (sa L ^ 22)) := by
      rw [mul_add, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact add_le_add (le_mul_of_one_le_left' (by norm_num)) le_rfl
    refine (mul_le_mul_right nine _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1800), ENNReal.ofReal_mul C10.le,
      ENNReal.ofReal_mul s5, ENNReal.ofReal_ofNat]
    ring
  -- assembly
  obtain ⟨int, eq⟩ := integral_change hE valid a b
  have two : (∫ c, (F E N μ K c a - F E N μ K c b) ^ 2 ∂P0)
      - ∫ c, (F E N μ K c (a + 1) - F E N μ K c b) ^ 2 ∂P0
        = 2 * ∫ t in Ioc (-B) B, change E N μ K a b t := by
    rw [eq]
    ring
  have le : ENNReal.ofReal (∫ t in Ioc (-B) B, change E N μ K a b t)
      ≤ ∫⁻ t in Icc (-B) B, H t := by
    have pos := int.pos_part
    refine (ENNReal.ofReal_le_ofReal (integral_mono int pos fun t => le_max_left _ _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal pos (ae_of_all _ fun t => le_max_right _ _)]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_of_ae bound] with t ht
    refine le_trans (le_of_eq ?_) ht
    rcases le_total (change E N μ K a b t) 0 with c | c
    · rw [max_eq_right c, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos c]
    · rw [max_eq_left c]
  rw [two, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine (mul_le_mul_right (le.trans (intH.le.trans (ENNReal.tsum_le_tsum scale))) 2).trans
    (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun L => ?_
  split
  · rw [← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [mul_zero, mul_zero]

end Explore
end ProximityRoutesKPZ
