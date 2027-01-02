/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.FirstCell
public import FiniteRangeExclusion.Tasep.Process
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# TASEP with finitely many particles is a last passage model

The last particle has made fewer than `m` jumps at time `t` with the probability that the last
passage value of its region is larger than `t` (Rost).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Finset Filter
open scoped Topology ENNReal Nat

namespace FiniteRangeExclusion.Tasep

open Growth

variable {m n : ℕ}

/-- The probability that the last passage value of the region left by `e` is larger than `t`. -/
noncomputable def lppTail (m : ℕ) (e : Fin n → ℕ) (t : ℝ) : ℝ :=
  (weightLaw m n).real {ω | t < gE m e ω m n}

theorem lppTail_nonneg (e : Fin n → ℕ) (t : ℝ) : 0 ≤ lppTail m e t := measureReal_nonneg

theorem lppTail_le_one (e : Fin n → ℕ) (t : ℝ) : lppTail m e t ≤ 1 := by
  have := isProbabilityMeasure_weightLaw m n
  exact measureReal_le_one

theorem antitone_lppTail (e : Fin n → ℕ) : Antitone (lppTail m e) := by
  intro a b h
  have := isProbabilityMeasure_weightLaw m n
  exact measureReal_mono fun ω hω => lt_of_le_of_lt h hω

theorem ae_gE_nonneg {e : Fin n → ℕ} (he : Valid m e) :
    ∀ᵐ ω ∂weightLaw m n, 0 ≤ gE m e ω m n := by
  filter_upwards [ae_nonneg_weight] with ω hω
  exact (gE_shift (ω := ω) (ω' := ω) he (le_refl (0 : ℝ)) hω (fun c => by simp) m le_rfl n le_rfl).1

theorem lppTail_of_neg {e : Fin n → ℕ} (he : Valid m e) {t : ℝ} (ht : t < 0) :
    lppTail m e t = 1 := by
  have := isProbabilityMeasure_weightLaw m n
  have h : {ω : LWeights m n | t < gE m e ω m n} =ᵐ[weightLaw m n] Set.univ := by
    refine eventuallyEq_univ.2 ?_
    filter_upwards [ae_gE_nonneg he] with ω hω
    exact lt_of_lt_of_le ht hω
  unfold lppTail
  rw [measureReal_congr h, probReal_univ]

theorem lppTail_of_done {e : Fin n → ℕ} (h : ∀ j, e j = m) {t : ℝ} (ht : 0 ≤ t) :
    lppTail m e t = 0 := by
  have : {ω : LWeights m n | t < gE m e ω m n} = ∅ := by
    ext ω
    simp [gE_eq_zero_of_done h, not_lt.2 ht]
  unfold lppTail
  rw [this, measureReal_empty]

theorem card_cornerCells (e : Fin n → ℕ) (f : Fin n → ℝ) :
    ∑ c ∈ cornerCells m e, f c.2 = ∑ j ∈ corners m e, f j := by
  refine sum_nbij (fun c => c.2) (fun c hc => ?_) (fun a ha b hb h => ?_) (fun j hj => ?_)
    fun _ _ => rfl
  · exact (mem_filter.1 hc).2.1
  · have ha' := (mem_filter.1 ha).2.2
    have hb' := (mem_filter.1 hb).2.2
    have h' : a.2 = b.2 := h
    exact Prod.ext (Fin.ext (by rw [ha', hb', h'])) h'
  · have hj' : j ∈ corners m e := hj
    have hm : e j < m := (mem_filter.1 hj').2.1
    exact ⟨(⟨e j, hm⟩, j), mem_filter.2 ⟨mem_univ _, hj', rfl⟩, rfl⟩

set_option maxHeartbeats 1600000 in
theorem lppTail_integral {e : Fin n → ℕ} (he : Valid m e) (hA : (cornerCells m e).Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    lppTail m e t = Real.exp (-((cornerCells m e).card * t))
      * (1 + ∑ c ∈ cornerCells m e, ∫ u in (0 : ℝ)..t,
          Real.exp ((cornerCells m e).card * u) * lppTail m (advance e c.2) u) := by
  have := isProbabilityMeasure_weightLaw m n
  set k : ℝ := ((cornerCells m e).card : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast hA.card_pos
  set F : Fin m × Fin n → ℝ → ℝ :=
    fun c s => Real.exp (-(k * s)) * lppTail m (advance e c.2) (t - s) with hF
  have hFm : ∀ c, Measurable (F c) := fun c =>
    (by fun_prop : Measurable fun s : ℝ => Real.exp (-(k * s))).mul
      ((antitone_lppTail _).measurable.comp (measurable_const.sub measurable_id))
  have hF0 : ∀ c s, 0 ≤ F c s := fun c s =>
    mul_nonneg (Real.exp_pos _).le (lppTail_nonneg _ _)
  have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(k * s))) (Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hk0
  have hFi : ∀ c, IntegrableOn (F c) (Ioi 0) := by
    intro c
    refine Integrable.mono' hexp (hFm c).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (hF0 c s)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (lppTail_le_one _ _)
  have hset : ∀ (f : Fin n → ℕ) (a : ℝ),
      ∫⁻ ω, (Ioi a).indicator (1 : ℝ → ℝ≥0∞) (gE m f ω m n) ∂weightLaw m n
        = ENNReal.ofReal (lppTail m f a) := by
    intro f a
    have hs : MeasurableSet {ω : LWeights m n | a < gE m f ω m n} :=
      measurableSet_lt measurable_const (measurable_gE f m n)
    have e1 : (fun ω => (Ioi a).indicator (1 : ℝ → ℝ≥0∞) (gE m f ω m n))
        = {ω : LWeights m n | a < gE m f ω m n}.indicator 1 := by
      funext ω
      simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_ofPred_eq, Pi.one_apply]
    rw [e1, lintegral_indicator_one hs]
    exact (ofReal_measureReal (measure_ne_top _ _)).symm
  have main : lppTail m e t = ∑ c ∈ cornerCells m e, ∫ s in Ioi (0 : ℝ), F c s := by
    have h := lintegral_gE he
      (measurable_one.indicator measurableSet_Ioi :
        Measurable ((Ioi t).indicator (1 : ℝ → ℝ≥0∞))) hA
    rw [hset] at h
    have hterm : ∀ c : Fin m × Fin n, (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(k * s)))
          * ∫⁻ ω, (Ioi t).indicator (1 : ℝ → ℝ≥0∞) (s + gE m (advance e c.2) ω m n)
              ∂weightLaw m n)
        = ENNReal.ofReal (∫ s in Ioi (0 : ℝ), F c s) := by
      intro c
      rw [ofReal_integral_eq_lintegral_ofReal (hFi c) (ae_of_all _ (hF0 c))]
      refine lintegral_congr fun s => ?_
      have e1 : ∀ ω : LWeights m n,
          (Ioi t).indicator (1 : ℝ → ℝ≥0∞) (s + gE m (advance e c.2) ω m n)
            = (Ioi (t - s)).indicator 1 (gE m (advance e c.2) ω m n) := by
        intro ω
        simp only [Set.indicator_apply, Set.mem_Ioi, sub_lt_iff_lt_add', Pi.one_apply]
      simp only [e1, hset]
      rw [hF, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [← hk, hterm] at h
    have hnn : ∀ c ∈ cornerCells m e, 0 ≤ ∫ s in Ioi (0 : ℝ), F c s := fun c _ =>
      integral_nonneg (hF0 c)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (lppTail_nonneg _ _) (sum_nonneg hnn)).1 h
  have split : ∀ c ∈ cornerCells m e, ∫ s in Ioi (0 : ℝ), F c s
      = Real.exp (-(k * t)) * (∫ u in (0 : ℝ)..t,
          Real.exp (k * u) * lppTail m (advance e c.2) u) + Real.exp (-(k * t)) / k := by
    intro c hc
    have hcj : c.2 ∈ corners m e := (mem_filter.1 hc).2.1
    have hv := valid_advance he hcj
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((hFi c).mono_set Ioc_subset_Ioi_self)
      ((hFi c).mono_set (Ioi_subset_Ioi ht))]
    have tail : ∫ s in Ioi t, F c s = Real.exp (-(k * t)) / k := by
      have e1 : ∫ s in Ioi t, F c s = ∫ s in Ioi t, Real.exp (-k * s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have : t - s < 0 := by
          have := Set.mem_Ioi.1 hs
          linarith
        simp only [hF, lppTail_of_neg hv this, mul_one, neg_mul]
      rw [e1, integral_exp_mul_Ioi (neg_lt_zero.2 hk0), neg_div_neg_eq, neg_mul]
    have head : ∫ s in Ioc 0 t, F c s = Real.exp (-(k * t))
        * ∫ u in (0 : ℝ)..t, Real.exp (k * u) * lppTail m (advance e c.2) u := by
      rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_const_mul]
      have h := intervalIntegral.integral_comp_sub_left
        (fun u => Real.exp (-(k * t)) * (Real.exp (k * u) * lppTail m (advance e c.2) u))
        t (a := 0) (b := t)
      rw [sub_self, sub_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hF]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [head, tail]
  rw [main, sum_congr rfl split, sum_add_distrib, sum_const, nsmul_eq_mul, ← hk, mul_add,
    mul_one, mul_sum, add_comm]
  congr 1
  field_simp

theorem intervalIntegrable_exp_lppTail (e : Fin n → ℕ) (k a b : ℝ) :
    IntervalIntegrable (fun u => Real.exp (k * u) * lppTail m e u) volume a b :=
  (antitone_lppTail e).intervalIntegrable.continuousOn_mul
    (by fun_prop : Continuous fun u : ℝ => Real.exp (k * u)).continuousOn

theorem continuousOn_lppTail (r : ℕ) : ∀ {e : Fin n → ℕ}, Valid m e → ∑ j, (m - e j) = r →
    ContinuousOn (lppTail m e) (Ici 0) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro e he hr
    by_cases hdone : ∀ j, e j = m
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht => lppTail_of_done hdone ht
    have hA := exists_corner he hdone
    refine ContinuousOn.congr ?_ fun t ht => lppTail_integral he hA ht
    refine (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-(((cornerCells m e).card : ℝ) * t))).continuousOn.mul
      (continuousOn_const.add (continuousOn_finsetSum _ fun c hc => ?_))
    have hcj : c.2 ∈ corners m e := (mem_filter.1 hc).2.1
    have hm : e c.2 < m := (mem_filter.1 hcj).2.1
    have hlt : ∑ j, (m - advance e c.2 j) < r := by
      rw [← hr]
      refine sum_lt_sum (fun j _ => ?_) ⟨c.2, mem_univ _, ?_⟩
      · unfold advance
        rcases eq_or_ne j c.2 with h | h
        · rw [h, Function.update_self]; omega
        · rw [Function.update_of_ne h]
      · unfold advance
        rw [Function.update_self]; omega
    have hc' := ih _ hlt (valid_advance he hcj) rfl
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun u => Real.exp ((cornerCells m e).card * u) * lppTail m (advance e c.2) u)
      (μ := volume) (a := 0) (b := t + 1)
      (by
        exact (intervalIntegrable_iff' enorm_ne_top).1 (intervalIntegrable_exp_lppTail _ _ _ _))
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at h
    refine (h t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun z hz => ?_⟩
    exact ⟨hz.2, le_of_lt hz.1⟩

theorem hasDerivAt_lppTail {e : Fin n → ℕ} (he : Valid m e) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lppTail m e)
      (∑ j ∈ corners m e, (lppTail m (advance e j) t - lppTail m e t)) t := by
  by_cases hdone : ∀ j, e j = m
  · have hc : corners m e = ∅ := by
      refine filter_false_of_mem fun j _ h => ?_
      rw [hdone j] at h
      exact lt_irrefl _ h.1
    rw [hc, sum_empty]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact lppTail_of_done hdone (le_of_lt hu)
  have hA := exists_corner he hdone
  set k : ℝ := ((cornerCells m e).card : ℝ) with hk
  set P : ℝ → ℝ := fun t => Real.exp (-(k * t))
    * (1 + ∑ c ∈ cornerCells m e, ∫ u in (0 : ℝ)..t,
        Real.exp (k * u) * lppTail m (advance e c.2) u) with hP
  have hPe : ∀ u, 0 ≤ u → lppTail m e u = P u := fun u hu => lppTail_integral he hA hu
  have hd : ∀ c ∈ cornerCells m e, HasDerivAt
      (fun t => ∫ u in (0 : ℝ)..t, Real.exp (k * u) * lppTail m (advance e c.2) u)
      (Real.exp (k * t) * lppTail m (advance e c.2) t) t := by
    intro c hc
    have hcj : c.2 ∈ corners m e := (mem_filter.1 hc).2.1
    have hcont := continuousOn_lppTail _ (valid_advance he hcj) rfl
    have hat : ContinuousAt (fun u => Real.exp (k * u) * lppTail m (advance e c.2) u) t :=
      (by fun_prop : Continuous fun u : ℝ => Real.exp (k * u)).continuousAt.mul
        (hcont.continuousAt (Ici_mem_nhds ht))
    refine intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_exp_lppTail _ _ _ _) ?_ hat
    exact ⟨Set.univ, univ_mem, ((by fun_prop : Measurable fun u : ℝ => Real.exp (k * u)).mul
      (antitone_lppTail _).measurable).aestronglyMeasurable⟩
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(k * t))) (Real.exp (-(k * t)) * -k) t := by
    have := ((hasDerivAt_id t).const_mul (-k)).exp
    simpa only [id_eq, mul_one, neg_mul] using this
  have h2 := h1.mul ((HasDerivAt.fun_sum hd).const_add 1)
  have hval : Real.exp (-(k * t)) * -k
        * (1 + ∑ c ∈ cornerCells m e, ∫ u in (0 : ℝ)..t,
            Real.exp (k * u) * lppTail m (advance e c.2) u)
      + Real.exp (-(k * t))
        * ∑ c ∈ cornerCells m e, Real.exp (k * t) * lppTail m (advance e c.2) t
      = ∑ j ∈ corners m e, (lppTail m (advance e j) t - lppTail m e t) := by
    have hee : Real.exp (-(k * t)) * Real.exp (k * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← card_cornerCells e (fun j => lppTail m (advance e j) t - lppTail m e t),
      sum_sub_distrib, sum_const, nsmul_eq_mul, ← hk, ← mul_sum, ← mul_assoc, hee, one_mul,
      hPe t ht.le, hP]
    ring
  rw [hval] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact hPe u (le_of_lt hu)

/-! ### The particles -/

/-- The number of cells done in each row, for the particles at `x` which started at `y`, when
the last particle is to make `m` jumps. -/
def eOf (y : Fin (n + 1) → ℤ) (m : ℕ) (x : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : ℕ :=
  min m (x j + (j : ℕ) - (y (Fin.last n) + n)).toNat

theorem gap_of_strictAnti {x : Fin (n + 1) → ℤ} (hx : StrictAnti x) {k l : Fin (n + 1)}
    (h : k ≤ l) : x l + ((l : ℕ) : ℤ) ≤ x k + (k : ℕ) := by
  have : Antitone fun i : Fin (n + 1) => x i + ((i : ℕ) : ℤ) := by
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    have := hx (Fin.castSucc_lt_succ (i := i))
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    omega
  exact this h

theorem valid_eOf (y : Fin (n + 1) → ℤ) (m : ℕ) {x : Fin (n + 1) → ℤ} (hx : StrictAnti x) :
    Valid m (eOf y m x) := by
  refine ⟨fun a b h => ?_, fun j => min_le_left _ _⟩
  have := gap_of_strictAnti hx h
  unfold eOf
  exact min_le_min le_rfl (Int.toNat_le_toNat (by omega))

theorem nonneg_of_ge {y x : Fin (n + 1) → ℤ} (hy : StrictAnti y) (hyx : y ≤ x)
    (j : Fin (n + 1)) : 0 ≤ x j + ((j : ℕ) : ℤ) - (y (Fin.last n) + n) := by
  have := gap_of_strictAnti hy (Fin.le_last j)
  have : y j ≤ x j := hyx j
  rw [Fin.val_last] at *
  omega

set_option maxHeartbeats 1600000 in
theorem eOf_move {y x : Fin (n + 1) → ℤ} (hy : StrictAnti y) (hx : StrictAnti x)
    (hyx : y ≤ x) (m : ℕ) (i : Fin (n + 1)) :
    eOf y m ((tasepRings (n + 1)).move i x)
      = if i ∈ corners m (eOf y m x) then advance (eOf y m x) i else eOf y m x := by
  set c : ℤ := y (Fin.last n) + n with hc
  have h0 : ∀ j : Fin (n + 1), 0 ≤ x j + ((j : ℕ) : ℤ) - c := fun j => nonneg_of_ge hy hyx j
  have hfree : StrictAnti (Function.update x i (x i + 1)) ↔ ∀ k < i, x i + 1 < x k := by
    constructor
    · intro h k hk
      have := h hk
      rwa [Function.update_self, Function.update_of_ne hk.ne] at this
    · intro h a b hab
      rcases eq_or_ne b i with rfl | hb
      · rw [Function.update_self, Function.update_of_ne hab.ne]
        exact h a hab
      · rw [Function.update_of_ne hb]
        rcases eq_or_ne a i with rfl | ha
        · rw [Function.update_self]
          have := hx hab
          omega
        · rw [Function.update_of_ne ha]
          exact hx hab
  have hcorner : i ∈ corners m (eOf y m x)
      ↔ StrictAnti (Function.update x i (x i + 1)) ∧ eOf y m x i < m := by
    rw [hfree]
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [and_comm]
    refine and_congr_left fun hm => ?_
    have hXi : eOf y m x i = (x i + ((i : ℕ) : ℤ) - c).toNat := by
      unfold eOf at hm ⊢
      rw [← hc] at hm ⊢
      omega
    constructor
    · intro h k hk
      have hi0 : 0 < (i : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hk)
      set p : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩ with hp
      have hpi : p < i := Fin.lt_def.2 (by simp only [hp]; omega)
      have hkp : k ≤ p := Fin.le_def.2 (by
        have := Fin.lt_def.1 hk
        simp only [hp]; omega)
      have h1 := h p hpi
      rw [hXi] at h1
      have h2 : eOf y m x p ≤ (x p + ((p : ℕ) : ℤ) - c).toNat := min_le_right _ _
      have h3 : x i + 1 < x p := by
        have := h0 i
        have := h0 p
        have hpv : (p : ℕ) = (i : ℕ) - 1 := rfl
        omega
      have h4 := gap_of_strictAnti hx hkp
      have h5 : (k : ℕ) ≤ (p : ℕ) := Fin.le_def.1 hkp
      omega
    · intro h k hk
      have hi0 : 0 < (i : ℕ) := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hk)
      set p : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩ with hp
      have hpi : p < i := Fin.lt_def.2 (by simp only [hp]; omega)
      have hkp : k ≤ p := Fin.le_def.2 (by
        have := Fin.lt_def.1 hk
        simp only [hp]; omega)
      have h1 := h p hpi
      have h4 := gap_of_strictAnti hx hkp
      have hpv : (p : ℕ) = (i : ℕ) - 1 := rfl
      have h5 : x i + ((i : ℕ) : ℤ) < x k + ((k : ℕ) : ℤ) := by omega
      have h2 := h0 i
      have h3 : (i : ℕ) > (k : ℕ) := Fin.lt_def.1 hk
      rw [hXi] at hm ⊢
      unfold eOf
      rw [← hc]
      omega
  by_cases h : StrictAnti (Function.update x i (x i + 1))
  · have hmv : (tasepRings (n + 1)).move i x = Function.update x i (x i + 1) := if_pos h
    rw [hmv]
    by_cases hm : eOf y m x i < m
    · rw [ite_eq_left (hcorner.2 ⟨h, hm⟩)]
      funext j
      unfold advance
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        have := h0 j
        unfold eOf at hm ⊢
        rw [← hc] at hm ⊢
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hj]
        unfold eOf
        rw [Function.update_of_ne hj]
    · rw [ite_eq_right (fun h' => hm (hcorner.1 h').2)]
      funext j
      rcases eq_or_ne j i with rfl | hj
      · have := h0 j
        unfold eOf at hm ⊢
        rw [← hc] at hm ⊢
        rw [Function.update_self]
        omega
      · unfold eOf
        rw [Function.update_of_ne hj]
  · have hmv : (tasepRings (n + 1)).move i x = x := if_neg h
    rw [hmv, ite_eq_right (fun h' => h (hcorner.1 h').1)]

theorem nonneg_tasepRings (N : ℕ) : (tasepRings N).Nonneg := fun _ => zero_le_one

theorem total_tasepRings (N : ℕ) : (tasepRings N).total = N := by
  unfold Rings.total
  simp [tasepRings]

theorem gen_tasepRings {N : ℕ} (g : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    (tasepRings N).gen g x = (∑ i, g ((tasepRings N).move i x)) - N * g x := by
  rw [Rings.gen_apply]
  have e : ∀ i, (tasepRings N).rate i = 1 := fun _ => rfl
  simp only [e, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- **TASEP is last passage percolation**. -/
theorem semi_tasep_eq_lppTail {y : Fin (n + 1) → ℤ} (hy : StrictAnti y) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (tasepRings (n + 1)).semi t
        (fun x => if x (Fin.last n) < y (Fin.last n) + m then 1 else 0) y
      = lppTail m (eOf y m y) t := by
  set R := tasepRings (n + 1) with hR
  set f : (Fin (n + 1) → ℤ) → ℝ :=
    fun x => if x (Fin.last n) < y (Fin.last n) + m then 1 else 0 with hf
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hfb : ∀ x, |f x| ≤ 1 := by
    intro x
    simp only [hf]
    split_ifs <;> simp
  have hft : R.Tame f := Rings.tame_of_bounded hfb
  set S : Set (Fin (n + 1) → ℤ) := {x | StrictAnti x ∧ y ≤ x} with hS
  have hmove : ∀ x ∈ S, ∀ i, R.move i x ∈ S := fun x hx i =>
    ⟨tasep_move_strictAnti i hx.1, hx.2.trans (tasep_move_le i x)⟩
  -- the particles
  have hw : ∀ x u, 0 ≤ u → Real.exp (N * u) * R.semi u f x
      = f x + ∫ v in (0 : ℝ)..u, Real.exp (N * v) * ∑ i, R.semi v f (R.move i x) := by
    intro x u hu
    have hcont : ∀ z, Continuous fun v => R.semi v f z := fun z =>
      continuous_iff_continuousAt.2 fun v => (Rings.hasDerivAt_semi hft v z).continuousAt
    have hder : ∀ v ∈ uIcc 0 u, HasDerivAt (fun v => Real.exp (N * v) * R.semi v f x)
        (Real.exp (N * v) * ∑ i, R.semi v f (R.move i x)) v := by
      intro v hv
      rw [uIcc_of_le hu] at hv
      have hbd : ∀ z, |R.semi v f z| ≤ 1 := fun z =>
        Rings.abs_semi_le (nonneg_tasepRings _) hv.1 hfb z
      have htm : R.Tame (R.semi v f) := Rings.tame_of_bounded hbd
      have h1 : HasDerivAt (fun h => R.semi h (R.semi v f) x) (R.gen (R.semi v f) x) 0 := by
        have h := Rings.hasDerivAt_semi htm 0 x
        have hgt : R.Tame (R.gen (R.semi v f)) := by
          refine Rings.tame_of_bounded (M := (n + 1 : ℕ) * 1 + (n + 1 : ℕ) * 1) fun z => ?_
          rw [hR, gen_tasepRings]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_card_nsmul univ _ 1 fun i _ => hbd _).trans ?_
            simp
          · rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hbd z) (Nat.cast_nonneg _)
        rwa [Rings.semi_zero hgt] at h
      have h2 : HasDerivAt (fun s => R.semi s f x) (R.gen (R.semi v f) x) v := by
        have h3 : HasDerivAt (fun s : ℝ => s - v) 1 v := (hasDerivAt_id v).sub_const v
        have h4 := HasDerivAt.comp v (h₂ := fun h => R.semi h (R.semi v f) x)
          (by rwa [sub_self]) h3
        rw [mul_one] at h4
        refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        have := congrFun (Rings.semi_add hft (s - v) v) x
        rw [sub_add_cancel] at this
        exact this
      have h5 : HasDerivAt (fun v : ℝ => Real.exp (N * v)) (Real.exp (N * v) * N) v := by
        have := ((hasDerivAt_id v).const_mul N).exp
        simpa only [id_eq, mul_one] using this
      refine (h5.mul h2).congr_deriv ?_
      rw [hR, gen_tasepRings, ← hR, ← hN]
      ring
    have hint : IntervalIntegrable
        (fun v => Real.exp (N * v) * ∑ i, R.semi v f (R.move i x)) volume 0 u :=
      ((by fun_prop : Continuous fun v : ℝ => Real.exp (N * v)).mul
        (continuous_finsetSum _ fun i _ => hcont _)).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [h, mul_zero, Real.exp_zero, one_mul, Rings.semi_zero hft]
    ring
  -- the last passage model
  have hv : ∀ x ∈ S, ∀ i, Valid m (eOf y m (R.move i x)) := fun x hx i =>
    valid_eOf y m (hmove x hx i).1
  have hH : ∀ x ∈ S, ∀ u, 0 ≤ u → Real.exp (N * u) * lppTail m (eOf y m x) u
      = f x + ∫ v in (0 : ℝ)..u,
          Real.exp (N * v) * ∑ i, lppTail m (eOf y m (R.move i x)) v := by
    intro x hx u hu
    have hex := valid_eOf y m hx.1
    have h0 : lppTail m (eOf y m x) 0 = f x := by
      have hlast : eOf y m x (Fin.last n) = m ↔ ¬ x (Fin.last n) < y (Fin.last n) + m := by
        have : y (Fin.last n) ≤ x (Fin.last n) := hx.2 (Fin.last n)
        unfold eOf
        rw [Fin.val_last]
        omega
      by_cases hdone : ∀ j, eOf y m x j = m
      · rw [lppTail_of_done hdone le_rfl]
        simp only [hf]
        rw [ite_eq_right (hlast.1 (hdone _))]
      · rw [lppTail_integral hex (exists_corner hex hdone) le_rfl]
        have : x (Fin.last n) < y (Fin.last n) + m := by
          by_contra hc
          refine hdone fun j => le_antisymm (hex.2 j) ?_
          exact le_of_eq_of_le (hlast.2 hc).symm (hex.1 (Fin.le_last j))
        simp [hf, this]
    have hsum : ∀ v, ∑ j ∈ corners m (eOf y m x),
          (lppTail m (advance (eOf y m x) j) v - lppTail m (eOf y m x) v)
        = (∑ i, lppTail m (eOf y m (R.move i x)) v) - N * lppTail m (eOf y m x) v := by
      intro v
      have e1 : ∀ i, lppTail m (eOf y m (R.move i x)) v - lppTail m (eOf y m x) v
          = if i ∈ corners m (eOf y m x)
            then lppTail m (advance (eOf y m x) i) v - lppTail m (eOf y m x) v else 0 := by
        intro i
        rw [hR, eOf_move hy hx.1 hx.2]
        split_ifs <;> simp
      have e2 : (∑ i, lppTail m (eOf y m (R.move i x)) v) - N * lppTail m (eOf y m x) v
          = ∑ i, (lppTail m (eOf y m (R.move i x)) v - lppTail m (eOf y m x) v) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [e2]
      simp only [e1]
      rw [sum_ite_mem, Finset.univ_inter]
    have hder : ∀ v ∈ Ioo 0 u, HasDerivAt
        (fun v => Real.exp (N * v) * lppTail m (eOf y m x) v)
        (Real.exp (N * v) * ∑ i, lppTail m (eOf y m (R.move i x)) v) v := by
      intro v hv'
      have h5 : HasDerivAt (fun v : ℝ => Real.exp (N * v)) (Real.exp (N * v) * N) v := by
        have := ((hasDerivAt_id v).const_mul N).exp
        simpa only [id_eq, mul_one] using this
      refine (h5.mul (hasDerivAt_lppTail hex hv'.1)).congr_deriv ?_
      rw [hsum]
      ring
    have hcont : ContinuousOn (fun v => Real.exp (N * v) * lppTail m (eOf y m x) v)
        (Icc 0 u) :=
      (by fun_prop : Continuous fun v : ℝ => Real.exp (N * v)).continuousOn.mul
        ((continuousOn_lppTail _ hex rfl).mono Icc_subset_Ici_self)
    have hint : IntervalIntegrable
        (fun v => Real.exp (N * v) * ∑ i, lppTail m (eOf y m (R.move i x)) v) volume 0 u := by
      have : ContinuousOn (fun v => Real.exp (N * v)
          * ∑ i, lppTail m (eOf y m (R.move i x)) v) (Icc 0 u) :=
        (by fun_prop : Continuous fun v : ℝ => Real.exp (N * v)).continuousOn.mul
          (continuousOn_finsetSum _ fun i _ =>
            (continuousOn_lppTail _ (hv x hx i) rfl).mono Icc_subset_Ici_self)
      exact this.intervalIntegrable_of_Icc hu
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcont hder hint
    rw [h, mul_zero, Real.exp_zero, one_mul, h0]
    ring
  -- the difference vanishes
  set D : ℝ → (Fin (n + 1) → ℤ) → ℝ :=
    fun u x => R.semi u f x - lppTail m (eOf y m x) u with hD
  have hDint : ∀ x ∈ S, ∀ u, 0 ≤ u → Real.exp (N * u) * D u x
      = ∫ v in (0 : ℝ)..u, Real.exp (N * v) * ∑ i, D v (R.move i x) := by
    intro x hx u hu
    have i1 : IntervalIntegrable
        (fun v => Real.exp (N * v) * ∑ i, R.semi v f (R.move i x)) volume 0 u :=
      ((by fun_prop : Continuous fun v : ℝ => Real.exp (N * v)).mul
        (continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun v =>
          (Rings.hasDerivAt_semi hft v _).continuousAt)).intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun v => Real.exp (N * v) * ∑ i, lppTail m (eOf y m (R.move i x)) v) volume 0 u := by
      have : ContinuousOn (fun v => Real.exp (N * v)
          * ∑ i, lppTail m (eOf y m (R.move i x)) v) (Icc 0 u) :=
        (by fun_prop : Continuous fun v : ℝ => Real.exp (N * v)).continuousOn.mul
          (continuousOn_finsetSum _ fun i _ =>
            (continuousOn_lppTail _ (hv x hx i) rfl).mono Icc_subset_Ici_self)
      exact this.intervalIntegrable_of_Icc hu
    simp only [hD, sum_sub_distrib, mul_sub]
    rw [intervalIntegral.integral_sub i1 i2, hw x u hu, hH x hx u hu]
    ring
  have hbound : ∀ k : ℕ, ∀ u ∈ Icc 0 t, ∀ x ∈ S,
      |Real.exp (N * u) * D u x| ≤ Real.exp (N * t) * ((N * u) ^ k / (k ! : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro u hu x _
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, abs_mul,
        Real.abs_exp]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le ?_).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hN0.le))
      have a := abs_le.1 (Rings.abs_semi_le (nonneg_tasepRings _) hu.1 hfb x)
      have b := lppTail_nonneg (m := m) (eOf y m x) u
      have c := lppTail_le_one (m := m) (eOf y m x) u
      have a' : 0 ≤ R.semi u f x := by
        have h0 : ∀ z, f z ∈ Icc (0 : ℝ) 1 := by
          intro z
          simp only [hf]
          split_ifs <;> simp
        exact (Rings.semi_mem (nonneg_tasepRings _) hu.1 h0 x).1
      rw [abs_le]
      simp only [hD]
      constructor <;> linarith [a.2]
    | succ k ih =>
      intro u hu x hx
      rw [hDint x hx u hu.1, ← Real.norm_eq_abs]
      have hle : ∀ v ∈ Ioc 0 u, ‖Real.exp (N * v) * ∑ i, D v (R.move i x)‖
          ≤ Real.exp (N * t) * N * (N ^ k / (k ! : ℝ)) * v ^ k := by
        intro v hv'
        have hvt : v ∈ Icc 0 t := ⟨hv'.1.le, hv'.2.trans hu.2⟩
        rw [mul_sum, Real.norm_eq_abs]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul univ _ _ fun i _ => ih v hvt _ (hmove x hx i)).trans_eq ?_
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← hN, mul_pow]
        ring
      refine (intervalIntegral.norm_integral_le_of_norm_le hu.1
        (ae_of_all _ fun v hv' => hle v hv')
        ((by fun_prop : Continuous fun v : ℝ =>
          Real.exp (N * t) * N * (N ^ k / (k ! : ℝ)) * v ^ k).intervalIntegrable _ _)).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero, Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
  have hyS : y ∈ S := ⟨hy, le_rfl⟩
  have hlim : Tendsto (fun k : ℕ => Real.exp (N * t) * ((N * t) ^ k / (k ! : ℝ))) atTop
      (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (N * t)).const_mul
      (Real.exp (N * t))
    rwa [mul_zero] at this
  have hz : |Real.exp (N * t) * D t y| ≤ 0 :=
    ge_of_tendsto' hlim fun k => hbound k t ⟨ht, le_rfl⟩ y hyS
  have := abs_nonpos_iff.1 hz
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · exact sub_eq_zero.1 h

end FiniteRangeExclusion.Tasep
