/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Good

/-!
# Good squares are decided nearby, and bad squares are rare

Lemma 3.1 of chapter 1.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear
open scoped ENNReal Topology Nat

namespace ProximityRoutesKPZ
namespace Good

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ} {s : ℝ} {z : ℂ}

/-- The points in a region, as random points for the information seen there. -/
lemma seen_random (h : IsPoissonProcess P ω) {U : Set ℂ} (hU : MeasurableSet U) :
    @Meas.RandomPoints Ω (seen ω U) fun a => ω a ∩ U := by
  refine @Meas.RandomPoints.mk Ω (seen ω U) _ (fun a R => ?_) fun A hA hAb => ?_
  · exact (h.locallyFinite a R).subset (inter_subset_inter_left _ inter_subset_left)
  · have e : (fun a => (ω a ∩ U ∩ A).ncard) = fun a => (ω a ∩ (U ∩ A)).ncard := by
      funext a
      rw [inter_assoc]
    rw [e]
    exact (measurable_pi_apply (⟨U ∩ A, hU.inter hA, hAb.subset inter_subset_right,
      inter_subset_left⟩ : Inside U)).comp
      (comap_measurable fun a (B : Inside U) => (ω a ∩ B.1).ncard)

/-- Statements about tuples of points of a region are decided there. -/
lemma seen_exists_tuple (h : IsPoissonProcess P ω) {U : Set ℂ} (hU : MeasurableSet U) (k : ℕ)
    {G : Set (Fin k → ℂ)} (hG : MeasurableSet G) :
    MeasurableSet[seen ω U] {a | ∃ x : Fin k → ℂ, (∀ i, x i ∈ ω a ∩ U) ∧ x ∈ G} := by
  have := @Meas.RandomPoints.meas_tuple Ω (seen ω U) (fun a => ω a ∩ U) ∅ (seen_random h hU)
    finite_empty k Ω (seen ω U) id (@measurable_id Ω (seen ω U)) (Prod.snd ⁻¹' G)
    (@measurable_snd Ω (Fin k → ℂ) (seen ω U) _ G hG)
  simpa only [union_empty, mem_preimage, id_eq] using this

lemma measurableSet_Viol (s : ℝ) (z : ℂ) (k : ℕ) : MeasurableSet (Viol s z k) := by
  have d : ∀ i j : Fin (k + 1), Measurable fun x : Fin (k + 1) → ℂ => dist (x i) (x j) :=
    fun i j => (measurable_pi_apply i).dist (measurable_pi_apply j)
  have e : Viol s z k = (⋂ i, ⋂ j, {x : Fin (k + 1) → ℂ | x i = x j → i = j}) ∩
      (⋂ i : Fin k, {x | dist (x i.castSucc) (x i.succ) < 4 * s}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ _ : i < j,
        {x | dist (x j.castSucc) (x j.succ) < dist (x i.castSucc) (x i.succ)}) ∩
      {x | x 0 ∈ sq z (2 * s ^ 10)} ∩ (⋂ i : Fin k, {x | dist (x i.castSucc) (x 0) < s ^ 10 / 4}) ∩
      {x | s ^ 10 / 4 ≤ dist (x (Fin.last k)) (x 0)} := by
    ext x
    simp only [Viol, mem_inter_iff, mem_iInter, mem_setOf_eq, and_assoc]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter ?_ ?_) ?_) ?_) ?_) ?_
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have : {x : Fin (k + 1) → ℂ | x i = x j → i = j} = {x | x i = x j}ᶜ := by
        ext x
        simp [hij]
      rw [this]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  · exact MeasurableSet.iInter fun i => measurableSet_lt (d _ _) measurable_const
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (d _ _) (d _ _)
  · exact (measurableSet_sq z _).preimage (measurable_pi_apply 0)
  · exact MeasurableSet.iInter fun i => measurableSet_lt (d _ _) measurable_const
  · exact measurableSet_le measurable_const (d _ _)

lemma le_pow_ten (hs : 4 ≤ s) : 16 * s ≤ s ^ 10 := by
  have h9 : (16 : ℝ) ≤ s ^ 9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 9)
  have := mul_le_mul_of_nonneg_right h9 (show (0 : ℝ) ≤ s by linarith)
  rwa [← pow_succ] at this

/-- The points of a violating path are near the square. -/
lemma Viol_mem (hs : 4 ≤ s) {k : ℕ} {x : Fin (k + 1) → ℂ} (hx : x ∈ Viol s z k) (i : Fin (k + 1)) :
    x i ∈ sq z (5 * s ^ 10) := by
  obtain ⟨-, hstep, -, h0, hnear, -⟩ := hx
  have h16 := le_pow_ten hs
  have d0 := norm_le_of_sq h0
  have key : dist (x i) (x 0) ≤ s ^ 10 / 4 + 4 * s := by
    induction i using Fin.lastCases with
    | cast i => linarith [hnear i]
    | last =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : (Fin.last 0) = 0 := rfl
        rw [this, dist_self]
        linarith
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h1 := hstep (Fin.last j)
        have h2 := hnear (Fin.last j)
        rw [Fin.succ_last] at h1
        have := dist_triangle (x (Fin.last (j + 1))) (x (Fin.last j).castSucc) (x 0)
        rw [dist_comm (x (Fin.last (j + 1))) (x (Fin.last j).castSucc)] at this
        linarith
  have := dist_triangle (x i) (x 0) z
  have c := Complex.abs_re_le_norm (x i - z)
  have c' := Complex.abs_im_le_norm (x i - z)
  rw [← dist_eq_norm, Complex.sub_re] at c
  rw [← dist_eq_norm, Complex.sub_im] at c'
  exact ⟨by linarith, by linarith⟩

/-- Where a small square of the grid lies. -/
lemma mem_of_idx (hs : 4 ≤ s) {v w : ℂ} (hw : w ∈ sq z (9 / 2 * s ^ 10))
    (e : idx s (v - z) = idx s (w - z)) : v ∈ sq z (5 * s ^ 10) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst e)
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd e)
  rw [← sub_div, abs_div, abs_of_pos hs0, div_lt_one hs0, Complex.sub_re, Complex.sub_re,
    sub_sub_sub_cancel_right] at h1
  rw [← sub_div, abs_div, abs_of_pos hs0, div_lt_one hs0, Complex.sub_im, Complex.sub_im,
    sub_sub_sub_cancel_right] at h2
  have h16 := le_pow_ten hs
  have a := abs_sub_le v.re w.re z.re
  have b := abs_sub_le v.im w.im z.im
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Goodness is decided by the points within half side `5 s ^ 10`. -/
lemma isGood_iff_inter {V : Set ℂ} (hs : 4 ≤ s) :
    IsGood V s z ↔ IsGood (V ∩ sq z (5 * s ^ 10)) s z := by
  have s10 : (0 : ℝ) ≤ s ^ 10 := pow_nonneg (by linarith) _
  have e : V ∩ sq z (5 * s ^ 10) ∩ sq z (9 / 2 * s ^ 10) = V ∩ sq z (9 / 2 * s ^ 10) := by
    rw [inter_assoc, inter_eq_self_of_subset_right (sq_mono (by linarith))]
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun k x hx hm => h.nopath k x hx fun i => (hm i).1, e ▸ h.count⟩
    obtain ⟨v, hv, ev⟩ := h.occ w hw
    exact ⟨v, ⟨hv, mem_of_idx hs hw ev⟩, ev⟩
  · intro h
    refine ⟨fun w hw => ?_, fun k x hx hm => h.nopath k x hx fun i => ⟨hm i, Viol_mem hs hx i⟩,
      e ▸ h.count⟩
    obtain ⟨v, hv, ev⟩ := h.occ w hw
    exact ⟨v, hv.1, ev⟩

/-- **Goodness is an event about the points near the square.** -/
lemma seen_good (h : IsPoissonProcess P ω) (hs : 4 ≤ s) (z : ℂ) :
    MeasurableSet[seen ω (sq z (5 * s ^ 10))] {a | IsGood (ω a) s z} := by
  set U := sq z (5 * s ^ 10) with hU
  have hUm : MeasurableSet U := measurableSet_sq z _
  have s10 : (0 : ℝ) ≤ s ^ 10 := pow_nonneg (by linarith) _
  set I : Set (ℤ × ℤ) := (fun w => idx s (w - z)) '' sq z (9 / 2 * s ^ 10) with hI
  have hm : ∀ i : ℤ × ℤ, MeasurableSet {v : ℂ | idx s (v - z) = i} := fun i =>
    (measurableSet_square (show 0 < s by linarith) i).preimage (measurable_id.sub_const z)
  have e : {a | IsGood (ω a) s z} =
      (⋂ i ∈ I, {a | ∃ x : Fin 1 → ℂ, (∀ j, x j ∈ ω a ∩ U) ∧ x ∈ {x | idx s (x 0 - z) = i}}) ∩
      (⋂ k, {a | ∃ x : Fin (k + 1) → ℂ, (∀ j, x j ∈ ω a ∩ U) ∧ x ∈ Viol s z k}ᶜ) ∩
      {a | (ω a ∩ sq z (9 / 2 * s ^ 10)).ncard ≤ ⌊s ^ 30⌋₊} := by
    ext a
    have e2 : ω a ∩ U ∩ sq z (9 / 2 * s ^ 10) = ω a ∩ sq z (9 / 2 * s ^ 10) := by
      rw [inter_assoc, inter_eq_self_of_subset_right (sq_mono (by linarith))]
    rw [mem_setOf_eq, isGood_iff_inter hs, ← hU]
    simp only [mem_inter_iff (x := a), mem_iInter, mem_compl_iff, mem_setOf_eq, not_exists,
      not_and]
    constructor
    · intro g
      refine ⟨⟨fun i hi => ?_, fun k x hx hv => g.nopath k x hv hx⟩, e2 ▸ g.count⟩
      obtain ⟨w, hw, rfl⟩ := hi
      obtain ⟨v, hv, ev⟩ := g.occ w hw
      exact ⟨fun _ => v, fun _ => hv, ev⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun w hw => ?_, fun k x hx hv => h2 k x hv hx, e2.symm ▸ h3⟩
      obtain ⟨x, hx, ex⟩ := h1 _ ⟨w, hw, rfl⟩
      exact ⟨x 0, hx 0, ex⟩
  rw [e]
  refine @MeasurableSet.inter _ (seen ω U) _ _
    (@MeasurableSet.inter _ (seen ω U) _ _ ?_ ?_) ?_
  · refine @MeasurableSet.biInter _ _ (seen ω U) _ _ (to_countable I) fun i _ => ?_
    exact seen_exists_tuple h hUm 1 ((hm i).preimage (measurable_pi_apply 0))
  · refine @MeasurableSet.iInter _ _ (seen ω U) _ _ fun k => ?_
    exact (seen_exists_tuple h hUm (k + 1) (measurableSet_Viol s z k)).compl
  · have c : Measurable[seen ω U] fun a => (ω a ∩ sq z (9 / 2 * s ^ 10)).ncard :=
      (measurable_pi_apply (⟨sq z (9 / 2 * s ^ 10), measurableSet_sq z _, isBounded_sq z _,
        sq_mono (by linarith)⟩ : Inside U)).comp
        (comap_measurable fun a (B : Inside U) => (ω a ∩ B.1).ncard)
    exact c (measurableSet_Iic : MeasurableSet (Iic ⌊s ^ 30⌋₊))

/-- The bound for the probability that a square is not good. -/
noncomputable def badBound (s : ℝ) : ℝ :=
  (11 * s ^ 9) ^ 2 * Real.exp (-s ^ 2) +
  36 * s ^ 20 * (Real.exp 1 * (16 * Real.pi * s ^ 2) / ⌈s ^ 9 / 16⌉₊) ^ ⌈s ^ 9 / 16⌉₊ +
  (Real.exp 1 * (81 * s ^ 20) / (⌊s ^ 30⌋₊ + 1 : ℕ)) ^ (⌊s ^ 30⌋₊ + 1)

/-- The indices of the small squares which meet a square. -/
lemma card_indices (hs : 4 ≤ s) :
    ∃ I : Finset (ℤ × ℤ), (I.card : ℝ) ≤ (11 * s ^ 9) ^ 2 ∧
      ∀ w ∈ sq z (9 / 2 * s ^ 10), idx s (w - z) ∈ I := by
  have hs0 : (0 : ℝ) < s := by linarith
  set N : ℕ := ⌈9 / 2 * s ^ 9⌉₊ with hN
  set J : Finset ℤ := Finset.Icc (-(N : ℤ)) N with hJ
  have h9 : (2 : ℝ) ≤ s ^ 9 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ s) (by norm_num))
  refine ⟨J ×ˢ J, ?_, fun w hw => ?_⟩
  · have c : J.card = 2 * N + 1 := by
      rw [hJ, Int.card_Icc]
      omega
    rw [Finset.card_product, c]
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 / 2 * s ^ 9 by positivity)
    rw [← hN] at h1
    have h2 : ((2 * N + 1 : ℕ) : ℝ) ≤ 11 * s ^ 9 := by
      push_cast
      linarith
    push_cast at h2 ⊢
    have := mul_le_mul h2 h2 (by positivity) (by positivity)
    linarith [sq (11 * s ^ 9)]
  · have key : ∀ x : ℝ, |x| ≤ 9 / 2 * s ^ 10 → ⌊x / s⌋ ∈ J := by
      intro x hx
      have e : 9 / 2 * s ^ 10 = 9 / 2 * s ^ 9 * s := by ring
      have hN' : 9 / 2 * s ^ 9 ≤ N := Nat.le_ceil _
      rw [abs_le, e] at hx
      have h1 : -(N : ℝ) ≤ x / s := by
        rw [le_div_iff₀ hs0]
        have := mul_le_mul_of_nonneg_right hN' hs0.le
        linarith [hx.1]
      have h2 : x / s ≤ N := by
        rw [div_le_iff₀ hs0]
        exact hx.2.trans (mul_le_mul_of_nonneg_right hN' hs0.le)
      refine Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast h1), ?_⟩
      exact_mod_cast (Int.floor_le (x / s)).trans h2
    exact Finset.mem_product.2 ⟨key _ (by rw [Complex.sub_re]; exact hw.1),
      key _ (by rw [Complex.sub_im]; exact hw.2)⟩

/-- **Lemma 3.1, the probability.** -/
lemma measure_not_good_le [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (hs : 4 ≤ s)
    (z : ℂ) : P {a | ¬ IsGood (ω a) s z} ≤ ENNReal.ofReal (badBound s) := by
  classical
  have hs0 : (0 : ℝ) < s := by linarith
  have hpi := Real.pi_pos
  set k : ℕ := ⌈s ^ 9 / 16⌉₊ with hk
  set j : ℕ := ⌊s ^ 30⌋₊ + 1 with hj
  obtain ⟨I, hI, hIm⟩ := card_indices (z := z) hs
  set A : ℤ × ℤ → Set ℂ := fun i => {v | idx s (v - z) = i} with hA
  set B : Set (Fin (k + 1) → ℂ) :=
    (fun f => (f 0, steps f)) ⁻¹' (closedBall z (3 * s ^ 10) ×ˢ descSteps k (4 * s)) with hB
  set Q := sq z (9 / 2 * s ^ 10) with hQ
  have hsub : {a | ¬ IsGood (ω a) s z} ⊆
      (⋃ i ∈ I, {a | (ω a ∩ A i).ncard = 0}) ∪ {a | (tuples (ω a) (k + 1) ∩ B).Nonempty} ∪
        {a | j ≤ (ω a ∩ Q).ncard} := by
    intro a ha
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    refine ha ⟨fun w hw => ?_, fun n x hx hm => ?_, by rw [← hQ]; omega⟩
    · have := c1 _ (hIm w hw)
      obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero this
      exact ⟨v, hv.1, hv.2⟩
    · -- a violating path has at least `k` steps
      obtain ⟨inj, hstep, hanti, h0, hnear, hfar⟩ := hx
      have hdist : ∀ m : ℕ, ∀ h : m ≤ n, dist (x ⟨m, by omega⟩) (x 0) ≤ m * (4 * s) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro hm'
          have t := dist_triangle (x ⟨m + 1, by omega⟩) (x ⟨m, by omega⟩) (x 0)
          have st := hstep ⟨m, by omega⟩
          have e1 : (⟨m, by omega⟩ : Fin n).castSucc = (⟨m, by omega⟩ : Fin (n + 1)) := rfl
          have e2 : (⟨m, by omega⟩ : Fin n).succ = (⟨m + 1, by omega⟩ : Fin (n + 1)) := rfl
          rw [e1, e2, dist_comm] at st
          have := ih (by omega)
          push_cast
          linarith
      have hkn : k ≤ n := by
        rw [hk, Nat.ceil_le]
        have h1 := hdist n le_rfl
        have e : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [e] at h1
        have h2 : s ^ 9 * s ≤ 16 * n * s := by
          rw [← pow_succ]
          norm_num
          linarith
        have := le_of_mul_le_mul_right h2 hs0
        linarith
      set y : Fin (k + 1) → ℂ := fun i => x ⟨i.1, by omega⟩ with hy
      have y0 : y 0 = x 0 := rfl
      have st : ∀ i : Fin k, ‖steps y i‖
          = dist (x (⟨i.1, by omega⟩ : Fin n).castSucc) (x (⟨i.1, by omega⟩ : Fin n).succ) := by
        intro i
        rw [dist_comm, dist_eq_norm]
        rfl
      refine c2 ⟨y, ⟨fun i i' e => ?_, fun i => hm _⟩, ?_⟩
      · have := inj e
        simp only [Fin.mk.injEq] at this
        exact Fin.ext this
      refine ⟨?_, fun i => ?_, fun i i' hii => ?_⟩
      · change y 0 ∈ closedBall z (3 * s ^ 10)
        rw [y0, mem_closedBall]
        refine (norm_le_of_sq h0).trans (le_of_eq (by ring))
      · rw [st]
        exact hstep _
      · dsimp only
        rw [st, st]
        exact hanti (show (⟨i.1, by omega⟩ : Fin n) < ⟨i'.1, by omega⟩ from hii)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add_left (measure_union_le _ _) _).trans ?_))
  have s10 : (0 : ℝ) ≤ s ^ 10 := by positivity
  unfold badBound
  rw [← hk, ← hj, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- empty small squares
    have one : ∀ i : ℤ × ℤ, P {a | (ω a ∩ A i).ncard = 0}
        = ENNReal.ofReal (Real.exp (-s ^ 2)) := by
      intro i
      have e : A i = (fun v => v + -z) ⁻¹' {p | idx s p = i} := by
        ext v
        simp [hA, sub_eq_add_neg]
      have m : MeasurableSet (A i) :=
        e ▸ (measurableSet_square hs0 i).preimage (measurable_add_const (-z))
      have b : Bornology.IsBounded (A i) := by
        obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 (isBounded_square hs0 i)
        refine (isBounded_iff_subset_closedBall z).2 ⟨R, fun v hv => ?_⟩
        have := hR (show v - z ∈ {p | idx s p = i} from hv)
        rw [mem_closedBall_zero_iff] at this
        rwa [mem_closedBall, dist_eq_norm]
      rw [h.void m b, e, measure_preimage_add_right, volume_square hs0,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [one, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast I.card]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hI) _
  · -- long descending paths
    have hBm : MeasurableSet B := (measurableSet_closedBall.prod
      (measurableSet_descSteps k (4 * s))).preimage (measurePreserving_steps k).measurable
    refine (h.measure_exists_tuple_le hBm).trans ?_
    have v1 : volume B = volume (closedBall z (3 * s ^ 10)) * volume (descSteps k (4 * s)) := by
      rw [hB, (measurePreserving_steps k).measure_preimage (measurableSet_closedBall.prod
        (measurableSet_descSteps k (4 * s))).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod]
    have hpie : ((NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have vb : volume (ball (0 : ℂ) (4 * s)) = ENNReal.ofReal (16 * Real.pi * s ^ 2) := by
      rw [Complex.volume_ball, hpie, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have vd : volume (descSteps k (4 * s))
        ≤ ENNReal.ofReal ((16 * Real.pi * s ^ 2) ^ k / k !) := by
      have hf : (0 : ℝ) < k ! := by positivity
      rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, ← vb,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.factorial_ne_zero k)))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
      exact factorial_mul_volume_descSteps k (4 * s)
    have vc : volume (closedBall z (3 * s ^ 10)) ≤ ENNReal.ofReal (36 * s ^ 20) := by
      rw [Complex.volume_closedBall, hpie, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : (3 * s ^ 10) ^ 2 = 9 * s ^ 20 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left Real.pi_le_four (show 0 ≤ 9 * s ^ 20 by positivity)
      linarith
    rw [v1, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' vc (vd.trans (ENNReal.ofReal_le_ofReal ?_))
    exact pow_div_factorial_le (by positivity) k
  · -- too many points
    have hm := measure_many_le h (measurableSet_sq z (9 / 2 * s ^ 10)) (isBounded_sq z _) j
    rw [← hQ] at hm
    have vQ : volume Q ≤ ENNReal.ofReal (81 * s ^ 20) := by
      have e : Q = Complex.measurableEquivRealProd ⁻¹'
          (Icc (z.re - 9 / 2 * s ^ 10) (z.re + 9 / 2 * s ^ 10) ×ˢ
            Icc (z.im - 9 / 2 * s ^ 10) (z.im + 9 / 2 * s ^ 10)) := by
        ext w
        simp only [hQ, sq, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, abs_sub_le_iff,
          Complex.measurableEquivRealProd_apply]
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rintro ⟨⟨a, b⟩, c, d⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine le_of_eq ?_
      rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    have hf0 : (j ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    have h1 : P {a | j ≤ (ω a ∩ Q).ncard} ≤ ENNReal.ofReal ((81 * s ^ 20) ^ j / j !) := by
      have hf : (0 : ℝ) < j ! := by positivity
      rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, ENNReal.le_div_iff_mul_le (Or.inl hf0)
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
      exact hm.trans (pow_le_pow_left₀ zero_le vQ j)
    exact h1.trans (ENNReal.ofReal_le_ofReal (pow_div_factorial_le (by positivity) j))

/-- **Bad squares are rare:** the probability is at most `exp (- s ^ 2 / 2)` for large `s`. -/
lemma eventually_badBound_le : ∀ᶠ s : ℝ in atTop, badBound s ≤ Real.exp (-(s ^ 2 / 2)) := by
  have e1 : ∀ᶠ s : ℝ in atTop, (11 * s ^ 9) ^ 2 * Real.exp (-s ^ 2)
      ≤ Real.exp (-(s ^ 2 / 2)) / 3 := by
    have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero)
    have t2 : Tendsto (fun s : ℝ => 363 * ((s ^ 2) ^ 9 * Real.exp (-(s ^ 2 / 2)))) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp
        ((tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).atTop_div_const two_pos)
      have h' := h.const_mul (363 * 2 ^ 9)
      rw [mul_zero] at h'
      refine h'.congr fun s => ?_
      simp only [Function.comp_apply, div_pow]
      field_simp
    filter_upwards [t2.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 1] with s hs h1
    have e : Real.exp (-s ^ 2) = Real.exp (-(s ^ 2 / 2)) * Real.exp (-(s ^ 2 / 2)) := by
      rw [← Real.exp_add]
      ring_nf
    have e' : (11 * s ^ 9) ^ 2 = 121 * (s ^ 2) ^ 9 := by ring
    rw [e, e']
    have := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-(s ^ 2 / 2))).le
    linarith
  have big : ∀ᶠ s : ℝ in atTop, 4 ≤ s ∧ 16 * (Real.exp 1 * (16 * Real.pi)) * Real.exp 1 ≤ s ^ 7 ∧
      Real.exp 1 * (81 * Real.exp 1) ≤ s ^ 10 := by
    exact (eventually_ge_atTop 4).and
      (((tendsto_pow_atTop (α := ℝ) (n := 7) (by norm_num)).eventually_ge_atTop _).and
        ((tendsto_pow_atTop (α := ℝ) (n := 10) (by norm_num)).eventually_ge_atTop _))
  have e2 : ∀ᶠ s : ℝ in atTop, 36 * s ^ 20 * Real.exp (-(s ^ 9 / 16))
      ≤ Real.exp (-(s ^ 2 / 2)) / 3 := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      ((tendsto_pow_atTop (α := ℝ) (n := 9) (by norm_num)).atTop_div_const
        (show (0 : ℝ) < 32 by norm_num))
    have h' := h.const_mul (108 * 32 ^ 3)
    rw [mul_zero] at h'
    filter_upwards [h'.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 16]
      with s hs h16
    simp only [Function.comp_apply] at hs
    have h1 : (1 : ℝ) ≤ s := by linarith
    have p : s ^ 20 ≤ (s ^ 9) ^ 3 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by norm_num)
    have q : s ^ 2 / 2 ≤ s ^ 9 / 32 := by
      have h7 : (16 : ℝ) ≤ s ^ 7 := h16.trans (le_self_pow₀ h1 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (sq_nonneg s)
      have e : s ^ 2 * s ^ 7 = s ^ 9 := by ring
      linarith
    have e : Real.exp (-(s ^ 9 / 16)) = Real.exp (-(s ^ 9 / 32)) * Real.exp (-(s ^ 9 / 32)) := by
      rw [← Real.exp_add]
      ring_nf
    have m : Real.exp (-(s ^ 9 / 32)) ≤ Real.exp (-(s ^ 2 / 2)) :=
      Real.exp_le_exp.2 (neg_le_neg q)
    have a : 36 * s ^ 20 * Real.exp (-(s ^ 9 / 32)) ≤ 1 / 3 := by
      have e2 : 108 * 32 ^ 3 * ((s ^ 9 / 32) ^ 3 * Real.exp (-(s ^ 9 / 32)))
          = 108 * ((s ^ 9) ^ 3 * Real.exp (-(s ^ 9 / 32))) := by
        field_simp
      rw [e2] at hs
      have := mul_le_mul_of_nonneg_right p (Real.exp_pos (-(s ^ 9 / 32))).le
      linarith
    rw [e, ← mul_assoc]
    have := mul_le_mul a m (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    linarith
  have e3 : ∀ᶠ s : ℝ in atTop, Real.exp (-(s ^ 9)) ≤ Real.exp (-(s ^ 2 / 2)) / 3 := by
    filter_upwards [eventually_ge_atTop 4] with s hs
    have h1 : (1 : ℝ) ≤ s := by linarith
    have q : s ^ 2 / 2 + 2 ≤ s ^ 9 := by
      have h7 : (4 : ℝ) ≤ s ^ 7 := hs.trans (le_self_pow₀ h1 (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (sq_nonneg s)
      have e : s ^ 2 * s ^ 7 = s ^ 9 := by ring
      have : 16 ≤ s ^ 2 := by nlinarith
      linarith
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have : Real.exp (-(s ^ 9)) * Real.exp 2 ≤ Real.exp (-(s ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(s ^ 9))).le
    linarith
  filter_upwards [e1, e2, e3, big] with s h1 h2 h3 ⟨hs, hb, hc⟩
  have hs0 : (0 : ℝ) < s := by linarith
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  unfold badBound
  have t2 : (Real.exp 1 * (16 * Real.pi * s ^ 2) / ⌈s ^ 9 / 16⌉₊) ^ ⌈s ^ 9 / 16⌉₊
      ≤ Real.exp (-(s ^ 9 / 16)) := by
    set k := ⌈s ^ 9 / 16⌉₊ with hk
    have hk1 : s ^ 9 / 16 ≤ k := Nat.le_ceil _
    have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
    have base : Real.exp 1 * (16 * Real.pi * s ^ 2) / k ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hk0 he, one_mul]
      refine le_trans ?_ hk1
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have := mul_le_mul_of_nonneg_right hb (sq_nonneg s)
      have e : s ^ 7 * s ^ 2 = s ^ 9 := by ring
      linarith
    refine (pow_le_pow_left₀ (by positivity) base k).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have t3 : (Real.exp 1 * (81 * s ^ 20) / (⌊s ^ 30⌋₊ + 1 : ℕ)) ^ (⌊s ^ 30⌋₊ + 1)
      ≤ Real.exp (-(s ^ 9)) := by
    set j := ⌊s ^ 30⌋₊ + 1 with hj
    have hj1 : s ^ 30 ≤ j := by
      rw [hj]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj1
    have base : Real.exp 1 * (81 * s ^ 20) / j ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hj0 he, one_mul]
      refine le_trans ?_ hj1
      have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ s ^ 20 by positivity)
      have e : s ^ 10 * s ^ 20 = s ^ 30 := by ring
      linarith
    refine (pow_le_pow_left₀ (by positivity) base j).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : s ^ 9 ≤ s ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have t2' := mul_le_mul_of_nonneg_left t2 (show (0 : ℝ) ≤ 36 * s ^ 20 by positivity)
  linarith

end Good
end ProximityRoutesKPZ
