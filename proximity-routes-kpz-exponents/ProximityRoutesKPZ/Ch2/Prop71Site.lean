/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.LinearBound
public import ProximityRoutesKPZ.Ch2.Prop71Chain
public import ProximityRoutesKPZ.Ch2.Prop71Cut
public import ProximityRoutesKPZ.Ch2.Prop71Var

/-!
# The highway event and the good event at a place

`Sset z r` says that the corridor at `z` holds exactly one point near each place of the highway.
It has the same positive probability at every place. `Gset z r` says that the points outside the
corridor let short junctions be made; given `Sset`, it fails with probability `O(1/r)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory Filter Real
open scoped Nat ENNReal Topology

namespace ProximityRoutesKPZ
namespace P71

/-- The length of a short hop. -/
noncomputable def Dr (r : ℕ) : ℝ := Real.log r

/-- The length of the chains which are excluded. -/
noncomputable def mr (r : ℕ) : ℕ := ⌈Dr r ^ 4⌉₊

/-- The radius of a junction. -/
noncomputable def pr (r : ℕ) : ℝ := (2 * (mr r : ℝ) + 5) * (6 * Dr r)

/-- The number of points allowed outside the corridor in a disc. -/
noncomputable def Mc (r : ℕ) : ℕ := ⌈100 * pr r ^ 2⌉₊

/-- The number of points allowed in a junction disc. -/
noncomputable def Nr (r : ℕ) : ℕ := Mc r + ⌈9 * pr r⌉₊

/-- The largest loss at a place. -/
noncomputable def loss (r : ℕ) : ℝ := 1 + 12 * Dr r + 12 * Dr r * Nr r

lemma tendsto_Dr : Tendsto Dr atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_pow (k : ℕ) : Tendsto (fun r : ℕ => Dr r ^ k / r) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr fun r => ?_
  simp [Dr, Function.comp_apply]

/-- Facts about the sizes which hold for large `r`. -/
structure Large (r : ℕ) : Prop where
  D : 20000 ≤ Dr r
  r1 : (1 : ℝ) ≤ r
  Dsmall : 100 * Dr r ≤ r
  psmall : pr r ≤ r

lemma Large.D4 {r : ℕ} (L : Large r) : P71.Dr r ^ 4 ≤ mr r := Nat.le_ceil _

lemma Large.pr_ge {r : ℕ} (L : Large r) : P71.Dr r ^ 4 ≤ P71.pr r := by
  have h1 := L.D4
  have h2 := L.D
  have m0 : (0 : ℝ) ≤ mr r := Nat.cast_nonneg _
  have : (2 * (mr r : ℝ) + 5) * 1 ≤ (2 * mr r + 5) * (6 * P71.Dr r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold P71.pr
  linarith

lemma eventually_large : ∀ᶠ r : ℕ in atTop, Large r := by
  have t5 := tendsto_log_pow 5
  have t1 := tendsto_log_pow 1
  filter_upwards [tendsto_Dr.eventually_ge_atTop 20000, eventually_ge_atTop 1,
    t1.eventually_le_const (show (0 : ℝ) < 1 / 100 by norm_num),
    t5.eventually_le_const (show (0 : ℝ) < 1 / 100 by norm_num)] with r h1 h2 h3 h4
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast h2
  have r0 : (0 : ℝ) < r := by linarith
  rw [div_le_iff₀ r0] at h3 h4
  rw [pow_one] at h3
  refine ⟨h1, r1, by linarith, ?_⟩
  set d := Dr r with hd
  have hm : (mr r : ℝ) ≤ d ^ 4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ d ^ 4)).le
  have d4 : (7 : ℝ) ≤ d ^ 4 := by
    have : (20000 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    linarith [show (7 : ℝ) ≤ 20000 ^ 4 by norm_num]
  have : (2 * (mr r : ℝ) + 5) * (6 * d) ≤ (3 * d ^ 4) * (6 * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e : (3 * d ^ 4) * (6 * d) = 18 * d ^ 5 := by ring
  unfold pr
  rw [← hd]
  linarith

lemma tendsto_loss : Tendsto (fun r : ℕ => loss r / r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℕ => 10 ^ 7 * (Dr r ^ 11 / r)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow 11).const_mul (10 ^ 7 : ℝ)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_large] with r L
    have := L.D
    have : (0 : ℝ) ≤ Dr r := by linarith
    unfold loss
    positivity
  filter_upwards [eventually_large] with r L
  have h1 := L.D
  set d := Dr r with hd
  have d0 : (0 : ℝ) ≤ d := by linarith
  have d1 : (1 : ℝ) ≤ d := by linarith
  have hm : (mr r : ℝ) ≤ d ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ d ^ 4)).le
  have p1 : (2 : ℝ) ≤ d ^ 4 := by
    have := le_self_pow₀ d1 (show 4 ≠ 0 by norm_num)
    linarith
  have p0 : 0 ≤ pr r := by unfold pr; rw [← hd]; positivity
  have hp : pr r ≤ 42 * d ^ 5 := by
    have : (2 * (mr r : ℝ) + 5) * (6 * d) ≤ (7 * d ^ 4) * (6 * d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : (7 * d ^ 4) * (6 * d) = 42 * d ^ 5 := by ring
    unfold pr
    rw [← hd]
    linarith
  have p5 : (1 : ℝ) ≤ d ^ 5 := one_le_pow₀ d1
  have p10 : (1 : ℝ) ≤ d ^ 10 := one_le_pow₀ d1
  have q : pr r ^ 2 ≤ 1764 * d ^ 10 := by
    refine (pow_le_pow_left₀ p0 hp 2).trans_eq (by ring)
  have q5 : d ^ 5 ≤ d ^ 10 := pow_le_pow_right₀ d1 (by norm_num)
  have hM : (Mc r : ℝ) ≤ 100 * pr r ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h9 : (⌈9 * pr r⌉₊ : ℝ) ≤ 9 * pr r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN : (Nr r : ℝ) ≤ 200000 * d ^ 10 := by
    unfold Nr
    push_cast
    linarith
  have hl : loss r ≤ 10 ^ 7 * d ^ 11 := by
    have a : 12 * d * (Nr r : ℝ) ≤ 12 * d * (200000 * d ^ 10) :=
      mul_le_mul_of_nonneg_left hN (by linarith)
    have e : 12 * d * (200000 * d ^ 10) = 2400000 * d ^ 11 := by ring
    have b : d ≤ d ^ 11 := le_self_pow₀ d1 (by norm_num)
    unfold loss
    rw [← hd]
    linarith
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

/-! ### The highway event -/

/-- The small discs around the places. -/
noncomputable def dots (z : ℂ) (r : ℕ) : Set ℂ := ⋃ i ∈ Iic (2 * r), ball (place z r i) (tol r)

/-- The corridor holds one point near each place and no other point. -/
noncomputable def Sset (z : ℂ) (r : ℕ) : Set Law.Config :=
  {V | (∀ i ≤ 2 * r, (V.1 ∩ ball (place z r i) (tol r)).ncard = 1) ∧
    (V.1 ∩ (corridor z r \ dots z r)).ncard = 0}

lemma measurableSet_corridor (z : ℂ) (r : ℕ) : MeasurableSet (corridor z r) :=
  MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_closedBall

lemma isBounded_corridor (z : ℂ) (r : ℕ) : Bornology.IsBounded (corridor z r) :=
  (isBounded_closedBall (x := z) (r := r / 2 + 1)).subset fun _ hp =>
    mem_closedBall.2 (dist_centre_of_mem_corridor hp)

lemma ball_subset_corridor (z : ℂ) {r i : ℕ} (hi : i ≤ 2 * r) :
    ball (place z r i) (tol r) ⊆ corridor z r := fun p hp => by
  refine mem_corridor.2 ⟨i, hi, ?_⟩
  have := mem_ball.1 hp
  have := tol_le r
  linarith

lemma measurableSet_dots (z : ℂ) (r : ℕ) : MeasurableSet (dots z r) :=
  MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_ball

lemma isBounded_rest (z : ℂ) (r : ℕ) : Bornology.IsBounded (corridor z r \ dots z r) :=
  (isBounded_corridor z r).subset sdiff_subset

lemma measurableSet_count {A : Set ℂ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (s : Set ℕ) : MeasurableSet {V : Law.Config | (V.1 ∩ A).ncard ∈ s} :=
  Law.randomPoints.count A hA hAb (to_countable s).measurableSet

lemma measurableSet_Sset (z : ℂ) (r : ℕ) : MeasurableSet (Sset z r) := by
  have e : Sset z r = (⋂ i ∈ Iic (2 * r),
        {V : Law.Config | (V.1 ∩ ball (place z r i) (tol r)).ncard ∈ ({1} : Set ℕ)})
      ∩ {V : Law.Config | (V.1 ∩ (corridor z r \ dots z r)).ncard ∈ ({0} : Set ℕ)} := by
    ext V
    simp [Sset]
  rw [e]
  refine (MeasurableSet.biInter (to_countable _) fun i _ =>
    measurableSet_count measurableSet_ball isBounded_ball _).inter
    (measurableSet_count ((measurableSet_corridor z r).diff (measurableSet_dots z r))
      (isBounded_rest z r) _)

lemma dep_inter {B A : Set ℂ} (hAB : A ⊆ B) {V W : Law.Config} (e : V.1 ∩ B = W.1 ∩ B) :
    V.1 ∩ A = W.1 ∩ A := by
  have := congrArg (· ∩ A) e
  simpa only [inter_assoc, inter_eq_right.2 hAB] using this

lemma dep_Sset (z : ℂ) (r : ℕ) : Dep (corridor z r) (· ∈ Sset z r) := by
  intro V W e
  refine propext (and_congr (forall₂_congr fun i hi => ?_) ?_)
  · rw [dep_inter (ball_subset_corridor z hi) e]
  · rw [dep_inter (show corridor z r \ dots z r ⊆ corridor z r from sdiff_subset) e]

/-- The points of the highway. -/
lemma exists_highway {z : ℂ} {r : ℕ} {V : Law.Config} (hV : V ∈ Sset z r) :
    ∃ h : ℕ → ℂ, (∀ i ≤ 2 * r, dist (h i) (place z r i) < tol r) ∧
      V.1 ∩ corridor z r = h '' Iic (2 * r) := by
  have : ∀ i, ∃ a, i ≤ 2 * r → V.1 ∩ ball (place z r i) (tol r) = {a} := by
    intro i
    by_cases hi : i ≤ 2 * r
    · obtain ⟨a, ha⟩ := ncard_eq_one.1 (hV.1 i hi)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose h hh using this
  have mem : ∀ i ≤ 2 * r, h i ∈ V.1 ∧ h i ∈ ball (place z r i) (tol r) := by
    intro i hi
    have : h i ∈ V.1 ∩ ball (place z r i) (tol r) := by rw [hh i hi]; rfl
    exact this
  refine ⟨h, fun i hi => (mem i hi).2, Subset.antisymm (fun p hp => ?_) ?_⟩
  · have hd : p ∈ dots z r := by
      by_contra hd
      have fin : (V.1 ∩ (corridor z r \ dots z r)).Finite := by
        obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 (isBounded_rest z r)
        exact (V.2 R).subset (inter_subset_inter_right _ hR)
      have := (ncard_eq_zero fin).1 hV.2
      exact (this ▸ (show p ∈ V.1 ∩ (corridor z r \ dots z r) from ⟨hp.1, hp.2, hd⟩) :
        p ∈ (∅ : Set ℂ))
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hd
    have : p ∈ V.1 ∩ ball (place z r i) (tol r) := ⟨hp.1, hpi⟩
    rw [hh i hi] at this
    exact ⟨i, hi, (mem_singleton_iff.1 this).symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨(mem i hi).1, ball_subset_corridor z hi (mem i hi).2⟩

/-- The sets whose numbers of points describe `Sset`. -/
noncomputable def cellA (z : ℂ) (r : ℕ) (j : Fin (2 * r + 2)) : Set ℂ :=
  if (j : ℕ) ≤ 2 * r then ball (place z r j) (tol r) else corridor z r \ dots z r

lemma measurableSet_cellA (z : ℂ) (r : ℕ) (j : Fin (2 * r + 2)) : MeasurableSet (cellA z r j) := by
  unfold cellA
  split_ifs
  · exact measurableSet_ball
  · exact (measurableSet_corridor z r).diff (measurableSet_dots z r)

lemma volume_cellA (z : ℂ) (r : ℕ) (j : Fin (2 * r + 2)) :
    volume (cellA z r j) = volume (cellA 0 r j) := by
  have e : cellA z r j = (fun p => p + -z) ⁻¹' cellA 0 r j := by
    have place0 : ∀ i p, dist (p + -z) (place 0 r i) = dist p (place z r i) := by
      intro i p
      unfold place
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ring
    have d : ∀ p, p + -z ∈ dots 0 r ↔ p ∈ dots z r := by
      intro p
      simp only [dots, mem_iUnion, mem_ball, place0]
    have c : ∀ p, p + -z ∈ corridor 0 r ↔ p ∈ corridor z r := by
      intro p
      simp only [mem_corridor, place0]
    ext p
    unfold cellA
    split_ifs
    · simp only [mem_preimage, mem_ball, place0]
    · simp only [mem_preimage, Set.mem_sdiff, c, d]
  rw [e, measure_preimage_add_right]

lemma Sset_eq (z : ℂ) (r : ℕ) : Sset z r
    = {V | ∀ j, (V.1 ∩ cellA z r j).ncard = if (j : ℕ) ≤ 2 * r then 1 else 0} := by
  ext V
  constructor
  · intro h j
    unfold cellA
    split_ifs with hj
    · exact h.1 j hj
    · exact h.2
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h ⟨i, by omega⟩
      simpa [cellA, hi] using this
    · have := h ⟨2 * r + 1, by omega⟩
      simpa [cellA] using this

variable {Q : Measure Law.Config} [IsProbabilityMeasure Q]

/-- The highway event has the same positive probability at every place. -/
lemma Sset_prob (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (r : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∀ z, Q (Sset z r) = ENNReal.ofReal p := by
  set k : Fin (2 * r + 2) → ℕ := fun j => if (j : ℕ) ≤ 2 * r then 1 else 0 with hk
  set f : Fin (2 * r + 2) → ℝ := fun j => Real.exp (-(volume (cellA 0 r j)).toReal)
    * (volume (cellA 0 r j)).toReal ^ (k j) / ((k j)! : ℝ) with hf
  have pos : ∀ j, 0 < f j := by
    intro j
    have : 0 < (volume (cellA 0 r j)).toReal ^ (k j) := by
      rw [hk]
      dsimp only
      split_ifs with hj
      · rw [pow_one]
        unfold cellA
        rw [if_pos hj]
        exact ENNReal.toReal_pos (measure_ball_pos volume _ (tol_pos r)).ne'
          measure_ball_lt_top.ne
      · rw [pow_zero]; exact one_pos
    rw [hf]
    exact div_pos (mul_pos (Real.exp_pos _) this) (by exact_mod_cast Nat.factorial_pos _)
  refine ⟨∏ j, f j, Finset.prod_pos fun j _ => pos j, fun z => ?_⟩
  have hd : Pairwise (Function.onFun Disjoint (cellA z r)) := by
    have dot : ∀ j : Fin (2 * r + 2), (j : ℕ) ≤ 2 * r → ∀ l : Fin (2 * r + 2),
        ¬ (l : ℕ) ≤ 2 * r → Disjoint (cellA z r j) (cellA z r l) := by
      intro j hj l hl
      unfold cellA
      rw [if_pos hj, if_neg hl]
      exact disjoint_left.2 fun p hp hp' => hp'.2 (mem_iUnion₂.2 ⟨_, hj, hp⟩)
    intro j l hjl
    by_cases hj : (j : ℕ) ≤ 2 * r
    swap
    · by_cases hl : (l : ℕ) ≤ 2 * r
      · exact (dot l hl j hj).symm
      have := j.2
      have := l.2
      exact (hjl (Fin.ext (by omega))).elim
    by_cases hl : (l : ℕ) ≤ 2 * r
    swap
    · exact dot j hj l hl
    change Disjoint (cellA z r j) (cellA z r l)
    unfold cellA
    rw [if_pos hj, if_pos hl]
    refine ball_disjoint_ball ?_
    have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (l : ℕ)| := by
      have : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (l : ℕ)| :=
        Int.one_le_abs (by have := Fin.val_ne_of_ne hjl; omega)
      exact_mod_cast this
    rw [dist_place]
    have := tol_le r
    linarith
  have hb : ∀ j, Bornology.IsBounded (cellA z r j) := by
    intro j
    unfold cellA
    split_ifs
    · exact isBounded_ball
    · exact isBounded_rest z r
  rw [Sset_eq, hQ.law _ (cellA z r) (measurableSet_cellA z r) hb hd,
    ENNReal.ofReal_prod_of_nonneg fun j _ => (pos j).le]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hf]
  dsimp only
  rw [volume_cellA]

/-! ### The good event -/

/-- A point of the grid of spacing `s` around `z`. -/
noncomputable def gp (s : ℝ) (z : ℂ) (k : ℤ × ℤ) : ℂ := z + ⟨s * k.1, s * k.2⟩

/-- The square of indices. -/
noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

lemma card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [box, Finset.card_product, Int.card_Icc, this, sq]

lemma exists_gp {s L : ℝ} (hs : 0 < s) {n : ℕ} (hn : L / s + 1 ≤ n) {z q : ℂ}
    (hq : dist q z ≤ L) : ∃ k ∈ box n, dist q (gp s z k) ≤ 2 * s := by
  have one : ∀ x : ℝ, |x| ≤ L → ⌊x / s⌋ ∈ Finset.Icc (-(n : ℤ)) n ∧ |x - s * ⌊x / s⌋| ≤ s := by
    intro x hx
    have f1 := Int.floor_le (x / s)
    have f2 := Int.lt_floor_add_one (x / s)
    have a : |x / s| ≤ L / s := by
      rw [abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right hx hs.le
    rw [abs_le] at a
    constructor
    · rw [Finset.mem_Icc]
      constructor
      · have : -(n : ℝ) ≤ ⌊x / s⌋ := by linarith
        exact_mod_cast this
      · have : (⌊x / s⌋ : ℝ) ≤ n := by linarith
        exact_mod_cast this
    · rw [le_div_iff₀ hs] at f1
      rw [div_lt_iff₀ hs] at f2
      rw [abs_le]
      constructor <;> linarith
  rw [dist_eq_norm] at hq
  obtain ⟨a1, a2⟩ := one _ ((Complex.abs_re_le_norm _).trans hq)
  obtain ⟨b1, b2⟩ := one _ ((Complex.abs_im_le_norm _).trans hq)
  refine ⟨(⌊(q - z).re / s⌋, ⌊(q - z).im / s⌋), Finset.mem_product.2 ⟨a1, b1⟩, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (q - gp s z (⌊(q - z).re / s⌋, ⌊(q - z).im / s⌋)).re
      = (q - z).re - s * ⌊(q - z).re / s⌋ := by
    simp only [gp, Complex.sub_re, Complex.add_re]
    ring
  have e2 : (q - gp s z (⌊(q - z).re / s⌋, ⌊(q - z).im / s⌋)).im
      = (q - z).im - s * ⌊(q - z).im / s⌋ := by
    simp only [gp, Complex.sub_im, Complex.add_im]
    ring
  rw [e1, e2]
  linarith

/-- The number of grid steps for the dense condition. -/
noncomputable def nd (r : ℕ) : ℕ := ⌈200 * r / Dr r⌉₊

/-- The number of grid steps for the count condition. -/
noncomputable def nc (r : ℕ) : ℕ := ⌈3 * r / pr r⌉₊ + 1

/-- Points outside the corridor in every disc of radius `D / 4`. -/
noncomputable def Dense' (z : ℂ) (r : ℕ) : Set Law.Config :=
  {V | ∀ k ∈ box (nd r),
    (V.1 ∩ (ball (gp (Dr r / 16) z k) (Dr r / 16) \ corridor z r)).ncard ≠ 0}

/-- Not too many points outside the corridor. -/
noncomputable def Count' (z : ℂ) (r : ℕ) : Set Law.Config :=
  {V | ∀ k ∈ box (nc r),
    (V.1 ∩ (closedBall (gp (pr r) z k) (3 * pr r) \ corridor z r)).ncard ≤ Mc r}

/-- A long chain near `z`. -/
noncomputable def Chain' (z : ℂ) (r : ℕ) : Set Law.Config :=
  {V | WChain V.1 (V.1 ∩ corridor z r) (6 * Dr r) z (3 * r) (mr r)}

/-- The good event. -/
noncomputable def Gset (z : ℂ) (r : ℕ) : Set Law.Config := Dense' z r ∩ Count' z r ∩ (Chain' z r)ᶜ

lemma measurableSet_Dense (z : ℂ) (r : ℕ) : MeasurableSet (Dense' z r) := by
  have e : Dense' z r = ⋂ k ∈ box (nd r), {V : Law.Config |
      (V.1 ∩ (ball (gp (Dr r / 16) z k) (Dr r / 16) \ corridor z r)).ncard ∈ ({0}ᶜ : Set ℕ)} := by
    ext V
    simp [Dense']
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ => measurableSet_count
    (measurableSet_ball.diff (measurableSet_corridor z r)) (isBounded_ball.subset sdiff_subset) _

lemma measurableSet_Count (z : ℂ) (r : ℕ) : MeasurableSet (Count' z r) := by
  have e : Count' z r = ⋂ k ∈ box (nc r), {V : Law.Config |
      (V.1 ∩ (closedBall (gp (pr r) z k) (3 * pr r) \ corridor z r)).ncard ∈ Iic (Mc r)} := by
    ext V
    simp [Count']
  rw [e]
  exact Finset.measurableSet_biInter _ fun k _ => measurableSet_count
    (measurableSet_closedBall.diff (measurableSet_corridor z r))
    (isBounded_closedBall.subset sdiff_subset) _

/-- A chain near the highway is an event. -/
lemma measurableSet_wchain (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {K : Set ℂ}
    (hK : MeasurableSet K) (D : ℝ) (x : ℂ) (R : ℝ) (m : ℕ) :
    MeasurableSet {V : Law.Config | WChain V.1 (V.1 ∩ K) D x R m} := by
  classical
  -- `b` says for which steps the anchor is a point of the highway
  let ι : (Fin m → Bool) → Type := fun b => Fin (m + 1) ⊕ {i : Fin m // b i = true}
  let an : ∀ b : Fin m → Bool, (ι b → ℂ) → Fin m → ℂ := fun b f i =>
    if h : b i = true then f (Sum.inr ⟨i, h⟩) else f (Sum.inl i.castSucc)
  let C : ∀ b : Fin m → Bool, Set (ι b → ℂ) := fun b =>
    {f | (∀ i, f (Sum.inl i) ∉ K) ∧ (∀ i, f (Sum.inr i) ∈ K) ∧ dist x (f (Sum.inl 0)) ≤ R ∧
      (∀ i : Fin m, b i = true → dist (f (Sum.inl i.castSucc)) (an b f i) < D) ∧
      (∀ i : Fin m, dist (an b f i) (f (Sum.inl i.succ)) < D) ∧
      ∀ i j : Fin m, i < j → dist (an b f j) (f (Sum.inl j.succ))
        < dist (an b f i) (f (Sum.inl i.succ))}
  have anm : ∀ b i, Measurable fun f : ι b → ℂ => an b f i := by
    intro b i
    by_cases h : b i = true
    · simp only [an, dif_pos h]
      exact measurable_pi_apply (Sum.inr ⟨i, h⟩ : ι b)
    · simp only [an, dif_neg h]
      exact measurable_pi_apply (Sum.inl i.castSucc : ι b)
  have Cm : ∀ b, MeasurableSet (C b) := by
    intro b
    have p : ∀ j : ι b, Measurable fun f : ι b → ℂ => f j := fun j => measurable_pi_apply j
    have dm : ∀ i : Fin m, Measurable fun f : ι b → ℂ => dist (an b f i) (f (Sum.inl i.succ)) :=
      fun i => (anm b i).dist (p _)
    have e : C b = (⋂ i, (fun f : ι b → ℂ => f (Sum.inl i)) ⁻¹' Kᶜ)
        ∩ (⋂ i, (fun f : ι b → ℂ => f (Sum.inr i)) ⁻¹' K)
        ∩ {f | dist x (f (Sum.inl 0)) ≤ R}
        ∩ (⋂ i : Fin m, ⋂ _ : b i = true, {f | dist (f (Sum.inl i.castSucc)) (an b f i) < D})
        ∩ (⋂ i : Fin m, {f | dist (an b f i) (f (Sum.inl i.succ)) < D})
        ∩ ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i < j,
          {f | dist (an b f j) (f (Sum.inl j.succ)) < dist (an b f i) (f (Sum.inl i.succ))} := by
      ext f
      simp only [C, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff, and_assoc]
    rw [e]
    refine ((((MeasurableSet.iInter fun i => (p _) hK.compl).inter
      (MeasurableSet.iInter fun i => (p _) hK)).inter
      (measurableSet_le (measurable_const.dist (p _)) measurable_const)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((p _).dist (anm b i)) measurable_const)).inter
      (MeasurableSet.iInter fun i => measurableSet_lt (dm i) measurable_const) |>.inter ?_
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (dm j) (dm i)
  have e : {V : Law.Config | WChain V.1 (V.1 ∩ K) D x R m}
      = ⋃ b : Fin m → Bool, {V : Law.Config | ∃ f ∈ C b, Function.Injective f ∧ ∀ j, f j ∈ V.1} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y, a, hinj, hy, h0, ha, hainj, had, hanti⟩
      set b : Fin m → Bool := fun i => decide (a i ∈ V.1 ∩ K) with hb
      have bt : ∀ i, b i = true ↔ a i ∈ V.1 ∩ K := fun i => decide_eq_true_iff
      set f : ι b → ℂ := Sum.elim y fun i => a i.1 with hf
      have e : ∀ i, an b f i = a i := by
        intro i
        by_cases h : b i = true
        · simp only [an, dif_pos h, hf, Sum.elim_inr]
        · simp only [an, dif_neg h, hf, Sum.elim_inl]
          rcases ha i with h' | h'
          · exact h'.symm
          · exact (h ((bt i).2 h'.1)).elim
      have yK : ∀ i, y i ∉ K := fun i h => (hy i).2 ⟨(hy i).1, h⟩
      have aK : ∀ i : {i : Fin m // b i = true}, a i.1 ∈ V.1 ∩ K := fun i => (bt i.1).1 i.2
      refine ⟨b, f, ⟨yK, fun i => (aK i).2, h0, fun i hi => ?_, fun i => by rw [e]; exact had i,
        fun i j hij => by rw [e, e]; exact hanti hij⟩, ?_, ?_⟩
      · rw [e]
        rcases ha i with h' | h'
        · have := (bt i).1 hi
          rw [h'] at this
          exact (yK _ this.2).elim
        · exact h'.2
      · rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hinj h)
        · change y i = a j.1 at h
          exact (yK i (h ▸ (aK j).2)).elim
        · change a i.1 = y j at h
          exact (yK j (h ▸ (aK i).2)).elim
        · change a i.1 = a j.1 at h
          exact congrArg Sum.inr (Subtype.ext (hainj _ _ (aK i) h))
      · rintro (i | i)
        · exact (hy i).1
        · exact (aK i).1
    · rintro ⟨b, f, ⟨c1, c2, c3, c4, c5, c6⟩, hinj, hmem⟩
      have aH : ∀ i, an b f i ∈ V.1 ∩ K → b i = true := by
        intro i h
        by_contra hb
        simp only [an, dif_neg hb] at h
        exact c1 _ h.2
      refine ⟨fun i => f (Sum.inl i), an b f, fun i j h => Sum.inl.inj (hinj h),
        fun i => ⟨hmem _, fun h => c1 i h.2⟩, c3, fun i => ?_, fun i j hi h => ?_, c5,
        fun i j hij => c6 i j hij⟩
      · by_cases h : b i = true
        · refine Or.inr ⟨?_, c4 i h⟩
          simp only [an, dif_pos h]
          exact ⟨hmem _, c2 _⟩
        · exact Or.inl (by simp only [an, dif_neg h])
      · have hj : an b f j ∈ V.1 ∩ K := h ▸ hi
        have bi := aH i hi
        have bj := aH j hj
        simp only [an, dif_pos bi, dif_pos bj] at h
        exact congrArg Subtype.val (Sum.inr.inj (hinj h))
  rw [e]
  refine MeasurableSet.iUnion fun b => ?_
  have : Fintype (ι b) := by unfold ι; infer_instance
  set σ := Fintype.equivFin (ι b) with hσ
  set B : Set (Fin (Fintype.card (ι b)) → ℂ) := (fun g => g ∘ σ) ⁻¹' C b with hB
  have Bm : MeasurableSet B :=
    (Cm b).preimage (Measurable.of_eval fun j => measurable_pi_apply (σ j))
  have e2 : {V : Law.Config | ∃ f ∈ C b, Function.Injective f ∧ ∀ j, f j ∈ V.1}
      = {V : Law.Config | Measure.count (tuples V.1 (Fintype.card (ι b)) ∩ B) ≠ 0} := by
    ext V
    rw [mem_setOf_eq, mem_setOf_eq, Ne, Measure.count_eq_zero_iff, ← Ne,
      ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨f, hf, hinj, hmem⟩
      refine ⟨f ∘ σ.symm, ⟨hinj.comp σ.symm.injective, fun i => hmem _⟩, ?_⟩
      change (f ∘ σ.symm) ∘ σ ∈ C b
      have : (f ∘ σ.symm) ∘ σ = f := funext fun j => by simp
      rwa [this]
    · rintro ⟨g, ⟨ginj, gmem⟩, gB⟩
      exact ⟨g ∘ σ, gB, ginj.comp σ.injective, fun j => gmem _⟩
  rw [e2]
  exact (hQ.campbell Bm).1 (measurableSet_singleton 0).compl

lemma measurableSet_Gset (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) (z : ℂ) (r : ℕ) :
    MeasurableSet (Gset z r) :=
  ((measurableSet_Dense z r).inter (measurableSet_Count z r)).inter
    (measurableSet_wchain hQ (measurableSet_corridor z r) _ _ _ _).compl

/-! ### The probability of a failure -/

lemma volume_ball_toReal (a : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume (ball a s) = ENNReal.ofReal (π * s ^ 2) := by
  rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul pi_pos.le, ENNReal.ofReal_pow hs,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

lemma volume_closedBall_toReal (a : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedBall a s) = ENNReal.ofReal (π * s ^ 2) := by
  rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul pi_pos.le, ENNReal.ofReal_pow hs,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- The probability that a bounded set has no point. -/
lemma measure_void (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {A : Set ℂ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Q {V : Law.Config | (V.1 ∩ A).ncard = 0} = ENNReal.ofReal (Real.exp (-(volume A).toReal)) := by
  have h := hQ.law 1 (fun _ => A) (fun _ => hA) (fun _ => hAb)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => 0)
  simpa using h

lemma inv_cube {r : ℕ} (L : Large r) : Real.exp (-(3 * Dr r)) = (1 / r : ℝ) ^ 3 := by
  have r0 : (0 : ℝ) < r := by linarith [L.r1]
  rw [show -(3 * Dr r) = (3 : ℕ) * (-Dr r) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
    Dr, Real.exp_log r0, one_div]

lemma prob_Dense (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {r : ℕ} (L : Large r)
    (z : ℂ) : Q (Dense' z r)ᶜ ≤ ENNReal.ofReal (300000 / r) := by
  have D0 := L.D
  set D := Dr r with hD
  have r1 := L.r1
  have r0 : (0 : ℝ) < r := by linarith
  -- one disc
  have one : ∀ k, Q {V : Law.Config |
      (V.1 ∩ (ball (gp (D / 16) z k) (D / 16) \ corridor z r)).ncard = 0}
        ≤ ENNReal.ofReal ((1 / r : ℝ) ^ 3) := by
    intro k
    set c := gp (D / 16) z k with hc
    obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, |t| = D / 32 ∧ D / 32 ≤ |c.im + t - z.im| := by
      rcases le_total z.im c.im with h | h
      · refine ⟨D / 32, abs_of_nonneg (by linarith), ?_⟩
        rw [abs_of_nonneg (by linarith)]; linarith
      · refine ⟨-(D / 32), by rw [abs_neg, abs_of_nonneg (by linarith)], ?_⟩
        rw [abs_of_nonpos (by linarith)]; linarith
    set c' : ℂ := c + (t : ℂ) * Complex.I with hc'
    have sub : ball c' (D / 64) ⊆ ball c (D / 16) \ corridor z r := by
      intro p hp
      rw [mem_ball] at hp
      constructor
      · have h1 : dist c' c = D / 32 := by
          rw [hc', dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, ht]
        have := dist_triangle p c' c
        rw [mem_ball]
        linarith
      · intro hK
        obtain ⟨i, -, hi⟩ := mem_corridor.1 hK
        have h1 : |p.im - z.im| ≤ 1 := by
          have e : (p - place z r i).im = p.im - z.im := by
            simp [place, Complex.sub_im, Complex.add_im]
          rw [← e]
          rw [dist_eq_norm] at hi
          exact (Complex.abs_im_le_norm _).trans hi
        have h2 : |p.im - c'.im| < D / 64 := by
          rw [← Complex.sub_im]
          rw [dist_eq_norm] at hp
          exact (Complex.abs_im_le_norm _).trans_lt hp
        have e : c'.im = c.im + t := by simp [hc']
        rw [e, abs_sub_comm] at h2
        have := abs_sub_le (c.im + t) p.im z.im
        linarith
    have hb : Bornology.IsBounded (ball c (D / 16) \ corridor z r) :=
      isBounded_ball.subset sdiff_subset
    rw [measure_void hQ (A := ball c (D / 16) \ corridor z r)
      (measurableSet_ball.diff (measurableSet_corridor z r)) hb]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← inv_cube L, ← hD]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h := measure_mono (μ := volume) sub
    rw [volume_ball_toReal c' (by linarith)] at h
    have := ENNReal.toReal_mono (hb.measure_lt_top).ne h
    rw [ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (sq_nonneg _))] at this
    refine le_trans ?_ this
    have h3 := pi_gt_three
    have a : 3 * D ≤ 3 * (D / 64) ^ 2 := by nlinarith
    exact a.trans (mul_le_mul_of_nonneg_right h3.le (sq_nonneg _))
  have sub : (Dense' z r)ᶜ ⊆ ⋃ k ∈ box (nd r), {V : Law.Config |
      (V.1 ∩ (ball (gp (D / 16) z k) (D / 16) \ corridor z r)).ncard = 0} := by
    intro V hV
    simp only [Dense', mem_compl_iff, mem_setOf_eq, not_forall, not_not] at hV
    obtain ⟨k, hk, h⟩ := hV
    exact mem_iUnion₂.2 ⟨k, hk, h⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (nd r : ℝ) ≤ 200 * r / D + 1 := (Nat.ceil_lt_add_one (div_nonneg (by linarith)
    (by linarith))).le
  have h2 : 200 * (r : ℝ) / D ≤ r := by
    rw [div_le_iff₀ (by linarith), mul_comm (r : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) r0.le
  have h3 : ((2 * nd r + 1 : ℕ) : ℝ) ≤ 5 * r := by
    push_cast; linarith
  have h4 : (((2 * nd r + 1) ^ 2 : ℕ) : ℝ) ≤ (5 * r) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  have e : (5 * (r : ℝ)) ^ 2 * (1 / r) ^ 3 = 25 / r := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by norm_num) r0.le

lemma prob_Count (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {r : ℕ} (L : Large r)
    (z : ℂ) : Q (Count' z r)ᶜ ≤ ENNReal.ofReal (300000 / r) := by
  have D0 := L.D
  have r1 := L.r1
  have r0 : (0 : ℝ) < r := by linarith
  set p := pr r with hp
  have p4 := L.pr_ge
  rw [← hp] at p4
  have pD : Dr r ≤ p := (le_self_pow₀ (by linarith) (by norm_num)).trans p4
  have p0 : (20000 : ℝ) ≤ p := by linarith
  set j := Mc r with hj
  have jp : 100 * p ^ 2 ≤ (j : ℝ) := Nat.le_ceil _
  have j15 : 15 * Dr r ≤ (j : ℝ) := by
    have h1 : p ≤ p ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have j0 : (0 : ℝ) < j := by linarith
  have one : ∀ k, Q {V : Law.Config |
      j < (V.1 ∩ (closedBall (gp p z k) (3 * p) \ corridor z r)).ncard}
        ≤ ENNReal.ofReal ((1 / r : ℝ) ^ 3) := by
    intro k
    set A := closedBall (gp p z k) (3 * p) \ corridor z r with hA
    have Am : MeasurableSet A := measurableSet_closedBall.diff (measurableSet_corridor z r)
    have Ab : Bornology.IsBounded A := isBounded_closedBall.subset sdiff_subset
    have h := Linear.measure_many_le hQ Am Ab j
    have hv : volume A ≤ ENNReal.ofReal (29 * p ^ 2) := by
      refine (measure_mono sdiff_subset).trans ?_
      rw [volume_closedBall_toReal _ (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := pi_lt_d2
      have e : π * (3 * p) ^ 2 = 9 * π * p ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : Q {V : Law.Config | j ≤ (V.1 ∩ A).ncard}
        ≤ ENNReal.ofReal ((29 * p ^ 2) ^ j / (j ! : ℝ)) := by
      have jf : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
      rw [ENNReal.ofReal_div_of_pos jf, ENNReal.ofReal_natCast,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Nat.factorial_ne_zero j))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm,
        ENNReal.ofReal_pow (by positivity)]
      exact h.trans (pow_le_pow_left₀ zero_le hv j)
    have h3 : (29 * p ^ 2) ^ j / (j ! : ℝ) ≤ (1 / r : ℝ) ^ 3 := by
      refine (Linear.pow_div_factorial_le (by positivity) j).trans ?_
      have h4 : Real.exp 1 * (29 * p ^ 2) / j ≤ Real.exp (-(1 / 5)) := by
        have a : Real.exp 1 * (29 * p ^ 2) / j ≤ 4 / 5 := by
          rw [div_le_iff₀ j0]
          have e1 := Real.exp_one_lt_d9
          have : Real.exp 1 * (29 * p ^ 2) ≤ (2.75 : ℝ) * (29 * p ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          nlinarith
        have b := Real.add_one_le_exp (-(1 / 5) : ℝ)
        linarith
      refine (pow_le_pow_left₀ (by positivity) h4 j).trans ?_
      rw [← Real.exp_nat_mul, ← inv_cube L]
      exact Real.exp_le_exp.2 (by linarith)
    refine (measure_mono fun V hV => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal h3))
    exact le_of_lt (show j < _ from hV)
  have sub : (Count' z r)ᶜ ⊆ ⋃ k ∈ box (nc r), {V : Law.Config |
      j < (V.1 ∩ (closedBall (gp p z k) (3 * p) \ corridor z r)).ncard} := by
    intro V hV
    simp only [Count', mem_compl_iff, mem_setOf_eq, not_forall, not_le] at hV
    obtain ⟨k, hk, h⟩ := hV
    exact mem_iUnion₂.2 ⟨k, hk, h⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => one k).trans ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (nc r : ℝ) ≤ 3 * r / p + 2 := by
    unfold nc
    rw [← hp]
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * r / p by
      exact div_nonneg (by linarith) (by linarith))).le
    push_cast
    linarith
  have h2 : 3 * (r : ℝ) / p ≤ r := by
    rw [div_le_iff₀ (by linarith), mul_comm (r : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) r0.le
  have h3 : ((2 * nc r + 1 : ℕ) : ℝ) ≤ 7 * r := by
    push_cast; linarith
  have h4 : (((2 * nc r + 1) ^ 2 : ℕ) : ℝ) ≤ (7 * r) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  have e : (7 * (r : ℝ)) ^ 2 * (1 / r) ^ 3 = 49 / r := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by norm_num) r0.le

/-- The chain probability for one filling of the corridor. -/
lemma prob_Chain (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {r : ℕ} (L : Large r)
    (z : ℂ) {b : Law.Config} (hb : b ∈ Sset z r) :
    Q {a | swap (corridor z r) (b, a) ∈ Chain' z r} ≤ ENNReal.ofReal (300000 / r) := by
  have D0 := L.D
  set D := Dr r with hD
  have r1 := L.r1
  have r0 : (0 : ℝ) < r := by linarith
  set m := mr r with hm
  have m4 := L.D4
  rw [← hm, ← hD] at m4
  obtain ⟨h, near, inside⟩ := exists_highway hb
  set g : ℤ → ℂ := fun j => h j.toNat with hg
  have hH : ∀ a ∈ b.1 ∩ corridor z r, ∃ j : ℤ, a = g j ∧
      |a.re - (place z r 0).re - j / 2| ≤ 1 / 4 := by
    intro a ha
    rw [inside] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    refine ⟨i, by simp [hg], ?_⟩
    have e : (h i).re - (place z r 0).re - ((i : ℤ) : ℝ) / 2 = (h i - place z r i).re := by
      simp [place, Complex.sub_re, Complex.add_re]
      ring
    rw [e]
    have := near i hi
    rw [dist_eq_norm] at this
    have := Complex.abs_re_le_norm (h i - place z r i)
    have := tol_le r
    linarith
  have sub : {a : Law.Config | swap (corridor z r) (b, a) ∈ Chain' z r}
      ⊆ {a | ∃ V : Set ℂ, V \ (b.1 ∩ corridor z r) ⊆ a.1 ∧
          WChain V (b.1 ∩ corridor z r) (6 * D) z (3 * r) m} := by
    intro a ha
    have e : (swap (corridor z r) (b, a)).1 ∩ corridor z r = b.1 ∩ corridor z r :=
      Law.mix_inter_of_subset subset_rfl
    refine ⟨(swap (corridor z r) (b, a)).1, fun v hv => ?_, ?_⟩
    · rcases hv.1 with h1 | h1
      · exact (hv.2 h1).elim
      · exact h1.1
    · change WChain _ ((swap (corridor z r) (b, a)).1 ∩ corridor z r) _ _ _ _ at ha
      rwa [e] at ha
  refine (measure_mono sub).trans ((measure_wchain_le hQ (place z r 0) (6 * D) g hH z
    (3 * r) m).trans ?_)
  have hR : (reach (6 * D) : ℝ) ≤ 13 * D := by
    unfold reach
    push_cast
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (6 * D) by linarith)).le
    linarith
  have hc : ((2 * reach (6 * D) + 2 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (30 * D) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith
  rw [volume_closedBall_toReal z (by positivity : (0 : ℝ) ≤ 3 * r),
    volume_ball_toReal 0 (by linarith : (0 : ℝ) ≤ 6 * D)]
  have mf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine (mul_le_mul_left (pow_le_pow_left₀ zero_le hc m) _).trans ?_
  rw [← ENNReal.ofReal_natCast (m !), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos mf,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := pi_lt_d2
  have key : (30 * D) ^ m * ((π * (6 * D) ^ 2) ^ m / (m ! : ℝ)) ≤ (1 / r : ℝ) ^ 3 := by
    rw [mul_div_assoc', ← mul_pow]
    have hx : 30 * D * (π * (6 * D) ^ 2) ≤ 3500 * D ^ 3 := by
      have e : 30 * D * (π * (6 * D) ^ 2) = 1080 * π * D ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    have hx0 : 0 ≤ 30 * D * (π * (6 * D) ^ 2) := by
      have : 0 ≤ D := by linarith
      positivity
    refine (Linear.pow_div_factorial_le hx0 m).trans ?_
    have m0 : (0 : ℝ) < m := lt_of_lt_of_le (pow_pos (by linarith) 4) m4
    have h4 : Real.exp 1 * (30 * D * (π * (6 * D) ^ 2)) / m ≤ Real.exp (-(1 / 2)) := by
      have a : Real.exp 1 * (30 * D * (π * (6 * D) ^ 2)) / m ≤ 1 / 2 := by
        rw [div_le_iff₀ m0]
        have e1 := Real.exp_one_lt_d9
        have b1 : Real.exp 1 * (30 * D * (π * (6 * D) ^ 2)) ≤ 2.75 * (3500 * D ^ 3) :=
          mul_le_mul (by linarith) hx hx0 (by norm_num)
        have b2 : 20000 * D ^ 3 ≤ D ^ 4 := by
          rw [show D ^ 4 = D * D ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right D0 (pow_nonneg (by linarith) _)
        have : 0 ≤ D ^ 3 := pow_nonneg (by linarith) _
        linarith
      have b := Real.add_one_le_exp (-(1 / 2) : ℝ)
      linarith
    refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le hx0) m0.le) h4 m).trans ?_
    rw [← Real.exp_nat_mul, ← inv_cube L, ← hD]
    refine Real.exp_le_exp.2 ?_
    have : 6 * D ≤ D ^ 4 := by
      have : (6 : ℝ) ≤ D ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      rw [show D ^ 4 = D ^ 3 * D by ring]
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  have e : (30 * D) ^ m * (π * (3 * r) ^ 2 * ((π * (6 * D) ^ 2) ^ m / (m ! : ℝ)))
      = π * (3 * r) ^ 2 * ((30 * D) ^ m * ((π * (6 * D) ^ 2) ^ m / (m ! : ℝ))) := by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
  have e2 : π * (3 * (r : ℝ)) ^ 2 * (1 / r) ^ 3 = 9 * π / r := by field_simp; ring
  rw [e2]
  exact div_le_div_of_nonneg_right (by linarith) r0.le

/-- **Given the highway, the good event fails with probability `O(1/r)`.** -/
lemma prob_bad (hQ : IsPoissonProcess Q fun V : Law.Config => V.1) {r : ℕ} (L : Large r) (z : ℂ) :
    Q (Sset z r ∩ (Gset z r)ᶜ) ≤ Q (Sset z r) * ENNReal.ofReal (900000 / r) := by
  have r0 : (0 : ℝ) < r := by linarith [L.r1]
  have Km := measurableSet_corridor z r
  have outside : ∀ t : Set Law.Config, MeasurableSet t → Dep (corridor z r)ᶜ (· ∈ t) →
      Q (Sset z r ∩ t) = Q (Sset z r) * Q t := fun t ht dt =>
    measure_inter_dep hQ Km (measurableSet_Sset z r) ht (dep_Sset z r) dt
  have sdiffK : ∀ A : Set ℂ, A \ corridor z r ⊆ (corridor z r)ᶜ := fun A v hv => hv.2
  have d1 : Dep (corridor z r)ᶜ (· ∈ (Dense' z r)ᶜ) := by
    intro V W e
    refine propext (not_congr (forall₂_congr fun k _ => ?_))
    rw [dep_inter (sdiffK _) e]
  have d2 : Dep (corridor z r)ᶜ (· ∈ (Count' z r)ᶜ) := by
    intro V W e
    refine propext (not_congr (forall₂_congr fun k _ => ?_))
    rw [dep_inter (sdiffK _) e]
  have h1 : Q (Sset z r ∩ (Dense' z r)ᶜ) ≤ Q (Sset z r) * ENNReal.ofReal (300000 / r) := by
    rw [outside _ (measurableSet_Dense z r).compl d1]
    exact mul_le_mul_right (prob_Dense hQ L z) _
  have h2 : Q (Sset z r ∩ (Count' z r)ᶜ) ≤ Q (Sset z r) * ENNReal.ofReal (300000 / r) := by
    rw [outside _ (measurableSet_Count z r).compl d2]
    exact mul_le_mul_right (prob_Count hQ L z) _
  have h3 : Q (Sset z r ∩ Chain' z r) ≤ Q (Sset z r) * ENNReal.ofReal (300000 / r) := by
    have Cm : MeasurableSet (Chain' z r) := measurableSet_wchain hQ Km _ _ _ _
    have mp := preserving hQ Km
    have Em := (measurableSet_Sset z r).inter Cm
    rw [← mp.measure_preimage Em.nullMeasurableSet, Measure.prod_apply (mp.measurable Em)]
    have le : ∀ b : Law.Config, Q (Prod.mk b ⁻¹' (swap (corridor z r) ⁻¹' (Sset z r ∩ Chain' z r)))
        ≤ (Sset z r).indicator (fun _ => ENNReal.ofReal (300000 / r)) b := by
      intro b
      have es : ∀ a, (swap (corridor z r) (b, a) ∈ Sset z r) = (b ∈ Sset z r) := fun a =>
        (dep_Sset z r).swap_in subset_rfl b a
      by_cases hb : b ∈ Sset z r
      · rw [indicator_of_mem hb]
        refine le_trans (measure_mono ?_) (prob_Chain hQ L z hb)
        intro a ha
        simp only [mem_preimage, mem_inter_iff] at ha
        exact ha.2
      · have : Prod.mk b ⁻¹' (swap (corridor z r) ⁻¹' (Sset z r ∩ Chain' z r)) = ∅ :=
          by
            ext a
            simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            exact fun h _ => hb ((es a).mp h)
        rw [this, measure_empty]
        exact zero_le
    refine (lintegral_mono le).trans (le_of_eq ?_)
    rw [lintegral_indicator_const (measurableSet_Sset z r), mul_comm]
  have sub : Sset z r ∩ (Gset z r)ᶜ ⊆ (Sset z r ∩ (Dense' z r)ᶜ) ∪ (Sset z r ∩ (Count' z r)ᶜ)
      ∪ (Sset z r ∩ Chain' z r) := by
    rintro V ⟨hS, hG⟩
    by_cases a : V ∈ Dense' z r
    swap
    · exact Or.inl (Or.inl ⟨hS, a⟩)
    by_cases b : V ∈ Count' z r
    swap
    · exact Or.inl (Or.inr ⟨hS, b⟩)
    by_cases c : V ∈ Chain' z r
    · exact Or.inr ⟨hS, c⟩
    exact (hG ⟨⟨a, b⟩, c⟩).elim
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end P71
end ProximityRoutesKPZ
