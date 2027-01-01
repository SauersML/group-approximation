/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A smooth neighbourhood of a cubical complex

For a finite complex `K` of lattice cubes in `R^d`, choose for each coordinate `a i` of a point `a`,
independently, with probability `t (a i)` the unit interval that contains `a i`, and otherwise the
nearest integer.  The product is a random cube, and `F a` is the probability that it lies in `K`.
`F` is smooth, it is `1` on `K`, it vanishes far from `K`, and it has no critical point with
`0 < F < 1` (`fderiv_ne_zero`).  So `{F >= 1/2}` is a smooth compact neighbourhood of `K`.
-/

@[expose] public section

open Set Topology Real Filter
open scoped ContDiff BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Thicken

/-! ## The step function -/

/-- A smooth step from `0` to `1`. -/
def step (x : ℝ) : ℝ := Real.smoothTransition x

theorem hasDerivAt_glue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have h1 := ((hasDerivAt_inv hx.ne').neg).exp
    rwa [neg_neg] at h1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.2 hy]

/-- The derivative of the step is positive inside. -/
theorem hasDerivAt_step {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ c, 0 < c ∧ HasDerivAt step c x := by
  have ha := hasDerivAt_glue h0
  have hb := (hasDerivAt_glue (sub_pos.2 h1)).comp x ((hasDerivAt_id x).const_sub 1)
  have pa := expNegInvGlue.pos_of_pos h0
  have pb := expNegInvGlue.pos_of_pos (sub_pos.2 h1)
  have hd : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := (add_pos pa pb).ne'
  have h := ha.div (ha.add hb) hd
  refine ⟨_, ?_, h⟩
  refine div_pos ?_ (pow_pos (add_pos pa pb) 2)
  have da : 0 < Real.exp (-x⁻¹) * (x ^ 2)⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos h0 2))
  have db : 0 < Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ :=
    mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos (sub_pos.2 h1) 2))
  simp only [Pi.add_apply, Function.comp_apply, id_eq]
  nlinarith [mul_pos da pb, mul_pos db pa]

/-- The probability to choose the interval: `0` at distance at most `ε` from the integers, `1` at
distance at least `2 ε`. -/
def prob (ε x : ℝ) : ℝ :=
  step ((cos (2 * π * ε) - cos (2 * π * x)) / (cos (2 * π * ε) - cos (2 * π * (2 * ε))))

variable {ε : ℝ}

theorem contDiff_prob : ContDiff ℝ ∞ (prob ε) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)

theorem prob_nonneg (x : ℝ) : 0 ≤ prob ε x := Real.smoothTransition.nonneg _

theorem prob_le_one (x : ℝ) : prob ε x ≤ 1 := Real.smoothTransition.le_one _

theorem den_pos (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    0 < cos (2 * π * ε) - cos (2 * π * (2 * ε)) := by
  have hp := pi_pos
  refine sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
  · nlinarith
  · nlinarith

theorem cos_two_pi_round (x : ℝ) : cos (2 * π * x) = cos (2 * π * |x - round x|) := by
  have e : 2 * π * x = 2 * π * (x - round x) + (round x : ℤ) * (2 * π) := by ring
  rw [e, cos_add_int_mul_two_pi]
  rcases abs_choice (x - round x) with h | h <;> rw [h]
  rw [mul_neg, cos_neg]

theorem prob_eq_zero (h0 : 0 < ε) (h1 : ε < 1 / 4) {x : ℝ} (hx : |x - round x| ≤ ε) :
    prob ε x = 0 := by
  have hp := pi_pos
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
    (den_pos h0 h1).le)
  rw [sub_nonpos, cos_two_pi_round x]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · nlinarith
  · exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem prob_eq_one (h0 : 0 < ε) (h1 : ε < 1 / 4) {x : ℝ} (hx : 2 * ε ≤ |x - round x|) :
    prob ε x = 1 := by
  have hp := pi_pos
  refine Real.smoothTransition.one_of_one_le ((one_le_div (den_pos h0 h1)).2 ?_)
  have h2 := abs_sub_round x
  have h : cos (2 * π * x) ≤ cos (2 * π * (2 * ε)) := by
    rw [cos_two_pi_round x]
    refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

/-- Where `prob` is strictly between `0` and `1`, it decreases towards the nearest integer. -/
theorem hasDerivAt_prob (h0 : 0 < ε) (h1 : ε < 1 / 4) {x : ℝ} (ha : 0 < prob ε x)
    (hb : prob ε x < 1) : ∃ c, HasDerivAt (prob ε) c x ∧ c * (round x - x) < 0 := by
  have hp := pi_pos
  set D := cos (2 * π * ε) - cos (2 * π * (2 * ε)) with hD
  have hDpos : 0 < D := den_pos h0 h1
  set y := (cos (2 * π * ε) - cos (2 * π * x)) / D with hy
  have hy0 : 0 < y := by
    by_contra h
    rw [prob, ← hD, ← hy, step, Real.smoothTransition.zero_of_nonpos (not_lt.1 h)] at ha
    exact lt_irrefl _ ha
  have hy1 : y < 1 := by
    by_contra h
    rw [prob, ← hD, ← hy, step, Real.smoothTransition.one_of_one_le (not_lt.1 h)] at hb
    exact lt_irrefl _ hb
  obtain ⟨c, hc, hs⟩ := hasDerivAt_step hy0 hy1
  have hin : HasDerivAt (fun z => (cos (2 * π * ε) - cos (2 * π * z)) / D)
      ((sin (2 * π * x) * (2 * π)) / D) x := by
    have h := ((((hasDerivAt_id x).const_mul (2 * π)).cos).const_sub (cos (2 * π * ε))).div_const D
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  refine ⟨_, hs.comp x hin, ?_⟩
  -- the sign of the sine
  set r := x - round x with hr
  have hr1 : r ≠ 0 := by
    intro h
    have := prob_eq_zero h0 h1 (x := x) (by rw [← hr, h, abs_zero]; exact h0.le)
    rw [this] at ha
    exact lt_irrefl _ ha
  have hr2 : |r| < 2 * ε := by
    by_contra h
    have := prob_eq_one h0 h1 (x := x) (not_lt.1 h)
    rw [this] at hb
    exact lt_irrefl _ hb
  have hsin : sin (2 * π * x) = sin (2 * π * r) := by
    have e : 2 * π * x = 2 * π * r + (round x : ℤ) * (2 * π) := by
      rw [hr]
      ring
    rw [e, sin_add_int_mul_two_pi]
  have hsr : 0 < sin (2 * π * r) * r := by
    have h2 := abs_lt.1 hr2
    rcases lt_or_gt_of_ne hr1 with h | h
    · have h3 : sin (2 * π * r) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg (by positivity) h) (by nlinarith)
      exact mul_pos_of_neg_of_neg h3 h
    · have h3 : 0 < sin (2 * π * r) :=
        sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) h) (by nlinarith)
      exact mul_pos h3 h
  have e : c * (sin (2 * π * x) * (2 * π) / D) * (round x - x)
      = -(c * (2 * π) / D * (sin (2 * π * r) * r)) := by
    rw [hsin, hr]
    ring
  rw [e, neg_lt_zero]
  exact mul_pos (div_pos (mul_pos hc (by positivity)) hDpos) hsr

/-! ## Cells and their weights -/

variable {d : ℕ}

/-- A lattice cube: in each coordinate a point `k` (`false`) or the interval `(k, k + 1)` (`true`). -/
abbrev Cell (d : ℕ) := Fin d → ℤ × Bool

/-- A finite set of cells that contains the faces of its cells. -/
structure IsComplex (K : Finset (Cell d)) : Prop where
  face : ∀ σ ∈ K, ∀ i, (σ i).2 = true →
    Function.update σ i ((σ i).1, false) ∈ K ∧ Function.update σ i ((σ i).1 + 1, false) ∈ K

/-- The probability of the choice `c` in one coordinate. -/
def weight (ε : ℝ) (c : ℤ × Bool) (x : ℝ) : ℝ :=
  if c.2 then (if (c.1 : ℝ) < x ∧ x < c.1 + 1 then prob ε x else 0)
  else (if |x - c.1| < 1 / 2 then 1 - prob ε x else 0)

theorem weight_nonneg (c : ℤ × Bool) (x : ℝ) : 0 ≤ weight ε c x := by
  unfold weight
  split
  · split
    · exact prob_nonneg _
    · exact le_rfl
  · split
    · exact sub_nonneg.2 (prob_le_one _)
    · exact le_rfl

theorem round_eq_of_abs_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  rw [round_eq, Int.floor_eq_iff]
  have := abs_lt.1 h
  constructor <;> linarith

theorem prob_int (h0 : 0 < ε) (h1 : ε < 1 / 4) {x : ℝ} {k : ℤ} (h : |x - k| ≤ ε) :
    prob ε x = 0 := by
  have hk : round x = k := round_eq_of_abs_lt (h.trans_lt (by linarith))
  exact prob_eq_zero h0 h1 (by rwa [hk])

theorem prob_half (h0 : 0 < ε) (h1 : ε < 1 / 8) {x : ℝ} {k : ℤ} (h : |x - (k + 1 / 2)| ≤ 1 / 4) :
    prob ε x = 1 := by
  refine prob_eq_one h0 (by linarith) ?_
  have h2 := abs_le.1 h
  rcases le_or_gt (round x) k with hr | hr
  · have : (round x : ℝ) ≤ k := by exact_mod_cast hr
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem contDiff_weight (h0 : 0 < ε) (h1 : ε < 1 / 8) (c : ℤ × Bool) :
    ContDiff ℝ ∞ (weight ε c) := by
  obtain ⟨k, b⟩ := c
  rw [contDiff_iff_contDiffAt]
  intro x
  cases b
  · by_cases h : |x - k| < 1 / 2 - ε
    · have e : weight ε (k, false) =ᶠ[𝓝 x] fun y => 1 - prob ε y := by
        have : ∀ᶠ y : ℝ in 𝓝 x, |y - (k : ℝ)| < 1 / 2 :=
          ((continuous_id.sub (continuous_const (y := (k : ℝ)))).abs.tendsto x).eventually_lt_const
            (h.trans (by linarith))
        filter_upwards [this] with y hy
        simp only [weight, Bool.false_eq_true, if_false, if_pos hy]
      exact (contDiff_const.sub contDiff_prob).contDiffAt.congr_of_eventuallyEq e
    · -- here the weight vanishes near `x`
      have e : weight ε (k, false) =ᶠ[𝓝 x] fun _ => 0 := by
        have : ∀ᶠ y : ℝ in 𝓝 x, 1 / 2 - 2 * ε < |y - (k : ℝ)| :=
          ((continuous_id.sub (continuous_const (y := (k : ℝ)))).abs.tendsto x).eventually_const_lt
            (lt_of_lt_of_le (by linarith) (not_lt.1 h))
        filter_upwards [this] with y hy
        simp only [weight, Bool.false_eq_true, if_false]
        split_ifs with hy'
        · have hr : round y = k := round_eq_of_abs_lt hy'
          rw [prob_eq_one h0 (by linarith) (x := y) (by rw [hr]; linarith), sub_self]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq e
  · by_cases h : (k : ℝ) + ε / 2 < x ∧ x < k + 1 - ε / 2
    · have e : weight ε (k, true) =ᶠ[𝓝 x] prob ε := by
        filter_upwards [lt_mem_nhds (show (k : ℝ) < x by linarith [h.1]),
          gt_mem_nhds (show x < (k : ℝ) + 1 by linarith [h.2])] with y hy hy'
        simp only [weight, if_true, if_pos (And.intro hy hy')]
      exact contDiff_prob.contDiffAt.congr_of_eventuallyEq e
    · have e : weight ε (k, true) =ᶠ[𝓝 x] fun _ => 0 := by
        have hx : x < k + ε ∨ (k : ℝ) + 1 - ε < x := by
          by_contra hc
          rw [not_or, not_lt, not_lt] at hc
          exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩
        rcases hx with hx | hx
        · filter_upwards [gt_mem_nhds hx] with y hy
          simp only [weight, if_true]
          split_ifs with hy'
          · refine prob_int h0 (by linarith) (k := k) ?_
            rw [abs_of_pos (sub_pos.2 hy'.1)]
            linarith
          · rfl
        · filter_upwards [lt_mem_nhds hx] with y hy
          simp only [weight, if_true]
          split_ifs with hy'
          · refine prob_int h0 (by linarith) (k := k + 1) ?_
            push_cast
            rw [abs_of_neg (by linarith [hy'.2])]
            linarith
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq e

/-! ## The function -/

/-- The probability that the random cube lies in `K`. -/
def F (ε : ℝ) (K : Finset (Cell d)) (a : Fin d → ℝ) : ℝ := ∑ σ ∈ K, ∏ i, weight ε (σ i) (a i)

theorem contDiff_F (h0 : 0 < ε) (h1 : ε < 1 / 8) (K : Finset (Cell d)) : ContDiff ℝ ∞ (F ε K) :=
  ContDiff.sum fun σ _ => contDiff_prod fun i _ =>
    (contDiff_weight h0 h1 (σ i)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff

/-- The cell of `a` with the intervals in the coordinates of `S`. -/
def cellAt (a : Fin d → ℝ) (S : Finset (Fin d)) : Cell d :=
  fun i => if i ∈ S then (⌊a i⌋, true) else (round (a i), false)

/-- The probability that the intervals are chosen exactly in the coordinates of `S`. -/
def mass (ε : ℝ) (a : Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  (∏ i ∈ S, prob ε (a i)) * ∏ i ∈ Sᶜ, (1 - prob ε (a i))

/-- `1` on `K` and `0` outside. -/
def chi (K : Finset (Cell d)) (σ : Cell d) : ℝ := if σ ∈ K then 1 else 0

theorem mass_nonneg (a : Fin d → ℝ) (S : Finset (Fin d)) : 0 ≤ mass ε a S :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => prob_nonneg _)
    (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (prob_le_one _))

theorem sum_mass (a : Fin d → ℝ) : ∑ S, mass ε a S = 1 := by
  have h := Finset.prod_add (fun i => prob ε (a i)) (fun i => 1 - prob ε (a i)) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ => by rw [mass, Finset.compl_eq_univ_sdiff]

theorem weight_cellAt (h0 : 0 < ε) (h1 : ε < 1 / 8) (a : Fin d → ℝ) (S : Finset (Fin d))
    (i : Fin d) : weight ε (cellAt a S i) (a i) =
      if i ∈ S then prob ε (a i) else 1 - prob ε (a i) := by
  unfold cellAt
  split_ifs with h
  · simp only [weight, if_true]
    split_ifs with h2
    · rfl
    · refine (prob_int h0 (by linarith) (k := ⌊a i⌋) ?_).symm
      have h3 := Int.floor_le (a i)
      have h4 := Int.lt_floor_add_one (a i)
      have h5 : a i = ⌊a i⌋ := by
        rcases h3.lt_or_eq with h6 | h6
        · exact absurd ⟨h6, h4⟩ h2
        · exact h6.symm
      rw [← h5, sub_self, abs_zero]
      exact h0.le
  · simp only [weight, Bool.false_eq_true, if_false]
    split_ifs with h2
    · rfl
    · have h3 := abs_sub_round (a i)
      rw [prob_eq_one h0 (by linarith) (x := a i) (by linarith [not_lt.1 h2]), sub_self]

theorem eq_cellAt (a : Fin d → ℝ) (σ : Cell d) (h : ∀ i, weight ε (σ i) (a i) ≠ 0) :
    σ = cellAt a (Finset.univ.filter fun i => (σ i).2 = true) := by
  funext i
  unfold cellAt
  have hi := h i
  unfold weight at hi
  rcases hc : σ i with ⟨k, b⟩
  rw [hc] at hi
  cases b
  · rw [if_neg (by simp [hc])]
    simp only [Bool.false_eq_true, if_false, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    rw [round_eq_of_abs_lt hi.1]
  · rw [if_pos (by simp [hc])]
    simp only [if_true, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    rw [show ⌊a i⌋ = k from Int.floor_eq_iff.2 ⟨hi.1.1.le, hi.1.2⟩]

theorem F_eq (h0 : 0 < ε) (h1 : ε < 1 / 8) (K : Finset (Cell d)) (a : Fin d → ℝ) :
    F ε K a = ∑ S, mass ε a S * chi K (cellAt a S) := by
  classical
  have hw : ∀ S, ∏ i, weight ε (cellAt a S i) (a i) = mass ε a S := fun S => by
    simp_rw [weight_cellAt h0 h1]
    rw [Finset.prod_ite, mass]
    congr 1
    · exact Finset.prod_congr (by simp) fun _ _ => rfl
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have hinj : Function.Injective (cellAt a) := fun S T h => by
    ext i
    have h2 := congrArg Prod.snd (congrFun h i)
    unfold cellAt at h2
    split_ifs at h2 with hS hT hT
    · exact iff_of_true hS hT
    · exact iff_of_false hS hT
  have h2 : ∑ S, mass ε a S * chi K (cellAt a S)
      = ∑ σ ∈ Finset.univ.image (cellAt a), chi K σ * ∏ i, weight ε (σ i) (a i) := by
    rw [Finset.sum_image fun _ _ _ _ h => hinj h]
    exact Finset.sum_congr rfl fun S _ => by rw [hw, mul_comm]
  have h3 : ∑ σ ∈ Finset.univ.image (cellAt a), chi K σ * ∏ i, weight ε (σ i) (a i)
      = ∑ σ ∈ Finset.univ.image (cellAt a) ∩ K, ∏ i, weight ε (σ i) (a i) := by
    simp only [chi, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem]
  rw [h2, h3, F]
  symm
  refine Finset.sum_subset Finset.inter_subset_right fun σ hσ hn => ?_
  by_contra hc
  have h4 : ∀ i, weight ε (σ i) (a i) ≠ 0 := fun i hi =>
    hc (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  exact hn (Finset.mem_inter.2
    ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, (eq_cellAt a σ h4).symm⟩, hσ⟩)

theorem F_nonneg (K : Finset (Cell d)) (a : Fin d → ℝ) : 0 ≤ F ε K a :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => weight_nonneg _ _

/-! ## No critical points between `0` and `1` -/

/-- An interval contains the nearest integer on its boundary. -/
theorem chi_mono {K : Finset (Cell d)} (hK : IsComplex K) (a : Fin d → ℝ) {S : Finset (Fin d)}
    {i : Fin d} (hi : i ∉ S) (hx : a i ≠ ⌊a i⌋) :
    chi K (cellAt a (insert i S)) ≤ chi K (cellAt a S) := by
  unfold chi
  split_ifs with h h'
  · exact le_rfl
  · exfalso
    have h2 : (cellAt a (insert i S) i).2 = true := by simp [cellAt]
    have h3 := hK.face _ h i h2
    have h4 : (cellAt a (insert i S) i).1 = ⌊a i⌋ := by simp [cellAt]
    have h5 : round (a i) = ⌊a i⌋ ∨ round (a i) = ⌊a i⌋ + 1 := by
      have h6 := Int.floor_le (a i)
      have h7 := Int.lt_floor_add_one (a i)
      have h8 : ⌊a i⌋ ≤ round (a i) := by
        rw [round_eq]
        exact Int.floor_mono (by linarith)
      have h9 : round (a i) ≤ ⌊a i⌋ + 1 := by
        rw [round_eq, ← Int.floor_add_one]
        exact Int.floor_mono (by linarith)
      omega
    have h6 : cellAt a S = Function.update (cellAt a (insert i S)) i (round (a i), false) := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self]
        simp [cellAt, hi]
      · rw [Function.update_of_ne hj]
        simp [cellAt, hj]
    refine h' ?_
    rw [h6]
    rcases h5 with h5 | h5
    · rw [h5, ← h4]
      exact h3.1
    · rw [h5, ← h4]
      exact h3.2
  · exact zero_le_one
  · exact le_rfl

theorem fderiv_ne_zero (h0 : 0 < ε) (h1 : ε < 1 / 8) {K : Finset (Cell d)} (hK : IsComplex K)
    (a : Fin d → ℝ) (ha : 0 < F ε K a) (hb : F ε K a < 1) : fderiv ℝ (F ε K) a ≠ 0 := by
  classical
  intro hd
  set p : Fin d → ℝ := fun i => prob ε (a i) with hp
  -- flipping a free coordinate does not matter
  have flip : ∀ i, 0 < p i → p i < 1 → ∀ S : Finset (Fin d), i ∉ S → mass ε a S ≠ 0 →
      chi K (cellAt a (insert i S)) = chi K (cellAt a S) := by
    intro i hi0 hi1
    obtain ⟨c, hc, hcneg⟩ := hasDerivAt_prob h0 (by linarith) hi0 hi1
    have hr1 : a i ≠ round (a i) := fun h => by
      rw [← h, sub_self, mul_zero] at hcneg
      exact lt_irrefl _ hcneg
    have hfl : a i ≠ ⌊a i⌋ := fun h => by
      have : p i = 0 := prob_int h0 (by linarith) (k := ⌊a i⌋)
        (by rw [← h, sub_self, abs_zero]; exact h0.le)
      linarith
    have hr2 : |a i - round (a i)| < 2 * ε := by
      by_contra h
      have : p i = 1 := prob_eq_one h0 (by linarith) (not_lt.1 h)
      linarith
    set P : Fin d → ℝ → ℝ := fun _ s => prob ε s
    -- the weights of the other coordinates
    set R : Finset (Fin d) → ℝ := fun S =>
      (∏ j ∈ S, p j) * ∏ j ∈ Sᶜ.erase i, (1 - p j) with hR
    set A : ℝ := ∑ S ∈ (Finset.univ.erase i).powerset, R S * chi K (cellAt a S) with hA
    set B : ℝ := ∑ S ∈ (Finset.univ.erase i).powerset, R S * chi K (cellAt a (insert i S)) with hB
    have expand : ∀ s : ℝ, ⌊s⌋ = ⌊a i⌋ → round s = round (a i) →
        F ε K (Function.update a i s) = (1 - prob ε s) * A + prob ε s * B := by
      intro s hs1 hs2
      rw [F_eq h0 h1]
      have cell : ∀ S, cellAt (Function.update a i s) S = cellAt a S := fun S => by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [cellAt, Function.update_self, hs1, hs2]
        · simp only [cellAt, Function.update_of_ne hj]
      have split : (Finset.univ : Finset (Finset (Fin d)))
          = (Finset.univ.erase i).powerset ∪ (Finset.univ.erase i).powerset.image (insert i) := by
        rw [← Finset.powerset_insert, Finset.insert_erase (Finset.mem_univ i),
          Finset.powerset_univ]
      have disj : Disjoint (Finset.univ.erase i).powerset
          ((Finset.univ.erase i).powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro S hS hS'
        obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
        exact Finset.notMem_erase i _ (Finset.mem_powerset.1 hS (Finset.mem_insert_self _ _))
      have notMem : ∀ S ∈ (Finset.univ.erase i).powerset, i ∉ S := fun S hS h =>
        Finset.notMem_erase i _ (Finset.mem_powerset.1 hS h)
      have prodU : ∀ (T : Finset (Fin d)) (g : ℝ → ℝ), i ∉ T →
          ∏ j ∈ T, g (Function.update a i s j) = ∏ j ∈ T, g (a j) := fun T g hT =>
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (fun h : j = i => hT (by rw [← h]; exact hj))]
      have m0 : ∀ S ∈ (Finset.univ.erase i).powerset,
          mass ε (Function.update a i s) S = (1 - prob ε s) * R S := by
        intro S hS
        have hiS := notMem S hS
        have hic : i ∈ Sᶜ := Finset.mem_compl.2 hiS
        rw [mass, hR, prodU S (prob ε) hiS, ← Finset.mul_prod_erase Sᶜ _ hic,
          Function.update_self, prodU (Sᶜ.erase i) (fun y => 1 - prob ε y) (Finset.notMem_erase _ _)]
        ring
      have m1 : ∀ S ∈ (Finset.univ.erase i).powerset,
          mass ε (Function.update a i s) (insert i S) = prob ε s * R S := by
        intro S hS
        have hiS := notMem S hS
        have e : (insert i S)ᶜ = Sᶜ.erase i := Finset.compl_insert
        rw [mass, hR, Finset.prod_insert hiS, Function.update_self, prodU S (prob ε) hiS, e,
          prodU (Sᶜ.erase i) (fun y => 1 - prob ε y) (Finset.notMem_erase _ _)]
        ring
      have inj : Set.InjOn (insert i) ((Finset.univ.erase i).powerset : Set (Finset (Fin d))) := by
        intro S hS T hT h
        have := congrArg (fun U => Finset.erase U i) h
        simpa only [Finset.erase_insert (notMem S hS), Finset.erase_insert (notMem T hT)]
          using this
      rw [split, Finset.sum_union disj, Finset.sum_image inj, hA, hB, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun S hS => by rw [m0 S hS, cell, mul_assoc]
      · exact Finset.sum_congr rfl fun S hS => by rw [m1 S hS, cell, mul_assoc]
    have near : ∀ᶠ s in 𝓝 (a i), ⌊s⌋ = ⌊a i⌋ ∧ round s = round (a i) := by
      have h3 := Int.floor_le (a i)
      have h4 := Int.lt_floor_add_one (a i)
      have h5 : (⌊a i⌋ : ℝ) < a i := lt_of_le_of_ne h3 (Ne.symm hfl)
      have h6 : |a i - round (a i)| < 1 / 2 := by linarith
      filter_upwards [lt_mem_nhds h5, gt_mem_nhds h4,
        ((continuous_id.sub (continuous_const (y := (round (a i) : ℝ)))).abs.tendsto (a i)).eventually_lt_const h6]
        with s hs1 hs2 hs3
      exact ⟨Int.floor_eq_iff.2 ⟨hs1.le, hs2⟩, round_eq_of_abs_lt hs3⟩
    have D1 : HasDerivAt (fun s => F ε K (Function.update a i s)) (c * (B - A)) (a i) := by
      have h := ((hc.const_sub 1).mul_const A).add (hc.mul_const B)
      have e : -c * A + c * B = c * (B - A) := by ring
      rw [e] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [near] with s hs
      exact expand s hs.1 hs.2
    have D2 : HasDerivAt (fun s => F ε K (Function.update a i s)) 0 (a i) := by
      have hf : HasFDerivAt (F ε K) (0 : (Fin d → ℝ) →L[ℝ] ℝ) (Function.update a i (a i)) := by
        rw [Function.update_eq_self, ← hd]
        exact ((contDiff_F h0 h1 K).differentiable (by simp) a).hasFDerivAt
      have h := hf.comp_hasDerivAt (a i) (hasDerivAt_update a i (a i))
      exact h.congr_deriv (by simp)
    have hBA : B = A := by
      have := D1.unique D2
      rcases mul_eq_zero.1 this with h | h
      · rw [h, zero_mul] at hcneg
        exact absurd hcneg (lt_irrefl _)
      · exact sub_eq_zero.1 h
    intro S hiS hm
    have hmem : S ∈ (Finset.univ.erase i).powerset :=
      Finset.mem_powerset.2 fun j hj =>
        Finset.mem_erase.2 ⟨fun h => hiS (h ▸ hj), Finset.mem_univ _⟩
    have hRnn : ∀ T, 0 ≤ R T := fun T =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => prob_nonneg _)
        (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (prob_le_one _))
    have hRS : R S ≠ 0 := fun h => hm (by
      have hic : i ∈ Sᶜ := Finset.mem_compl.2 hiS
      have e : mass ε a S = (1 - p i) * R S := by
        rw [mass, hR, ← Finset.mul_prod_erase Sᶜ _ hic]
        ring
      rw [e, h, mul_zero])
    have hzero : ∑ T ∈ (Finset.univ.erase i).powerset,
        R T * (chi K (cellAt a T) - chi K (cellAt a (insert i T))) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← hA, ← hB, hBA, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun T hT => ?_).1 hzero S hmem
    · rcases mul_eq_zero.1 hterm with h | h
      · exact absurd h hRS
      · exact (sub_eq_zero.1 h).symm
    · have hiT : i ∉ T := fun h =>
        Finset.notMem_erase i _ (Finset.mem_powerset.1 hT h)
      exact mul_nonneg (hRnn T) (sub_nonneg.2 (chi_mono hK a hiT hfl))
  -- so the membership is the same for all choices of positive probability
  set S₁ : Finset (Fin d) := Finset.univ.filter fun i => p i = 1 with hS₁
  have mass_ne : ∀ S, mass ε a S ≠ 0 ↔ (∀ i ∈ S, p i ≠ 0) ∧ ∀ i ∉ S, p i ≠ 1 := by
    intro S
    rw [mass, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [Finset.mem_compl]
    refine imp_congr Iff.rfl (not_congr ?_)
    rw [sub_eq_zero]
    exact eq_comm
  have const : ∀ S, mass ε a S ≠ 0 → chi K (cellAt a S) = chi K (cellAt a S₁) := by
    intro S
    induction hn : (S \ S₁).card generalizing S with
    | zero =>
      intro hm
      have h2 : S = S₁ := by
        refine Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1
          (Finset.card_eq_zero.1 hn)) fun i hi => ?_
        by_contra h
        exact ((mass_ne S).1 hm).2 i h (Finset.mem_filter.1 hi).2
      rw [h2]
    | succ n ih =>
      intro hm
      obtain ⟨i, hi⟩ : (S \ S₁).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hiS, hi1⟩ := Finset.mem_sdiff.1 hi
      have hp1 : p i ≠ 1 := fun h => hi1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hp0 : p i ≠ 0 := ((mass_ne S).1 hm).1 i hiS
      have hi0 : 0 < p i := lt_of_le_of_ne (prob_nonneg _) (Ne.symm hp0)
      have hi1' : p i < 1 := lt_of_le_of_ne (prob_le_one _) hp1
      have hm' : mass ε a (S.erase i) ≠ 0 := by
        refine (mass_ne _).2 ⟨fun j hj => ((mass_ne S).1 hm).1 j (Finset.mem_of_mem_erase hj),
          fun j hj => ?_⟩
        by_cases hji : j = i
        · rw [hji]
          exact hp1
        · exact ((mass_ne S).1 hm).2 j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
      have h2 := flip i hi0 hi1' (S.erase i) (Finset.notMem_erase _ _) hm'
      rw [Finset.insert_erase hiS] at h2
      rw [h2]
      refine ih (S.erase i) ?_ hm'
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hi, hn]
      rfl
  have hF : F ε K a = chi K (cellAt a S₁) := by
    rw [F_eq h0 h1]
    have h2 : ∑ S, mass ε a S * chi K (cellAt a S) = ∑ S, mass ε a S * chi K (cellAt a S₁) :=
      Finset.sum_congr rfl fun S _ => by
        by_cases hm : mass ε a S = 0
        · rw [hm, zero_mul, zero_mul]
        · rw [const S hm]
    rw [h2, ← Finset.sum_mul, sum_mass, one_mul]
  rw [hF, chi] at ha hb
  split_ifs at ha hb
  · exact lt_irrefl _ hb
  · exact lt_irrefl _ ha

end SmoothAsphericalDimFour.Thicken
