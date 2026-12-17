/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.MirrorLifts
public import AsphericalHopfQuestion.Aspherical.ThetaLocal

/-!
# Mirrors that meet shrink to a torus

Let `κ` be a chain of cells with the largest cell `r` (`Stack`). `S.Face κ` is the set of points of `Theta` that lie in all
mirrors of `κ`. It shrinks within itself (`shrinks_Face`) in two steps:

* *gather*: move all weights to the cells of `κ` (`gather`, a move in the sense of `HalfCubeMoves.lean`). Afterwards the
  cells of `κ` have the same weight, and the others have none.
* *settle*: now exactly those coordinates lie in `[1/5, 4/5]` at which `r` has the value `v2`. The pairs among them
  (`S.mid r`) get the norm `1/4`, all others go to `1/2` (`settle`).

What remains is `S.Ends κ r`: here only the directions of the pairs of `S.mid r` are free. `exists_path_Face` moves a point
of `S.Ends {r} r`, the end of the mirror of `r` alone, within this mirror into all mirrors of `κ`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology
open scoped unitInterval

noncomputable section

namespace HalfCube

open Val

variable {G : Type*} [Fintype G] [Nonempty G]

/-! ## 1. The mirrors in terms of the weights -/

theorem st_one (s : ℝ) : st 1 s = s := by
  rcases le_total s (4 / 5) with h | h
  · exact st_low h
  · have e : (5 : ℝ) * (1 - 4 / 5) = 1 := by norm_num
    rw [st_high h, e]
    ring

omit [Nonempty G] in
theorem stretch_of_one {x : G → ℝ} (h : ‖x‖ = 1) : stretch x = x := funext fun v ↦ by
  rw [stretch_apply (by rw [h]; norm_num), h, st_one]

/-- A point of the cube lies in the mirror of `r` if one coordinate is `1` and no cell has a larger weight than `r`. -/
theorem mir_zero_iff {x : G → ℝ} (hx : InCube x) (r : Cell G) :
    mir r x = 0 ↔ (∃ v, x v = 1) ∧ ∀ r', wt r' (sc x) ≤ wt r (sc x) := by
  have h1 : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v ↦ by
    rw [Real.norm_of_nonneg (hx v).1]
    exact (hx v).2
  have e : ‖x‖ = 1 → ∀ r' : Cell G, cellWt r' x = wt r' (sc x) := fun h r' ↦ by rw [cellWt, stretch_of_one h]
  rw [mir_eq_zero_iff h1]
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨v, hv⟩ := exists_norm fun v ↦ (hx v).1
    refine ⟨⟨v, hv.trans h2⟩, fun r' ↦ ?_⟩
    rw [← e h2 r', ← e h2 r, h3]
    exact cellWt_le_iSup r' x
  · rintro ⟨⟨v, hv⟩, h3⟩
    have h2 : ‖x‖ = 1 := norm_eq_of (fun v ↦ (hx v).1) (fun v ↦ (hx v).2) hv
    haveI : Nonempty (Cell G) := ⟨r⟩
    refine ⟨h2, le_antisymm (cellWt_le_iSup r x) (ciSup_le fun r' ↦ ?_)⟩
    rw [e h2 r', e h2 r]
    exact h3 r'

variable [DecidableEq G]

theorem wt_pos_of_max {x : G → ℝ} (hx : InCube x) {r : Cell G} (h : ∀ r', wt r' (sc x) ≤ wt r (sc x)) :
    0 < wt r (sc x) := by
  by_contra h0
  have h1 : ∀ r' : Cell G, wt r' (sc x) = 0 := fun r' ↦ le_antisymm ((h r').trans (not_lt.1 h0)) (wt_nonneg _ _)
  have h2 := sum_wt (sc_box hx)
  rw [Finset.sum_eq_zero fun r' _ ↦ h1 r'] at h2
  exact zero_ne_one h2

/-! ## 2. Faces of a value -/

theorem val_low {c d : Val} (h : c ≤ d) (hd : val d < 2) : val c ≤ 2 := by
  have h' := face_of_le h
  cases c <;> cases d <;> first | exact absurd h' (by decide) | (simp only [val] at hd ⊢; linarith)

theorem val_high {c d : Val} (h : c ≤ d) (hd : 2 < val d) : 2 ≤ val c := by
  have h' := face_of_le h
  cases c <;> cases d <;> first | exact absurd h' (by decide) | (simp only [val] at hd ⊢; linarith)

theorem eq_of_val {c d : Val} (h : c ≤ d) (hd : val d = 0 ∨ val d = 2 ∨ val d = 4) : c = d := by
  refine face_even c d ?_ (face_of_le h)
  cases d
  · rfl
  · exfalso
    simp only [val] at hd
    rcases hd with e | e | e <;> linarith
  · rfl
  · exfalso
    simp only [val] at hd
    rcases hd with e | e | e <;> linarith
  · rfl

theorem eq_two_of_val {d : Val} (h : val d = 2) : d = v2 := by
  cases d
  · exfalso
    simp only [val] at h
    linarith
  · exfalso
    simp only [val] at h
    linarith
  · rfl
  · exfalso
    simp only [val] at h
    linarith
  · exfalso
    simp only [val] at h
    linarith

/-! ## 3. Moves -/

omit [Nonempty G] in
theorem mean_eq_of {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1) {v : G} {c : ℝ}
    (h : ∀ r, w r ≠ 0 → val (r v) = c) : mean w v = c :=
  le_antisymm (mean_le w0 w1 fun r hr ↦ (h r hr).le) (le_mean w0 w1 fun r hr ↦ (h r hr).ge)

/-- `x` can be moved so that it gets the weights `w`: they are weights on a chain, and their mean lies on the right side
of `2` in every coordinate. -/
structure Fit (x : G → ℝ) (w : Cell G → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ w r
  sum_one : ∑ r, w r = 1
  chain : ∀ r r', w r ≠ 0 → w r' ≠ 0 → r ≤ r' ∨ r' ≤ r
  low : ∀ v, scale (x v) < 2 → mean w v ≤ 2
  mid : ∀ v, scale (x v) = 2 → mean w v = 2
  high : ∀ v, 2 < scale (x v) → 2 ≤ mean w v
  zero : ∀ v, x v = 0 → mean w v = 0
  one : ∀ v, x v = 1 → mean w v = 4

namespace Fit

variable {x : G → ℝ} {w : Cell G → ℝ}

theorem of_adm (hx : InCube x) (hw : Adm x w) : Fit x w where
  nonneg := hw.nonneg
  sum_one := hw.sum_one
  chain r r' hr hr' := HalfCube.wt_chain (sc_box hx) (hw.supp r hr) (hw.supp r' hr')
  low _ e := mean_le hw.nonneg hw.sum_one fun r hr ↦ cell_le_two (sc_box hx) (hw.supp r hr) (le_of_lt e)
  mid _ e := mean_eq_two hx hw e
  high _ e := le_mean hw.nonneg hw.sum_one fun r hr ↦ two_le_cell (sc_box hx) (hw.supp r hr) (le_of_lt e)
  zero v e := mean_eq_of hw.nonneg hw.sum_one fun r hr ↦ by
    have hs : sc x v = 0 := (congrArg scale e).trans scale_zero
    rw [cell_eq_zero (sc_box hx) (hw.supp r hr) hs]
    rfl
  one v e := mean_eq_of hw.nonneg hw.sum_one fun r hr ↦ by
    have hs : sc x v = 4 := (congrArg scale e).trans scale_one
    rw [cell_eq_four (sc_box hx) (hw.supp r hr) hs]
    rfl

omit [Nonempty G] in
/-- If `x` lies at the barycentre of a cell, then it can get all weights on a chain of faces of this cell. -/
theorem of_cell {r₀ : Cell G} (h0 : ∀ v, scale (x v) = val (r₀ v)) (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1)
    (hc : ∀ r r', w r ≠ 0 → w r' ≠ 0 → r ≤ r' ∨ r' ≤ r) (hr : ∀ r, w r ≠ 0 → r ≤ r₀) : Fit x w where
  nonneg := w0
  sum_one := w1
  chain := hc
  low v e := mean_le w0 w1 fun r h ↦ val_low (hr r h v) (by rwa [← h0])
  mid v e := mean_eq_of w0 w1 fun r h ↦ by
    have e' : val (r₀ v) = 2 := (h0 v).symm.trans e
    rw [eq_of_val (hr r h v) (Or.inr (Or.inl e')), e']
  high v e := le_mean w0 w1 fun r h ↦ val_high (hr r h v) (by rwa [← h0])
  zero v e := mean_eq_of w0 w1 fun r h ↦ by
    have e' : val (r₀ v) = 0 := (h0 v).symm.trans ((congrArg scale e).trans scale_zero)
    rw [eq_of_val (hr r h v) (Or.inl e'), e']
  one v e := mean_eq_of w0 w1 fun r h ↦ by
    have e' : val (r₀ v) = 4 := (h0 v).symm.trans ((congrArg scale e).trans scale_one)
    rw [eq_of_val (hr r h v) (Or.inr (Or.inr e')), e']

variable (h : Fit x w)
include h

omit [Nonempty G] in
theorem sc_eq : sc (move x w) = mean w := by
  funext v
  change scale (x v + (mean w v - scale (x v)) / 10) = mean w v
  rcases lt_trichotomy (scale (x v)) 2 with e | e | e
  · exact scale_move (Or.inl ⟨e, h.low v e⟩)
  · rw [h.mid v e, e, sub_self, zero_div, add_zero, e]
  · exact scale_move (Or.inr ⟨e, h.high v e⟩)

/-- **After the move the weights are `w`.** -/
theorem wt_eq (r : Cell G) : wt r (sc (move x w)) = w r := by
  rw [h.sc_eq]
  exact HalfCube.wt_eq h.nonneg h.sum_one h.chain r

omit [Nonempty G] in
theorem of_two {v : G} (e : scale (x v) = 2) : move x w v = x v := by
  change x v + (mean w v - scale (x v)) / 10 = x v
  rw [h.mid v e, e, sub_self, zero_div, add_zero]

omit [Nonempty G] in
theorem of_zero {v : G} (e : x v = 0) : move x w v = 0 := by
  change x v + (mean w v - scale (x v)) / 10 = 0
  rw [h.zero v e, e, scale_zero, sub_self, zero_div, add_zero]

omit [Nonempty G] in
theorem of_one {v : G} (e : x v = 1) : move x w v = 1 := by
  change x v + (mean w v - scale (x v)) / 10 = 1
  rw [h.one v e, e, scale_one, sub_self, zero_div, add_zero]

omit [Nonempty G] in
theorem outside {v : G} (e : scale (x v) ≠ 2) :
    0 ≤ move x w v ∧ move x w v ≤ 1 / 5 ∨ 4 / 5 ≤ move x w v ∧ move x w v ≤ 1 := by
  have hb := mean_box h.nonneg h.sum_one v
  have e' : move x w v = x v + (mean w v - scale (x v)) / 10 := rfl
  rcases lt_or_gt_of_ne e with h1 | h1
  · have h2 := h.low v h1
    rw [scale_of_lt_two h1] at e'
    exact Or.inl ⟨by linarith [hb.1], by linarith⟩
  · have h2 := h.high v h1
    rw [scale_of_two_lt h1] at e'
    exact Or.inr ⟨by linarith, by linarith [hb.2]⟩

omit [Nonempty G] in
theorem inCube (hx : InCube x) : InCube (move x w) := by
  intro v
  by_cases e : scale (x v) = 2
  · rw [h.of_two e]
    exact hx v
  · rcases h.outside e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩

end Fit

/-! ## 4. Gathering the weights on a set of cells -/

variable (κ : Finset (Cell G))

/-- The same weight for all cells of `κ`. -/
def unif (r : Cell G) : ℝ := if r ∈ κ then (κ.card : ℝ)⁻¹ else 0

/-- At the time `t` all weights outside of `κ` are multiplied by `1 - t`, and then all are divided by their sum. -/
def gather (t : ℝ) (x : G → ℝ) (r : Cell G) : ℝ :=
  ((1 - t) * wt r (sc x) + t * (if r ∈ κ then wt r (sc x) else 0)) / ((1 - t) + t * ∑ r' ∈ κ, wt r' (sc x))

/-- `κ` is a chain with the largest cell `r`. -/
structure Stack (r : Cell G) : Prop where
  mem : r ∈ κ
  le : ∀ r' ∈ κ, r' ≤ r
  chain : ∀ r' ∈ κ, ∀ r'' ∈ κ, r' ≤ r'' ∨ r'' ≤ r'

variable {κ}

omit [Nonempty G] [DecidableEq G] in
theorem unif_nonneg (r : Cell G) : 0 ≤ unif κ r := by
  unfold unif
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

omit [Nonempty G] [DecidableEq G] in
theorem mem_of_unif {r : Cell G} (h : unif κ r ≠ 0) : r ∈ κ := not_not.1 fun h' ↦ h (if_neg h')

section Gather

variable {x : G → ℝ} (hx : InCube x) (hm : ∀ r ∈ κ, ∀ r', wt r' (sc x) ≤ wt r (sc x)) (hκ : κ.Nonempty)
include hx hm hκ

theorem gather_den_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < (1 - t) + t * ∑ r ∈ κ, wt r (sc x) := by
  obtain ⟨r, hr⟩ := hκ
  have h1 : 0 < ∑ r ∈ κ, wt r (sc x) := (wt_pos_of_max hx (hm r hr)).trans_le
    (Finset.single_le_sum (f := fun r ↦ wt r (sc x)) (fun r _ ↦ wt_nonneg r _) hr)
  rcases ht1.eq_or_lt with e | e
  · rw [e]
    linarith
  · have h2 := mul_nonneg ht0 h1.le
    linarith

theorem gather_adm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Adm x (gather κ t x) where
  nonneg r := by
    have h : 0 ≤ if r ∈ κ then wt r (sc x) else 0 := by
      split_ifs
      · exact wt_nonneg _ _
      · exact le_rfl
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (wt_nonneg _ _)) (mul_nonneg ht0 h))
      (gather_den_pos hx hm hκ ht0 ht1).le
  sum_one := by
    unfold gather
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_wt (sc_box hx), mul_one,
      Finset.sum_ite_mem, Finset.univ_inter]
    exact div_self (gather_den_pos hx hm hκ ht0 ht1).ne'
  supp r hr := lt_of_le_of_ne (wt_nonneg r _) fun e ↦ hr (by
    unfold gather
    rw [← e, ite_self, mul_zero, mul_zero, add_zero, zero_div])

/-- The cells of `κ` keep the largest weight. -/
theorem gather_max {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {r : Cell G} (hr : r ∈ κ) (r' : Cell G) :
    gather κ t x r' ≤ gather κ t x r := by
  have a := hm r hr r'
  have b : (if r' ∈ κ then wt r' (sc x) else 0) ≤ if r ∈ κ then wt r (sc x) else 0 := by
    rw [if_pos hr]
    split_ifs
    · exact a
    · exact wt_nonneg _ _
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht1)) (mul_le_mul_of_nonneg_left b ht0))
    (gather_den_pos hx hm hκ ht0 ht1).le

omit hκ in
theorem gather_one : gather κ 1 x = unif κ := by
  funext r
  by_cases hr : r ∈ κ
  · have h1 : ∑ r' ∈ κ, wt r' (sc x) = κ.card * wt r (sc x) := by
      rw [Finset.sum_congr rfl fun r' hr' ↦ le_antisymm (hm r hr r') (hm r' hr' r), Finset.sum_const, nsmul_eq_mul]
    simp only [gather, unif, sub_self, zero_mul, one_mul, zero_add, if_pos hr]
    rw [h1, div_mul_cancel_right₀ (wt_pos_of_max hx (hm r hr)).ne']
  · simp only [gather, unif, sub_self, zero_mul, one_mul, if_neg hr, add_zero, zero_div]

end Gather

omit [DecidableEq G] in
theorem gather_zero (x : G → ℝ) : gather κ 0 x = fun r ↦ wt r (sc x) := by
  funext r
  simp only [gather, sub_zero, one_mul, zero_mul, add_zero, div_one]

omit [DecidableEq G] in
theorem continuous_gather {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → G → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, (1 - f a) + f a * ∑ r ∈ κ, wt r (sc (g a)) ≠ 0) :
    Continuous fun a ↦ gather κ (f a) (g a) := by
  have hW : ∀ r : Cell G, Continuous fun a ↦ wt r (sc (g a)) := fun r ↦
    (continuous_wt r).comp (continuous_sc.comp hg)
  refine continuous_pi fun r ↦ ?_
  have hi : Continuous fun a ↦ if r ∈ κ then wt r (sc (g a)) else 0 := by
    by_cases hr : r ∈ κ
    · simp only [if_pos hr]
      exact hW r
    · simp only [if_neg hr]
      exact continuous_const
  exact (((continuous_const.sub hf).mul (hW r)).add (hf.mul hi)).div
    ((continuous_const.sub hf).add (hf.mul (continuous_finsetSum _ fun r _ ↦ hW r))) h

namespace Stack

variable {r : Cell G} (h : Stack κ r)
include h

omit [Nonempty G] in
theorem sum_unif : ∑ r, unif κ r = 1 := by
  unfold unif
  have h1 : (κ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨r, h.mem⟩).ne'
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1]

omit [Nonempty G] in
/-- The mean of the cells of `κ` is `2` exactly where the largest cell is `v2`. -/
theorem mean_eq_two_iff (v : G) : mean (unif κ) v = 2 ↔ r v = v2 := by
  constructor
  · intro h1
    by_contra h2
    have hr : 0 < unif κ r := by
      unfold unif
      rw [if_pos h.mem]
      exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨r, h.mem⟩))
    have h3 : val (r v) ≠ 2 := fun e ↦ h2 (eq_two_of_val e)
    have h4 : ∑ r', unif κ r' * 2 = 2 := by rw [← Finset.sum_mul, h.sum_unif, one_mul]
    have h5 : ∑ r', unif κ r' * val (r' v) = 2 := h1
    rcases lt_or_gt_of_ne h3 with e | e
    · have h6 : unif κ r * val (r v) < unif κ r * 2 := mul_lt_mul_of_pos_left e hr
      have h7 : ∑ r', unif κ r' * val (r' v) < ∑ r', unif κ r' * 2 := by
        refine Finset.sum_lt_sum (fun r' _ ↦ ?_) ⟨r, Finset.mem_univ r, h6⟩
        by_cases h' : unif κ r' = 0
        · rw [h', zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (val_low (h.le r' (mem_of_unif h') v) e) (unif_nonneg r')
      exact h7.ne (h5.trans h4.symm)
    · have h6 : unif κ r * 2 < unif κ r * val (r v) := mul_lt_mul_of_pos_left e hr
      have h7 : ∑ r', unif κ r' * 2 < ∑ r', unif κ r' * val (r' v) := by
        refine Finset.sum_lt_sum (fun r' _ ↦ ?_) ⟨r, Finset.mem_univ r, h6⟩
        by_cases h' : unif κ r' = 0
        · rw [h', zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (val_high (h.le r' (mem_of_unif h') v) e) (unif_nonneg r')
      exact h7.ne (h4.trans h5.symm)
  · intro e
    have e' : val (r v) = 2 := by
      rw [e]
      rfl
    exact mean_eq_of unif_nonneg h.sum_unif fun r' hr' ↦ by
      rw [eq_of_val (h.le r' (mem_of_unif hr') v) (Or.inr (Or.inl e')), e']

end Stack

end HalfCube

namespace Sphere

open HalfCube HalfCube.Val

variable {V J : Type} {G : SimpleGraph V} (S : Sphere G J)

/-! ## 5. Moves keep `Theta` -/

theorem inCube_Theta (x : S.Theta) : InCube x.1 := fun v ↦ ⟨x.2.1.1.1 v, x.2.1.2 v⟩

/-- A pair with a coordinate outside of `[1/5, 4/5]` is far from the middle. -/
theorem quarter_of_outside {x : S.U → ℝ} {y : V} {b : Bool}
    (h : x (S.ι (y, b)) ≤ 1 / 5 ∨ 4 / 5 ≤ x (S.ι (y, b))) : 1 / 4 ≤ ‖S.om y x‖ := by
  have h1 := S.coord_dist_sq y b x
  have h2 : 9 / 100 ≤ (x (S.ι (y, b)) - 1 / 2) ^ 2 := by
    rcases h with h | h
    · nlinarith [sq_nonneg (1 / 5 - x (S.ι (y, b)))]
    · nlinarith [sq_nonneg (x (S.ι (y, b)) - 4 / 5)]
  by_contra h3
  have h4 := not_le.1 h3
  have h5 : ‖S.om y x‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (S.om y x)]
  linarith

/-- Change a point of `Theta` such that it stays in the cube and coordinates that are `0` stay `0`. If the change does not
touch the coordinates in `[1/5, 4/5]`, and the others do not enter the interior of this interval, then the new point is in
`Theta`. -/
theorem mem_Theta_of {x x' : S.U → ℝ} (hx : x ∈ S.Theta) (h01 : InCube x') (hz : ∀ v, x v = 0 → x' v = 0)
    (hm : ∀ v, scale (x v) = 2 → x' v = x v) (ho : ∀ v, scale (x v) ≠ 2 → x' v ≤ 1 / 5 ∨ 4 / 5 ≤ x' v) :
    x' ∈ S.Theta := by
  have hsame : ∀ y, (∀ b, scale (x (S.ι (y, b))) = 2) → S.om y x' = S.om y x := fun y h ↦ by
    apply Complex.ext
    · rw [om_re, om_re, hm _ (h true), hm _ (h false)]
    · rw [om_im, om_im, hm _ (h true), hm _ (h false)]
  obtain ⟨⟨⟨-, hc⟩, -⟩, h1, y, hy⟩ := hx
  refine ⟨⟨⟨fun v ↦ (h01 v).1, fun v w hvw hadj ↦ (hc v w hvw hadj).imp (hz v) (hz w)⟩, fun v ↦ (h01 v).2⟩,
    fun z ↦ ?_, y, ?_⟩
  · by_cases h : ∀ b, scale (x (S.ι (z, b))) = 2
    · rw [hsame z h]
      exact h1 z
    · obtain ⟨b, hb⟩ := not_forall.1 h
      exact S.quarter_of_outside (ho _ hb)
  · have h2 : ∀ b, scale (x (S.ι (y, b))) = 2 := fun b ↦
      scale_eq_two_iff.2 (S.om_near' (hy.le.trans (by norm_num)) b)
    rw [hsame y h2]
    exact hy

/-! ## 6. Settling the coordinates near the middle -/

/-- The vertices whose pair has the value `v2` in the cell `r`. -/
def mid (r : Cell S.U) : Set V := {y | ∀ b, r (S.ι (y, b)) = v2}

/-- The factor that moves the norm `ρ` to `1/4`. -/
def fac (t ρ : ℝ) : ℝ := ((1 - t) * ρ + t / 4) / ρ

theorem fac_mem {t ρ : ℝ} (hρ : 1 / 4 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ fac t ρ ∧ fac t ρ ≤ 1 := by
  have h0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  have h1 := mul_nonneg ht0 (sub_nonneg.2 hρ)
  exact ⟨div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 ht1) h0.le) (by linarith)) h0.le,
    (div_le_one h0).2 (by linarith)⟩

theorem fac_mul (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : fac t ρ * ρ = (1 - t) * ρ + t / 4 := div_mul_cancel₀ _ hρ

theorem fac_zero {ρ : ℝ} (hρ : ρ ≠ 0) : fac 0 ρ = 1 := by
  rw [fac, sub_zero, one_mul, zero_div, add_zero, div_self hρ]

theorem coord_mul (c : ℝ) (z : ℂ) (b : Bool) : coord ((c : ℂ) * z) b = 1 / 2 + c * (coord z b - 1 / 2) := by
  cases b
  · rw [coord_ff, coord_ff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · rw [coord_tt, coord_tt, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring

theorem center_mem {c s : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hs : 1 / 5 ≤ s ∧ s ≤ 4 / 5) :
    1 / 5 ≤ 1 / 2 + c * (s - 1 / 2) ∧ 1 / 2 + c * (s - 1 / 2) ≤ 4 / 5 := by
  have h1 := mul_nonneg hc.1 (sub_nonneg.2 hs.1)
  have h2 := mul_nonneg hc.1 (sub_nonneg.2 hs.2)
  constructor <;> nlinarith [hc.2]

open Classical in
/-- Where `r` is `v2`, move the pairs to the norm `1/4`, and the other coordinates to `1/2`. -/
def settle (r : Cell S.U) (t : ℝ) (x : S.U → ℝ) (v : S.U) : ℝ :=
  if r v = v2 ∧ ∀ y ∈ S.mid r, ∀ b, S.ι (y, b) ≠ v then 1 / 2 + (1 - t) * (x v - 1 / 2)
  else S.tw (fun y ↦ if y ∈ S.mid r then ((fac t ‖S.om y x‖ : ℝ) : ℂ) else 1) x v

variable {r : Cell S.U}

theorem settle_mid (t : ℝ) (x : S.U → ℝ) {y : V} (hy : y ∈ S.mid r) (b : Bool) :
    S.settle r t x (S.ι (y, b)) = 1 / 2 + fac t ‖S.om y x‖ * (x (S.ι (y, b)) - 1 / 2) := by
  have hn : ¬(r (S.ι (y, b)) = v2 ∧ ∀ y' ∈ S.mid r, ∀ b', S.ι (y', b') ≠ S.ι (y, b)) := fun h ↦ h.2 y hy b rfl
  rw [settle, if_neg hn, tw_pair, if_pos hy, coord_mul, coord_om_eq]

theorem settle_free (t : ℝ) (x : S.U → ℝ) {v : S.U} (h1 : r v = v2) (h2 : ∀ y ∈ S.mid r, ∀ b, S.ι (y, b) ≠ v) :
    S.settle r t x v = 1 / 2 + (1 - t) * (x v - 1 / 2) := if_pos ⟨h1, h2⟩

theorem settle_of_ne (t : ℝ) (x : S.U → ℝ) {v : S.U} (h : r v ≠ v2) : S.settle r t x v = x v := by
  have hn : ¬(r v = v2 ∧ ∀ y ∈ S.mid r, ∀ b, S.ι (y, b) ≠ v) := fun h' ↦ h h'.1
  rw [settle, if_neg hn]
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · have hy : y ∉ S.mid r := fun hy ↦ h (hy b)
    exact S.tw_of_one x (if_neg hy) b
  · exact S.tw_of_ne _ x hv

theorem mid_or (r : Cell S.U) (v : S.U) :
    (∃ y ∈ S.mid r, ∃ b, S.ι (y, b) = v) ∨ ∀ y ∈ S.mid r, ∀ b, S.ι (y, b) ≠ v := by
  by_cases h : ∃ y ∈ S.mid r, ∃ b, S.ι (y, b) = v
  · exact Or.inl h
  · exact Or.inr fun y hy b e ↦ h ⟨y, hy, b, e⟩

theorem om_settle (t : ℝ) (x : S.U → ℝ) {y : V} (hy : y ∈ S.mid r) :
    S.om y (S.settle r t x) = ((fac t ‖S.om y x‖ : ℝ) : ℂ) * S.om y x := by
  apply Complex.ext
  · rw [om_re, S.settle_mid t x hy, S.settle_mid t x hy, Complex.re_ofReal_mul, om_re]
    ring
  · rw [om_im, S.settle_mid t x hy, S.settle_mid t x hy, Complex.im_ofReal_mul, om_im]
    ring

theorem norm_om_settle {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : S.Theta) {y : V} (hy : y ∈ S.mid r) :
    ‖S.om y (S.settle r t x.1)‖ = (1 - t) * ‖S.om y x.1‖ + t / 4 := by
  rw [S.om_settle t x.1 hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fac_mem (x.2.2.1 y) ht0 ht1).1,
    fac_mul t (S.norm_om_pos y x).ne']

theorem settle_zero (x : S.Theta) : S.settle r 0 x.1 = x.1 := by
  funext v
  by_cases h : r v = v2
  · rcases S.mid_or r v with ⟨y, hy, b, rfl⟩ | h'
    · rw [S.settle_mid 0 x.1 hy, fac_zero (S.norm_om_pos y x).ne']
      ring
    · rw [S.settle_free 0 x.1 h h']
      ring
  · exact S.settle_of_ne 0 x.1 h

theorem settle_center {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : S.Theta) {v : S.U} (h : r v = v2)
    (hv : 1 / 5 ≤ x.1 v ∧ x.1 v ≤ 4 / 5) : 1 / 5 ≤ S.settle r t x.1 v ∧ S.settle r t x.1 v ≤ 4 / 5 := by
  rcases S.mid_or r v with ⟨y, hy, b, rfl⟩ | h'
  · rw [S.settle_mid t x.1 hy]
    exact center_mem (fac_mem (x.2.2.1 y) ht0 ht1) hv
  · rw [S.settle_free t x.1 h h']
    exact center_mem ⟨by linarith, by linarith⟩ hv

theorem continuous_settle {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → S.U → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a y, S.om y (g a) ≠ 0) : Continuous fun a ↦ S.settle r (f a) (g a) := by
  refine continuous_pi fun v ↦ ?_
  have hv : Continuous fun a ↦ g a v := (continuous_apply v).comp hg
  by_cases h1 : r v = v2
  · rcases S.mid_or r v with ⟨y, hy, b, rfl⟩ | h2
    · have e : (fun a ↦ S.settle r (f a) (g a) (S.ι (y, b))) =
          fun a ↦ 1 / 2 + fac (f a) ‖S.om y (g a)‖ * (g a (S.ι (y, b)) - 1 / 2) :=
        funext fun a ↦ S.settle_mid _ _ hy b
      have hn : Continuous fun a ↦ ‖S.om y (g a)‖ := ((S.om_continuous y).comp hg).norm
      have hfac : Continuous fun a ↦ fac (f a) ‖S.om y (g a)‖ :=
        (((continuous_const.sub hf).mul hn).add (hf.div_const 4)).div hn fun a ↦ norm_ne_zero_iff.2 (h a y)
      rw [e]
      exact continuous_const.add (hfac.mul (hv.sub continuous_const))
    · have e : (fun a ↦ S.settle r (f a) (g a) v) = fun a ↦ 1 / 2 + (1 - f a) * (g a v - 1 / 2) :=
        funext fun a ↦ S.settle_free _ _ h1 h2
      rw [e]
      exact continuous_const.add ((continuous_const.sub hf).mul (hv.sub continuous_const))
  · have e : (fun a ↦ S.settle r (f a) (g a) v) = fun a ↦ g a v := funext fun a ↦ S.settle_of_ne _ _ h1
    rw [e]
    exact hv

/-! ## 7. The movement -/

variable [Nonempty V]

/-- The points of `Theta` that lie in all mirrors of `κ`. -/
def Face (κ : Finset (Cell S.U)) : Set S.Theta := {x | ∀ r ∈ κ, S.mir r x.1 = 0}

theorem move_mem (x : S.Theta) {w : Cell S.U → ℝ} (h : Fit x.1 w) (h1 : ∃ v, x.1 v = 1) :
    move x.1 w ∈ S.Theta ∧ ∀ r, (∀ r', w r' ≤ w r) → S.mir r (move x.1 w) = 0 := by
  have hc := h.inCube (S.inCube_Theta x)
  refine ⟨S.mem_Theta_of x.2 hc (fun v ↦ h.of_zero) (fun v ↦ h.of_two) fun v e ↦
    (h.outside e).imp And.right And.left, fun r hr ↦ (mir_zero_iff hc r).2 ⟨?_, fun r' ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := h1
    exact ⟨v, h.of_one hv⟩
  · rw [h.wt_eq, h.wt_eq]
    exact hr r'

/-- Settling keeps `Theta` and all mirrors, if exactly the coordinates with the value `v2` lie in `[1/5, 4/5]`. -/
theorem settle_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : S.Theta) (hc : ∀ v, scale (x.1 v) = 2 ↔ r v = v2) :
    S.settle r t x.1 ∈ S.Theta ∧ ∀ r', S.mir r' x.1 = 0 → S.mir r' (S.settle r t x.1) = 0 := by
  have h01 := S.inCube_Theta x
  have hcen : ∀ v, r v = v2 → 1 / 5 ≤ S.settle r t x.1 v ∧ S.settle r t x.1 v ≤ 4 / 5 := fun v h ↦
    S.settle_center ht0 ht1 x h (scale_eq_two_iff.1 ((hc v).2 h))
  have h01' : InCube (S.settle r t x.1) := fun v ↦ by
    by_cases h : r v = v2
    · exact ⟨by linarith [(hcen v h).1], by linarith [(hcen v h).2]⟩
    · rw [S.settle_of_ne t x.1 h]
      exact h01 v
  have hz : ∀ v, x.1 v = 0 → S.settle r t x.1 v = 0 := fun v e ↦ by
    have h : r v ≠ v2 := fun h ↦ by
      have h1 := (hc v).2 h
      rw [e, scale_zero] at h1
      norm_num at h1
    rw [S.settle_of_ne t x.1 h, e]
  constructor
  · obtain ⟨y, hy⟩ := x.2.2.2
    refine ⟨⟨⟨fun v ↦ (h01' v).1, fun v w hvw hadj ↦ (x.2.1.1.2 v w hvw hadj).imp (hz v) (hz w)⟩,
      fun v ↦ (h01' v).2⟩, fun z ↦ ?_, y, ?_⟩
    · by_cases hz' : z ∈ S.mid r
      · rw [S.norm_om_settle ht0 ht1 x hz']
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 (x.2.2.1 z))]
      · have hz'' : ¬∀ b, r (S.ι (z, b)) = v2 := hz'
        obtain ⟨b, hb⟩ := not_forall.1 hz''
        refine S.quarter_of_outside (b := b) ?_
        rw [S.settle_of_ne t x.1 hb]
        by_contra h
        rw [not_or] at h
        exact hb ((hc _).1 (scale_eq_two_iff.2 ⟨(not_le.1 h.1).le, (not_le.1 h.2).le⟩))
    · have hy' : y ∈ S.mid r := fun b ↦
        (hc _).1 (scale_eq_two_iff.2 (S.om_near' (hy.le.trans (by norm_num)) b))
      rw [S.norm_om_settle ht0 ht1 x hy', hy]
      ring
  · intro r' hr'
    have h1 : ‖x.1‖ = 1 := by
      obtain ⟨⟨v, hv⟩, -⟩ := (mir_zero_iff h01 r').1 hr'
      exact norm_eq_of (fun v ↦ (h01 v).1) (fun v ↦ (h01 v).2) hv
    refine (mir_congr (fun v ↦ (h01 v).1) (fun v ↦ (h01' v).1) (by rw [h1]; norm_num) (fun v ↦ ?_) r').trans hr'
    by_cases h : r v = v2
    · exact Or.inr ⟨scale_eq_two_iff.1 ((hc v).2 h), hcen v h⟩
    · exact Or.inl (S.settle_of_ne t x.1 h)

/-- Where the movement ends: the cells of `κ` have the same weight, the pairs of `mid r` have the norm `1/4`, and all other
coordinates with the value `v2` are `1/2`. -/
def Ends (κ : Finset (Cell S.U)) (r : Cell S.U) : Set S.Theta :=
  {x | x ∈ S.Face κ ∧ (∀ v, scale (x.1 v) = mean (unif κ) v) ∧ (∀ y ∈ S.mid r, ‖S.om y x.1‖ = 1 / 4) ∧
    ∀ v, r v = v2 → (∀ y ∈ S.mid r, ∀ b, S.ι (y, b) ≠ v) → x.1 v = 1 / 2}

variable {κ : Finset (Cell S.U)}

section Face

variable (h : Stack κ r) (x : S.Theta) (hx : x ∈ S.Face κ)
include h hx

theorem face_one : ∃ v, x.1 v = 1 := ((mir_zero_iff (S.inCube_Theta x) r).1 (hx r h.mem)).1

omit h in
theorem face_max : ∀ r ∈ κ, ∀ r', HalfCube.wt r' (sc x.1) ≤ HalfCube.wt r (sc x.1) := fun r hr ↦
  ((mir_zero_iff (S.inCube_Theta x) r).1 (hx r hr)).2

theorem face_adm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Adm x.1 (gather κ t x.1) :=
  gather_adm (S.inCube_Theta x) (S.face_max x hx) ⟨r, h.mem⟩ ht0 ht1

/-- The first step keeps `Theta` and the mirrors of `κ`. -/
theorem gather_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ x' : S.Theta, x'.1 = move x.1 (gather κ t x.1) ∧ x' ∈ S.Face κ := by
  have h1 := S.move_mem x (Fit.of_adm (S.inCube_Theta x) (S.face_adm h x hx ht0 ht1)) (S.face_one h x hx)
  exact ⟨⟨_, h1.1⟩, rfl, fun r' hr' ↦ h1.2 r' fun r'' ↦
    gather_max (S.inCube_Theta x) (S.face_max x hx) ⟨r, h.mem⟩ ht0 ht1 hr' r''⟩

/-- After the first step the coordinates are those of the mean of `κ`. -/
theorem scale_gather (v : S.U) : scale (move x.1 (gather κ 1 x.1) v) = mean (unif κ) v := by
  have h1 := (Fit.of_adm (S.inCube_Theta x) (S.face_adm h x hx zero_le_one le_rfl)).sc_eq
  have h2 : gather κ 1 x.1 = unif κ := gather_one (S.inCube_Theta x) (S.face_max x hx)
  rw [h2] at h1 ⊢
  exact congrFun h1 v

end Face

/-- **The points in all mirrors of `κ` can be moved to a torus, within the mirrors.** -/
theorem shrinks_Face (h : Stack κ r) : Shrinks (S.Face κ) (S.Ends κ r) := by
  let t₁ : I → ℝ := fun t ↦ min 1 (2 * (t : ℝ))
  let t₂ : I → ℝ := fun t ↦ max 0 (2 * (t : ℝ) - 1)
  have ht₁ : ∀ t, 0 ≤ t₁ t ∧ t₁ t ≤ 1 := fun t ↦
    ⟨le_min zero_le_one (mul_nonneg zero_le_two t.2.1), min_le_left _ _⟩
  have ht₂ : ∀ t, 0 ≤ t₂ t ∧ t₂ t ≤ 1 := fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩
  let M : I × S.Face κ → S.U → ℝ := fun q ↦ move q.2.1.1 (gather κ (t₁ q.1) q.2.1.1)
  have hM : ∀ q, ∃ x' : S.Theta, x'.1 = M q ∧ x' ∈ S.Face κ := fun q ↦
    S.gather_mem h q.2.1 q.2.2 (ht₁ q.1).1 (ht₁ q.1).2
  have key : ∀ q, ∃ x' : S.Theta, x'.1 = S.settle r (t₂ q.1) (M q) ∧ x' ∈ S.Face κ := by
    intro q
    obtain ⟨x', e, hx'⟩ := hM q
    rcases le_total ((q.1 : I) : ℝ) (1 / 2) with ht | ht
    · have e2 : t₂ q.1 = 0 := max_eq_left (by linarith)
      exact ⟨x', by rw [e2, ← e, S.settle_zero x'], hx'⟩
    · have e1 : t₁ q.1 = 1 := min_eq_left (by linarith)
      have hc : ∀ v, scale (x'.1 v) = 2 ↔ r v = v2 := fun v ↦ by
        rw [e]
        change scale (move q.2.1.1 (gather κ (t₁ q.1) q.2.1.1) v) = 2 ↔ _
        rw [e1, S.scale_gather h q.2.1 q.2.2]
        exact h.mean_eq_two_iff v
      have h1 := S.settle_mem (ht₂ q.1).1 (ht₂ q.1).2 x' hc
      exact ⟨⟨_, h1.1⟩, congrArg (S.settle r (t₂ q.1)) e, fun r' hr' ↦ h1.2 r' (hx' r' hr')⟩
  have hθ : ∀ q, S.settle r (t₂ q.1) (M q) ∈ S.Theta := fun q ↦ by
    obtain ⟨x', e, -⟩ := key q
    rw [← e]
    exact x'.2
  have cv : Continuous fun q : I × S.Face κ ↦ q.2.1.1 :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have ct : Continuous fun q : I × S.Face κ ↦ 2 * ((q.1 : I) : ℝ) :=
    continuous_const.mul (continuous_subtypeVal.comp continuous_fst)
  have c₁ : Continuous fun q : I × S.Face κ ↦ t₁ q.1 := continuous_const.min ct
  have c₂ : Continuous fun q : I × S.Face κ ↦ t₂ q.1 := continuous_const.max (ct.sub continuous_const)
  have cM : Continuous M := continuous_move.comp (cv.prodMk (continuous_gather c₁ cv fun q ↦
    (gather_den_pos (S.inCube_Theta q.2.1) (S.face_max q.2.1 q.2.2) ⟨r, h.mem⟩ (ht₁ q.1).1 (ht₁ q.1).2).ne'))
  have hom : ∀ q y, S.om y (M q) ≠ 0 := fun q y ↦ by
    obtain ⟨x', e, -⟩ := hM q
    rw [← e]
    exact norm_ne_zero_iff.1 (S.norm_om_pos y x').ne'
  refine ⟨⟨fun q ↦ ⟨S.settle r (t₂ q.1) (M q), hθ q⟩, (S.continuous_settle c₂ cM hom).subtype_mk _⟩,
    fun x ↦ Subtype.ext ?_, fun t x ↦ ?_, fun x ↦ ?_⟩
  · have e1 : t₁ 0 = 0 := by
      change min 1 (2 * ((0 : I) : ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero]
      exact min_eq_right zero_le_one
    have e2 : t₂ 0 = 0 := by
      change max 0 (2 * ((0 : I) : ℝ) - 1) = 0
      rw [Set.Icc.coe_zero, mul_zero]
      exact max_eq_left (by norm_num)
    have e3 : M (0, x) = x.1.1 := by
      change move x.1.1 (gather κ (t₁ 0) x.1.1) = x.1.1
      rw [e1, gather_zero]
      exact move_self (S.inCube_Theta x.1)
    change S.settle r (t₂ 0) (M (0, x)) = x.1.1
    rw [e2, e3]
    exact S.settle_zero x.1
  · obtain ⟨x', e, hx'⟩ := key (t, x)
    have e' : (⟨S.settle r (t₂ t) (M (t, x)), hθ (t, x)⟩ : S.Theta) = x' := Subtype.ext e.symm
    change (⟨S.settle r (t₂ t) (M (t, x)), hθ (t, x)⟩ : S.Theta) ∈ S.Face κ
    rw [e']
    exact hx'
  · have e1 : t₁ 1 = 1 := by
      change min 1 (2 * ((1 : I) : ℝ)) = 1
      rw [Set.Icc.coe_one]
      exact min_eq_left (by norm_num)
    have e2 : t₂ 1 = 1 := by
      change max 0 (2 * ((1 : I) : ℝ) - 1) = 1
      rw [Set.Icc.coe_one]
      exact (max_eq_right (by norm_num)).trans (by norm_num)
    obtain ⟨x₁, f1, -⟩ := hM (1, x)
    have f2 : ∀ v, scale (x₁.1 v) = mean (unif κ) v := fun v ↦ by
      rw [f1]
      change scale (move x.1.1 (gather κ (t₁ 1) x.1.1) v) = _
      rw [e1]
      exact S.scale_gather h x.1 x.2 v
    have hc : ∀ v, scale (x₁.1 v) = 2 ↔ r v = v2 := fun v ↦ by
      rw [f2]
      exact h.mean_eq_two_iff v
    obtain ⟨x₂, g1, g2⟩ := key (1, x)
    have g3 : x₂.1 = S.settle r 1 x₁.1 := by
      rw [g1, f1]
      change S.settle r (t₂ 1) _ = _
      rw [e2]
    have e' : (⟨S.settle r (t₂ 1) (M (1, x)), hθ (1, x)⟩ : S.Theta) = x₂ := Subtype.ext g1.symm
    change (⟨S.settle r (t₂ 1) (M (1, x)), hθ (1, x)⟩ : S.Theta) ∈ S.Ends κ r
    rw [e']
    refine ⟨g2, fun v ↦ ?_, fun y hy ↦ ?_, fun v hv hfree ↦ ?_⟩
    · rw [g3]
      by_cases hv : r v = v2
      · rw [(h.mean_eq_two_iff v).2 hv]
        exact scale_eq_two_iff.2 (S.settle_center zero_le_one le_rfl x₁ hv (scale_eq_two_iff.1 ((hc v).2 hv)))
      · rw [S.settle_of_ne 1 x₁.1 hv]
        exact f2 v
    · rw [g3, S.norm_om_settle zero_le_one le_rfl x₁ hy]
      ring
    · rw [g3, S.settle_free 1 x₁.1 hv hfree]
      ring

/-! ## 8. From one mirror into the others -/

omit [Nonempty V] in
theorem stack_single (r : Cell S.U) : Stack {r} r where
  mem := Finset.mem_singleton_self r
  le _ hr' := (Finset.mem_singleton.1 hr').le
  chain _ hr' _ hr'' := Or.inl ((Finset.mem_singleton.1 hr').trans (Finset.mem_singleton.1 hr'').symm).le

omit [Nonempty V] in
theorem mean_single (r : Cell S.U) (v : S.U) : mean (unif {r}) v = val (r v) := by
  have h : ∀ r', unif {r} r' * val (r' v) = if r' = r then val (r v) else 0 := fun r' ↦ by
    unfold unif
    by_cases e : r' = r
    · rw [if_pos (Finset.mem_singleton.2 e), if_pos e, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, e]
    · rw [if_neg fun h ↦ e (Finset.mem_singleton.1 h), if_neg e, zero_mul]
  change ∑ r', unif {r} r' * val (r' v) = val (r v)
  rw [Finset.sum_congr rfl fun r' _ ↦ h r', Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]

/-- **From the end of the mirror of `r` a path within this mirror leads into all mirrors of `κ`.** -/
theorem exists_path_Face (h : Stack κ r) (x : S.Theta) (hx : x ∈ S.Ends {r} r) :
    ∃ c : C(I, S.Theta), c 0 = x ∧ (∀ t, c t ∈ S.Face {r}) ∧ c 1 ∈ S.Face κ := by
  have h0 : ∀ v, scale (x.1 v) = val (r v) := fun v ↦ (hx.2.1 v).trans (S.mean_single r v)
  have h1 : ∃ v, x.1 v = 1 := S.face_one (S.stack_single r) x hx.1
  let w : ℝ → Cell S.U → ℝ := fun s r' ↦ (1 - s) * unif {r} r' + s * unif κ r'
  have hw0 : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ r', 0 ≤ w s r' := fun hs0 hs1 r' ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 hs1) (unif_nonneg r')) (mul_nonneg hs0 (unif_nonneg r'))
  have hw1 : ∀ s, ∑ r', w s r' = 1 := fun s ↦ by
    change ∑ r', ((1 - s) * unif {r} r' + s * unif κ r') = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_unif, (S.stack_single r).sum_unif]
    ring
  have hmem : ∀ {s : ℝ} {r'}, w s r' ≠ 0 → r' ∈ κ := fun {s r'} hr' ↦ by
    by_contra hn
    refine hr' ?_
    change (1 - s) * unif {r} r' + s * unif κ r' = 0
    have h2 : unif {r} r' = 0 := if_neg fun e ↦ hn (by rw [Finset.mem_singleton.1 e]; exact h.mem)
    have h3 : unif κ r' = 0 := if_neg hn
    rw [h2, h3, mul_zero, mul_zero, add_zero]
  have hfit : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → Fit x.1 (w s) := fun hs0 hs1 ↦
    Fit.of_cell h0 (hw0 hs0 hs1) (hw1 _) (fun r' r'' h' h'' ↦ h.chain r' (hmem h') r'' (hmem h''))
      fun r' h' ↦ h.le r' (hmem h')
  have hmax : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ r', w s r' ≤ w s r := fun {s} hs0 hs1 r' ↦ by
    have h2 : unif {r} r' ≤ unif {r} r := by
      unfold unif
      rw [if_pos (Finset.mem_singleton_self r)]
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.2 (Nat.cast_nonneg _)
    have h3 : unif κ r' ≤ unif κ r := by
      unfold unif
      rw [if_pos h.mem]
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.2 (Nat.cast_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs1)) (mul_le_mul_of_nonneg_left h3 hs0)
  have hmv : ∀ s : I, move x.1 (w s) ∈ S.Theta ∧ ∀ r', (∀ r'', w s r'' ≤ w s r') → S.mir r' (move x.1 (w s)) = 0 :=
    fun s ↦ S.move_mem x (hfit s.2.1 s.2.2) h1
  have hc : Continuous fun s : I ↦ move x.1 (w s) := by
    have hw : Continuous fun s : I ↦ w s := continuous_pi fun r' ↦
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)
    exact continuous_move.comp (continuous_const.prodMk hw)
  refine ⟨⟨fun s ↦ ⟨move x.1 (w s), (hmv s).1⟩, hc.subtype_mk _⟩, Subtype.ext ?_, fun s r' hr' ↦ ?_, fun r' hr' ↦ ?_⟩
  · funext v
    have h2 : w ((0 : I) : ℝ) = unif {r} := funext fun r' ↦ by
      change (1 - ((0 : I) : ℝ)) * unif {r} r' + ((0 : I) : ℝ) * unif κ r' = _
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    change x.1 v + (mean (w ((0 : I) : ℝ)) v - scale (x.1 v)) / 10 = x.1 v
    rw [h2, S.mean_single, h0, sub_self, zero_div, add_zero]
  · rw [Finset.mem_singleton.1 hr']
    exact (hmv s).2 r (hmax s.2.1 s.2.2)
  · refine (hmv 1).2 r' fun r'' ↦ ?_
    have h2 : ∀ r', w ((1 : I) : ℝ) r' = unif κ r' := fun r' ↦ by
      change (1 - ((1 : I) : ℝ)) * unif {r} r' + ((1 : I) : ℝ) * unif κ r' = _
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [h2, h2]
    unfold unif
    rw [if_pos hr']
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (Nat.cast_nonneg _)

end Sphere

end

end AsphericalHopfQuestion.Aspherical
