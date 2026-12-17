/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.HalfCubes

/-!
# Moves that change the barycentric coordinates and nothing else

Let `x` be a point of `[0,1]^G`, and `sc x` the point with the coordinates `scale (x v)` in `[0,4]`. If `w` are other weights
on the cells that have positive weight at `x`, then the *move*

`move x w v = x v + (mean w v - scale (x v)) / 10`

gives a point whose weights are exactly `w` (`wt_move`). It fixes every coordinate in `[1/5, 4/5]` (`move_of_two`), and the
coordinates 0 and 1 (`move_of_zero`, `move_of_one`). All other coordinates stay outside `(1/5, 4/5)` (`move_outside`). So
these moves act on the manifold of the aspherical degree-one example, and on every slice of it. They give the product
structure at the mirrors and contract the mirrors to tori.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.HalfCube

noncomputable section

open Val

/-! ## Rounding at the special values -/

theorem rd_zero {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : rd 0 l = v0 := by
  refine (rd_spec (by norm_num) (by norm_num) l0 l1).2.2 v0 l0 ?_
  simp only [hi, abs_zero, sub_zero]
  exact l1

theorem rd_four {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : rd 4 l = v4 := by
  refine (rd_spec (by norm_num) (by norm_num) l0 l1).2.2 v4 l0 ?_
  simp only [hi, sub_self, abs_zero, sub_zero]
  exact l1

theorem val_rd_le_two {s l : ℝ} (h : s ≤ 2) (l0 : 0 < l) : val (rd s l) ≤ 2 := by
  have e4 : |s - 4| = 4 - s := by
    rw [abs_of_nonpos (by linarith)]
    ring
  unfold rd
  rw [e4]
  split_ifs <;> simp only [val] <;> linarith

theorem two_le_val_rd {s l : ℝ} (h : 2 ≤ s) (l0 : 0 < l) (l1 : l < 1) : 2 ≤ val (rd s l) := by
  have e0 : |s| = s := abs_of_nonneg (by linarith)
  have e2 : |s - 2| = s - 2 := abs_of_nonneg (by linarith)
  unfold rd
  rw [e0, e2]
  split_ifs <;> simp only [val] <;> linarith

/-! ## The scale at the special values -/

theorem scale_zero : scale 0 = 0 := by
  rw [scale_low (by norm_num), mul_zero]

theorem scale_one : scale 1 = 4 := by
  rw [scale_high (by norm_num)]
  norm_num

theorem scale_eq_two_iff {x : ℝ} : scale x = 2 ↔ 1 / 5 ≤ x ∧ x ≤ 4 / 5 := by
  constructor
  · intro h
    constructor
    · by_contra h1
      have h2 := not_le.1 h1
      rw [scale_low h2.le] at h
      linarith
    · by_contra h1
      have h2 := not_le.1 h1
      rw [scale_high h2.le] at h
      linarith
  · rintro ⟨h, h'⟩
    exact scale_mid h h'

theorem scale_of_lt_two {x : ℝ} (h : scale x < 2) : scale x = 10 * x := by
  rcases le_total x (1 / 5) with h1 | h1
  · exact scale_low h1
  exfalso
  rcases le_total x (4 / 5) with h2 | h2
  · rw [scale_mid h1 h2] at h
    exact lt_irrefl _ h
  · rw [scale_high h2] at h
    linarith

theorem scale_of_two_lt {x : ℝ} (h : 2 < scale x) : scale x = 10 * x - 6 := by
  rcases le_total (4 / 5) x with h1 | h1
  · exact scale_high h1
  exfalso
  rcases le_total x (1 / 5) with h2 | h2
  · rw [scale_low h2] at h
    linarith
  · rw [scale_mid h2 h1] at h
    exact lt_irrefl _ h

/-! ## Means of cells -/

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem mean_le {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1) {v : G} {c : ℝ}
    (h : ∀ r, w r ≠ 0 → val (r v) ≤ c) : mean w v ≤ c := by
  calc mean w v ≤ ∑ r, w r * c := Finset.sum_le_sum fun r _ => by
        by_cases hr : w r = 0
        · simp [hr]
        · exact mul_le_mul_of_nonneg_left (h r hr) (w0 r)
    _ = c := by rw [← Finset.sum_mul, w1, one_mul]

theorem le_mean {w : Cell G → ℝ} (w0 : ∀ r, 0 ≤ w r) (w1 : ∑ r, w r = 1) {v : G} {c : ℝ}
    (h : ∀ r, w r ≠ 0 → c ≤ val (r v)) : c ≤ mean w v := by
  calc c = ∑ r, w r * c := by rw [← Finset.sum_mul, w1, one_mul]
    _ ≤ mean w v := Finset.sum_le_sum fun r _ => by
        by_cases hr : w r = 0
        · simp [hr]
        · exact mul_le_mul_of_nonneg_left (h r hr) (w0 r)

/-- The point whose barycentric coordinates we use: every coordinate on the scale from 0 to 4. -/
def sc (x : G → ℝ) : G → ℝ := fun v => scale (x v)

/-- `x` lies in the cube `[0,1]^G`. -/
def InCube (x : G → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1

omit [Fintype G] [DecidableEq G] in
theorem sc_box {x : G → ℝ} (hx : InCube x) : Box (sc x) := fun v =>
  ⟨scale_nonneg (hx v).1, scale_le_four (hx v).2⟩

/-- The move of `x` to the weights `w`. -/
def move (x : G → ℝ) (w : Cell G → ℝ) : G → ℝ := fun v => x v + (mean w v - scale (x v)) / 10

theorem continuous_move : Continuous fun p : (G → ℝ) × (Cell G → ℝ) => move p.1 p.2 := by
  refine continuous_pi fun v => ?_
  have h1 : Continuous fun p : (G → ℝ) × (Cell G → ℝ) => p.1 v := (continuous_apply v).comp continuous_fst
  have h2 : Continuous fun p : (G → ℝ) × (Cell G → ℝ) => mean p.2 v :=
    continuous_finsetSum _ fun r _ => ((continuous_apply r).comp continuous_snd).mul continuous_const
  exact h1.add ((h2.sub (continuous_scale.comp h1)).div_const 10)

/-! ## Moves -/

variable [Nonempty G]

omit [DecidableEq G] in
theorem cell_le_two {t : G → ℝ} (ht : Box t) {r : Cell G} (hr : 0 < wt r t) {v : G} (h : t v ≤ 2) :
    val (r v) ≤ 2 := by
  obtain ⟨l, l0, _, rfl⟩ := exists_level ht hr
  exact val_rd_le_two h l0

omit [DecidableEq G] in
theorem two_le_cell {t : G → ℝ} (ht : Box t) {r : Cell G} (hr : 0 < wt r t) {v : G} (h : 2 ≤ t v) :
    2 ≤ val (r v) := by
  obtain ⟨l, l0, l1, rfl⟩ := exists_level ht hr
  exact two_le_val_rd h l0 l1

omit [DecidableEq G] in
theorem cell_eq_zero {t : G → ℝ} (ht : Box t) {r : Cell G} (hr : 0 < wt r t) {v : G} (h : t v = 0) :
    r v = v0 := by
  obtain ⟨l, l0, l1, rfl⟩ := exists_level ht hr
  show rd (t v) l = v0
  rw [h]
  exact rd_zero l0 l1

omit [DecidableEq G] in
theorem cell_eq_four {t : G → ℝ} (ht : Box t) {r : Cell G} (hr : 0 < wt r t) {v : G} (h : t v = 4) :
    r v = v4 := by
  obtain ⟨l, l0, l1, rfl⟩ := exists_level ht hr
  show rd (t v) l = v4
  rw [h]
  exact rd_four l0 l1

/-- Weights that `x` can be moved to: they have sum 1, and they live on the cells that have positive weight at `x`. -/
structure Adm (x : G → ℝ) (w : Cell G → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ w r
  sum_one : ∑ r, w r = 1
  supp : ∀ r, w r ≠ 0 → 0 < wt r (sc x)

theorem mean_eq_two {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) {v : G} (h : scale (x v) = 2) :
    mean w v = 2 :=
  le_antisymm (mean_le hw.nonneg hw.sum_one fun r hr => cell_le_two (sc_box hx) (hw.supp r hr) (le_of_eq h))
    (le_mean hw.nonneg hw.sum_one fun r hr => two_le_cell (sc_box hx) (hw.supp r hr) (le_of_eq h.symm))

/-- After the move the point `sc` is the mean of the cells with the new weights. -/
theorem sc_move {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) : sc (move x w) = mean w := by
  funext v
  show scale (x v + (mean w v - scale (x v)) / 10) = mean w v
  rcases lt_trichotomy (scale (x v)) 2 with h | h | h
  · exact scale_move (Or.inl ⟨h, mean_le hw.nonneg hw.sum_one fun r hr =>
      cell_le_two (sc_box hx) (hw.supp r hr) (le_of_lt h)⟩)
  · rw [mean_eq_two hx hw h, h, sub_self, zero_div, add_zero, h]
  · exact scale_move (Or.inr ⟨h, le_mean hw.nonneg hw.sum_one fun r hr =>
      two_le_cell (sc_box hx) (hw.supp r hr) (le_of_lt h)⟩)

/-- **The move gives exactly the weights `w`.** -/
theorem wt_move {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) (r : Cell G) :
    wt r (sc (move x w)) = w r := by
  rw [sc_move hx hw]
  exact wt_eq hw.nonneg hw.sum_one
    (fun r r' hr hr' => wt_chain (sc_box hx) (hw.supp r hr) (hw.supp r' hr')) r

/-- **Coordinates in `[1/5, 4/5]` are fixed.** -/
theorem move_of_two {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) {v : G} (h : scale (x v) = 2) :
    move x w v = x v := by
  show x v + (mean w v - scale (x v)) / 10 = x v
  rw [mean_eq_two hx hw h, h, sub_self, zero_div, add_zero]

/-- Coordinates 0 are fixed. -/
theorem move_of_zero {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) {v : G} (h : x v = 0) :
    move x w v = 0 := by
  have hs : sc x v = 0 := by
    show scale (x v) = 0
    rw [h, scale_zero]
  have hc : ∀ r, w r ≠ 0 → val (r v) = 0 := fun r hr => by
    rw [cell_eq_zero (sc_box hx) (hw.supp r hr) hs]
    rfl
  have hm : mean w v = 0 :=
    le_antisymm (mean_le hw.nonneg hw.sum_one fun r hr => le_of_eq (hc r hr))
      (le_mean hw.nonneg hw.sum_one fun r hr => le_of_eq (hc r hr).symm)
  show x v + (mean w v - scale (x v)) / 10 = 0
  rw [hm, h, scale_zero, sub_self, zero_div, add_zero]

/-- Coordinates 1 are fixed. -/
theorem move_of_one {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) {v : G} (h : x v = 1) :
    move x w v = 1 := by
  have hs : sc x v = 4 := by
    show scale (x v) = 4
    rw [h, scale_one]
  have hc : ∀ r, w r ≠ 0 → val (r v) = 4 := fun r hr => by
    rw [cell_eq_four (sc_box hx) (hw.supp r hr) hs]
    rfl
  have hm : mean w v = 4 :=
    le_antisymm (mean_le hw.nonneg hw.sum_one fun r hr => le_of_eq (hc r hr))
      (le_mean hw.nonneg hw.sum_one fun r hr => le_of_eq (hc r hr).symm)
  show x v + (mean w v - scale (x v)) / 10 = 1
  rw [hm, h, scale_one, sub_self, zero_div, add_zero]

/-- **A coordinate outside `[1/5, 4/5]` stays outside the open interval**, on its side, and inside `[0,1]`. -/
theorem move_outside {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) {v : G} (h : scale (x v) ≠ 2) :
    0 ≤ move x w v ∧ move x w v ≤ 1 / 5 ∨ 4 / 5 ≤ move x w v ∧ move x w v ≤ 1 := by
  have hb := mean_box hw.nonneg hw.sum_one v
  have e : move x w v = x v + (mean w v - scale (x v)) / 10 := rfl
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : mean w v ≤ 2 := mean_le hw.nonneg hw.sum_one fun r hr =>
      cell_le_two (sc_box hx) (hw.supp r hr) (le_of_lt h1)
    rw [scale_of_lt_two h1] at e
    exact Or.inl ⟨by linarith [hb.1], by linarith⟩
  · have h2 : 2 ≤ mean w v := le_mean hw.nonneg hw.sum_one fun r hr =>
      two_le_cell (sc_box hx) (hw.supp r hr) (le_of_lt h1)
    rw [scale_of_two_lt h1] at e
    exact Or.inr ⟨by linarith, by linarith [hb.2]⟩

theorem move_unit {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) : InCube (move x w) := by
  intro v
  by_cases h : scale (x v) = 2
  · rw [move_of_two hx hw h]
    exact hx v
  · rcases move_outside hx hw h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩

/-- The move to the own weights does nothing. -/
theorem move_self {x : G → ℝ} (hx : InCube x) : move x (fun r => wt r (sc x)) = x := by
  funext v
  have h : mean (fun r => wt r (sc x)) v = scale (x v) := sum_wt_val (sc_box hx) v
  show x v + (mean (fun r => wt r (sc x)) v - scale (x v)) / 10 = x v
  rw [h, sub_self, zero_div, add_zero]

/-- Two moves, one after the other, are one move. -/
theorem move_move {x : G → ℝ} {w : Cell G → ℝ} (hx : InCube x) (hw : Adm x w) (w' : Cell G → ℝ) :
    move (move x w) w' = move x w' := by
  funext v
  have h : scale (move x w v) = mean w v := congrFun (sc_move hx hw) v
  show move x w v + (mean w' v - scale (move x w v)) / 10 = x v + (mean w' v - scale (x v)) / 10
  rw [h]
  show x v + (mean w v - scale (x v)) / 10 + (mean w' v - mean w v) / 10 = x v + (mean w' v - scale (x v)) / 10
  ring

end

end AsphericalHopfQuestion.Aspherical.HalfCube
