/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Corner
public import AsphericalHopfQuestion.Aspherical.HalfCubeMoves

/-!
# The mirror functions of the half-cubes

Let `x : G → ℝ` be a function with values `≥ 0` on a finite set, and `‖x‖` its largest value. The part `‖x‖ ≤ 1` is
thought of as a manifold with the boundary `‖x‖ = 1`. This file cuts the boundary into *mirrors*, one for each cell `r` of
`HalfCubes.lean`: `x` lies in the mirror `r` if no other cell has a larger weight at `x`.

* `stretch`: the points with `9/10 ≤ ‖x‖` go to the boundary. Only coordinates larger than `4/5` move. For fixed `‖x‖`
  this has an inverse, `unstretch` (`unstretch_stretch`, `stretch_unstretch`).
* `cellWt r x`: the weight of the cell `r` at the point `stretch x`.
* `mir r x`: the distance from the boundary, plus what is missing to the largest weight. The mirror is its set of zeros
  (`mir_eq_zero_iff`).
* `comparable`: mirrors that meet belong to comparable cells.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.HalfCube

noncomputable section

/-! ## Stretching one coordinate -/

/-- Stretch the interval from `4/5` to `ρ` to the interval from `4/5` to `1`. -/
def st (ρ s : ℝ) : ℝ := min s (4 / 5) + max 0 (s - 4 / 5) / (5 * (ρ - 4 / 5))

/-- The inverse of `st ρ`. -/
def un (ρ s : ℝ) : ℝ := min s (4 / 5) + max 0 (s - 4 / 5) * (5 * (ρ - 4 / 5))

theorem st_low {ρ s : ℝ} (h : s ≤ 4 / 5) : st ρ s = s := by
  unfold st
  rw [min_eq_left h, max_eq_left (by linarith), zero_div, add_zero]

theorem un_low {ρ s : ℝ} (h : s ≤ 4 / 5) : un ρ s = s := by
  unfold un
  rw [min_eq_left h, max_eq_left (by linarith), zero_mul, add_zero]

theorem st_high {ρ s : ℝ} (h : 4 / 5 ≤ s) : st ρ s = 4 / 5 + (s - 4 / 5) / (5 * (ρ - 4 / 5)) := by
  unfold st
  rw [min_eq_right h, max_eq_right (by linarith)]

theorem un_high {ρ s : ℝ} (h : 4 / 5 ≤ s) : un ρ s = 4 / 5 + (s - 4 / 5) * (5 * (ρ - 4 / 5)) := by
  unfold un
  rw [min_eq_right h, max_eq_right (by linarith)]

theorem un_st {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) (s : ℝ) : un ρ (st ρ s) = s := by
  have k : 0 < 5 * (ρ - 4 / 5) := by linarith
  rcases le_total s (4 / 5) with h | h
  · rw [st_low h, un_low h]
  · have q : 0 ≤ (s - 4 / 5) / (5 * (ρ - 4 / 5)) := div_nonneg (by linarith) k.le
    rw [st_high h, un_high (le_add_of_nonneg_right q), add_sub_cancel_left, div_mul_cancel₀ _ k.ne']
    ring

theorem st_un {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) (s : ℝ) : st ρ (un ρ s) = s := by
  have k : 0 < 5 * (ρ - 4 / 5) := by linarith
  rcases le_total s (4 / 5) with h | h
  · rw [un_low h, st_low h]
  · have q : 0 ≤ (s - 4 / 5) * (5 * (ρ - 4 / 5)) := mul_nonneg (by linarith) k.le
    rw [un_high h, st_high (le_add_of_nonneg_right q), add_sub_cancel_left, mul_div_cancel_right₀ _ k.ne']
    ring

theorem st_range {ρ s : ℝ} (hρ : 9 / 10 ≤ ρ) (h0 : 0 ≤ s) (h1 : s ≤ ρ) : 0 ≤ st ρ s ∧ st ρ s ≤ 1 := by
  have k : 0 < 5 * (ρ - 4 / 5) := by linarith
  rcases le_total s (4 / 5) with h | h
  · rw [st_low h]
    exact ⟨h0, by linarith⟩
  · have q : 0 ≤ (s - 4 / 5) / (5 * (ρ - 4 / 5)) := div_nonneg (by linarith) k.le
    have q' : (s - 4 / 5) / (5 * (ρ - 4 / 5)) ≤ 1 / 5 := by
      rw [div_le_iff₀ k]
      linarith
    rw [st_high h]
    exact ⟨by linarith, by linarith⟩

theorem un_range {ρ s : ℝ} (hρ : 9 / 10 ≤ ρ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ un ρ s ∧ un ρ s ≤ ρ := by
  have k : 0 < 5 * (ρ - 4 / 5) := by linarith
  rcases le_total s (4 / 5) with h | h
  · rw [un_low h]
    exact ⟨h0, by linarith⟩
  · have q : 0 ≤ (s - 4 / 5) * (5 * (ρ - 4 / 5)) := mul_nonneg (by linarith) k.le
    have q' : (s - 4 / 5) * (5 * (ρ - 4 / 5)) ≤ 1 / 5 * (5 * (ρ - 4 / 5)) :=
      mul_le_mul_of_nonneg_right (by linarith) k.le
    rw [un_high h]
    exact ⟨by linarith, by linarith⟩

theorem un_one (ρ : ℝ) : un ρ 1 = ρ := by
  rw [un_high (by norm_num)]
  ring

theorem st_self {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) : st ρ ρ = 1 := by
  have h := st_un hρ 1
  rwa [un_one] at h

/-! ## The largest value of a function `≥ 0` -/

variable {G : Type*} [Fintype G]

theorem norm_eq_of {x : G → ℝ} {ρ : ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ ρ) {v : G} (hv : x v = ρ) : ‖x‖ = ρ := by
  have hρ : 0 ≤ ρ := (h0 v).trans (h1 v)
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hρ).2 fun w => ?_
    rw [Real.norm_of_nonneg (h0 w)]
    exact h1 w
  · have h := norm_le_pi_norm x v
    rwa [Real.norm_of_nonneg (h0 v), hv] at h

theorem coord_le_norm {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (v : G) : x v ≤ ‖x‖ := by
  have h := norm_le_pi_norm x v
  rwa [Real.norm_of_nonneg (h0 v)] at h

theorem exists_norm [Nonempty G] {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) : ∃ v, x v = ‖x‖ := by
  obtain ⟨v, hv⟩ := Finite.exists_max x
  exact ⟨v, (norm_eq_of h0 hv rfl).symm⟩

/-! ## Stretching a point -/

/-- Stretch the interval from `4/5` to `‖x‖` to the interval from `4/5` to `1`; the coordinates up to `4/5` do not move.
So a point with `9/10 ≤ ‖x‖` goes to the boundary, and a point of the boundary does not move. -/
def stretch (x : G → ℝ) (v : G) : ℝ :=
  min (x v) (4 / 5) + max 0 (x v - 4 / 5) / (5 * (max ‖x‖ (9 / 10) - 4 / 5))

/-- The point with largest value `ρ` that is stretched to `c`. -/
def unstretch (ρ : ℝ) (c : G → ℝ) (v : G) : ℝ :=
  min (c v) (4 / 5) + max 0 (c v - 4 / 5) * (5 * (ρ - 4 / 5))

theorem stretch_apply {x : G → ℝ} (h : 9 / 10 ≤ ‖x‖) (v : G) : stretch x v = st ‖x‖ (x v) := by
  unfold stretch st
  rw [max_eq_left h]

omit [Fintype G] in
theorem unstretch_apply (ρ : ℝ) (c : G → ℝ) (v : G) : unstretch ρ c v = un ρ (c v) := rfl

theorem continuous_stretch : Continuous fun x : G → ℝ => stretch x := by
  refine continuous_pi fun v => ?_
  show Continuous fun x : G → ℝ => min (x v) (4 / 5) + max 0 (x v - 4 / 5) / (5 * (max ‖x‖ (9 / 10) - 4 / 5))
  have h1 : Continuous fun x : G → ℝ => x v := continuous_apply v
  refine (h1.min continuous_const).add ((continuous_const.max (h1.sub continuous_const)).div
    (continuous_const.mul ((continuous_norm.max continuous_const).sub continuous_const)) fun x => ?_)
  have h2 : (9 / 10 : ℝ) ≤ max ‖x‖ (9 / 10) := le_max_right _ _
  exact (by linarith : (0 : ℝ) < 5 * (max ‖x‖ (9 / 10) - 4 / 5)).ne'

omit [Fintype G] in
theorem continuous_unstretch : Continuous fun p : ℝ × (G → ℝ) => unstretch p.1 p.2 := by
  refine continuous_pi fun v => ?_
  show Continuous fun p : ℝ × (G → ℝ) => min (p.2 v) (4 / 5) + max 0 (p.2 v - 4 / 5) * (5 * (p.1 - 4 / 5))
  have h1 : Continuous fun p : ℝ × (G → ℝ) => p.2 v := (continuous_apply v).comp continuous_snd
  exact (h1.min continuous_const).add ((continuous_const.max (h1.sub continuous_const)).mul
    (continuous_const.mul (continuous_fst.sub continuous_const)))

theorem unstretch_stretch {x : G → ℝ} (h : 9 / 10 ≤ ‖x‖) : unstretch ‖x‖ (stretch x) = x := by
  funext v
  rw [unstretch_apply, stretch_apply h, un_st h]

theorem stretch_inCube {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : 9 / 10 ≤ ‖x‖) : InCube (stretch x) := by
  intro v
  rw [stretch_apply h]
  exact st_range h (h0 v) (coord_le_norm h0 v)

theorem stretch_one [Nonempty G] {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : 9 / 10 ≤ ‖x‖) : ∃ v, stretch x v = 1 := by
  obtain ⟨v, hv⟩ := exists_norm h0
  refine ⟨v, ?_⟩
  rw [stretch_apply h, hv, st_self h]

/-- A coordinate up to `4/5` is not stretched. -/
theorem stretch_low {x : G → ℝ} (h : 9 / 10 ≤ ‖x‖) {v : G} (hv : x v ≤ 4 / 5) : stretch x v = x v := by
  rw [stretch_apply h, st_low hv]

omit [Fintype G] in
theorem unstretch_nonneg {c : G → ℝ} (hc : InCube c) {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) (v : G) : 0 ≤ unstretch ρ c v :=
  (un_range hρ (hc v).1 (hc v).2).1

theorem norm_unstretch {c : G → ℝ} (hc : InCube c) (h1 : ∃ v, c v = 1) {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) :
    ‖unstretch ρ c‖ = ρ := by
  obtain ⟨v, hv⟩ := h1
  refine norm_eq_of (unstretch_nonneg hc hρ) (fun w => (un_range hρ (hc w).1 (hc w).2).2) (v := v) ?_
  rw [unstretch_apply, hv, un_one]

theorem stretch_unstretch {c : G → ℝ} (hc : InCube c) (h1 : ∃ v, c v = 1) {ρ : ℝ} (hρ : 9 / 10 ≤ ρ) :
    stretch (unstretch ρ c) = c := by
  have h := norm_unstretch hc h1 hρ
  funext v
  rw [stretch_apply (by rw [h]; exact hρ), h, unstretch_apply, st_un hρ]

/-! ## The weights and the mirror functions -/

omit [Fintype G] in
theorem continuous_sc : Continuous fun x : G → ℝ => sc x :=
  continuous_pi fun v => continuous_scale.comp (continuous_apply v)

section Mir

variable [Nonempty G]

/-- The weight of the cell `r` at the point `stretch x`. -/
def cellWt (r : Cell G) (x : G → ℝ) : ℝ := wt r (sc (stretch x))

/-- The mirror function of a cell: the distance from the boundary, plus what is missing to the largest weight. The mirror
is its set of zeros. Near a corner these functions are the coordinates of the corner. -/
def mir (r : Cell G) (x : G → ℝ) : ℝ := (1 - ‖x‖) + ((⨆ r', cellWt r' x) - cellWt r x)

theorem cellWt_nonneg (r : Cell G) (x : G → ℝ) : 0 ≤ cellWt r x := wt_nonneg r _

theorem continuous_cellWt (r : Cell G) : Continuous (cellWt r) :=
  (continuous_wt r).comp (continuous_sc.comp continuous_stretch)

theorem cellWt_le_iSup (r : Cell G) (x : G → ℝ) : cellWt r x ≤ ⨆ r', cellWt r' x :=
  le_ciSup (f := fun r' => cellWt r' x) (Set.finite_range _).bddAbove r

theorem exists_iSup (x : G → ℝ) : ∃ r : Cell G, cellWt r x = ⨆ r', cellWt r' x := by
  haveI : Nonempty (Cell G) := ⟨fun _ => Val.v0⟩
  exact exists_eq_ciSup_of_finite

theorem mir_nonneg {x : G → ℝ} (h1 : ‖x‖ ≤ 1) (r : Cell G) : 0 ≤ mir r x := by
  have h2 := cellWt_le_iSup r x
  unfold mir
  linarith

/-- A mirror lies in the boundary, and there the weight of its cell is the largest. -/
theorem mir_eq_zero_iff {x : G → ℝ} (h1 : ‖x‖ ≤ 1) (r : Cell G) :
    mir r x = 0 ↔ ‖x‖ = 1 ∧ cellWt r x = ⨆ r', cellWt r' x := by
  have h2 := cellWt_le_iSup r x
  unfold mir
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h3, h4⟩
    linarith

theorem sum_cellWt [DecidableEq G] {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : 9 / 10 ≤ ‖x‖) :
    ∑ r : Cell G, cellWt r x = 1 :=
  sum_wt (sc_box (stretch_inCube h0 h))

/-- Near the boundary the largest weight is positive. -/
theorem iSup_pos {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : 9 / 10 ≤ ‖x‖) : 0 < ⨆ r' : Cell G, cellWt r' x := by
  classical
  by_contra hn
  have h1 : ∀ r : Cell G, cellWt r x = 0 := fun r =>
    le_antisymm ((cellWt_le_iSup r x).trans (not_lt.1 hn)) (cellWt_nonneg r x)
  have h2 := sum_cellWt h0 h
  simp only [h1, Finset.sum_const_zero] at h2
  exact zero_ne_one h2

/-- **Mirrors that meet belong to comparable cells.** -/
theorem comparable {x : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ‖x‖ ≤ 1) {r r' : Cell G} (h : mir r x = 0)
    (h' : mir r' x = 0) : r ≤ r' ∨ r' ≤ r := by
  obtain ⟨h2, h3⟩ := (mir_eq_zero_iff h1 r).1 h
  obtain ⟨_, h4⟩ := (mir_eq_zero_iff h1 r').1 h'
  have h5 : (9 / 10 : ℝ) ≤ ‖x‖ := by
    rw [h2]
    norm_num
  have h6 := iSup_pos h0 h5
  refine wt_chain (sc_box (stretch_inCube h0 h5)) ?_ ?_
  · show 0 < cellWt r x
    rw [h3]
    exact h6
  · show 0 < cellWt r' x
    rw [h4]
    exact h6

/-- Coordinates in `[1/5, 4/5]` do not matter for the largest value, near the boundary. -/
theorem norm_congr {x x' : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h0' : ∀ v, 0 ≤ x' v) (h : 9 / 10 ≤ ‖x‖)
    (hc : ∀ v, x' v = x v ∨ (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ x' v ∧ x' v ≤ 4 / 5) : ‖x'‖ = ‖x‖ := by
  obtain ⟨v, hv⟩ := exists_norm h0
  refine norm_eq_of h0' (fun w => ?_) (v := v) ?_
  · rcases hc w with e | ⟨_, _, e⟩
    · rw [e]
      exact coord_le_norm h0 w
    · linarith
  · rcases hc v with e | ⟨⟨_, e⟩, _⟩
    · rw [e, hv]
    · exfalso
      rw [hv] at e
      linarith

/-- **Coordinates in `[1/5, 4/5]` do not matter for the mirror functions, near the boundary.** -/
theorem mir_congr {x x' : G → ℝ} (h0 : ∀ v, 0 ≤ x v) (h0' : ∀ v, 0 ≤ x' v) (h : 9 / 10 ≤ ‖x‖)
    (hc : ∀ v, x' v = x v ∨ (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ x' v ∧ x' v ≤ 4 / 5) (r : Cell G) :
    mir r x' = mir r x := by
  have hn := norm_congr h0 h0' h hc
  have h' : 9 / 10 ≤ ‖x'‖ := by
    rw [hn]
    exact h
  have e : sc (stretch x') = sc (stretch x) := by
    funext v
    show scale (stretch x' v) = scale (stretch x v)
    rcases hc v with e | ⟨⟨h1, h2⟩, h3, h4⟩
    · rw [stretch_apply h', stretch_apply h, hn, e]
    · rw [stretch_low h' h4, stretch_low h h2, scale_mid h3 h4, scale_mid h1 h2]
  unfold mir cellWt
  rw [hn, e]

theorem continuous_mir (r : Cell G) : Continuous (mir r) := by
  haveI : Nonempty (Cell G) := ⟨r⟩
  cases nonempty_fintype (Cell G)
  have e : (fun x : G → ℝ => ⨆ r', cellWt r' x) =
      fun x => (Finset.univ : Finset (Cell G)).sup' Finset.univ_nonempty fun r' => cellWt r' x :=
    funext fun x => (Finset.sup'_univ_eq_ciSup fun r' => cellWt r' x).symm
  have h : Continuous fun x : G → ℝ => ⨆ r', cellWt r' x := by
    rw [e]
    exact Continuous.finset_sup'_apply _ fun r' _ => continuous_cellWt r'
  exact (continuous_const.sub continuous_norm).add (h.sub (continuous_cellWt r))

end Mir

end

end AsphericalHopfQuestion.Aspherical.HalfCube
