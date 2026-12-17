/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Theta
public import AsphericalHopfQuestion.Aspherical.TorusWall

/-!
# `Theta` deforms to the space of tori

In `Theta` the complex number `om y` of a pair lies in the square `|re| + |im| ≤ 1` and has norm at
least `1/4`.  In polar coordinates this is a point of the circle and a depth: `1` on the small circle,
`0` on the boundary of the square (`toPolar`, `ofPolar`).  The number `1`, that is both coordinates
`0`, is the idle point.

`thetaRetract`: shrink all coordinates outside of the pairs to `0`.  What is left is `XX G univ`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology
open scoped unitInterval

noncomputable section

/-! ## Polar coordinates in the square -/

section Square

/-- The norm whose unit ball is the square. -/
def sqNorm (z : ℂ) : ℝ := |z.re| + |z.im|

theorem continuous_sqNorm : Continuous sqNorm :=
  Complex.continuous_re.abs.add Complex.continuous_im.abs

theorem norm_le_sqNorm (z : ℂ) : ‖z‖ ≤ sqNorm z := Complex.norm_le_abs_re_add_abs_im z

theorem sqNorm_le (z : ℂ) : sqNorm z ≤ 2 * ‖z‖ := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  change |z.re| + |z.im| ≤ 2 * ‖z‖
  linarith

theorem sqNorm_lt_two {u : ℂ} (hu : ‖u‖ = 1) : sqNorm u < 2 := by
  have h := (unit_iff u).1 hu
  rw [← sq_abs u.re, ← sq_abs u.im] at h
  change |u.re| + |u.im| < 2
  by_contra h'
  rw [not_lt] at h'
  nlinarith [sq_nonneg (|u.re| - |u.im|), sq_nonneg (|u.re| + |u.im| - 2)]

theorem one_le_sqNorm {u : ℂ} (hu : ‖u‖ = 1) : 1 ≤ sqNorm u :=
  hu.symm.le.trans (norm_le_sqNorm u)

theorem sqNorm_mul {r : ℝ} (hr : 0 ≤ r) (u : ℂ) : sqNorm ((r : ℂ) * u) = r * sqNorm u := by
  rw [sqNorm, sqNorm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
    abs_of_nonneg hr, mul_add]

theorem sqNorm_one : sqNorm 1 = 1 := by
  rw [sqNorm, Complex.one_re, Complex.one_im, abs_one, abs_zero, add_zero]

/-- The distance to the boundary of the square in the direction `u`. -/
def brim (u : ℂ) : ℝ := 1 / sqNorm u

theorem brim_gt {u : ℂ} (hu : ‖u‖ = 1) : 1 / 2 < brim u :=
  one_div_lt_one_div_of_lt (one_pos.trans_le (one_le_sqNorm hu)) (sqNorm_lt_two hu)

theorem brim_sub_pos {u : ℂ} (hu : ‖u‖ = 1) : 0 < brim u - 1 / 4 := by
  have h := brim_gt hu
  linarith

theorem brim_one : brim 1 = 1 := by rw [brim, sqNorm_one, div_one]

/-- The norm of the number with the polar coordinates `p`. -/
def rad (p : ℝ × ℂ) : ℝ := (1 - p.1) * brim p.2 + p.1 / 4

/-- The number with the polar coordinates `p`. -/
def ofPolar (p : ℝ × ℂ) : ℂ := (rad p : ℂ) * p.2

/-- The direction of a number. -/
def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- The depth and the direction of a number. -/
def toPolar (z : ℂ) : ℝ × ℂ := ((brim (dir z) - ‖z‖) / (brim (dir z) - 1 / 4), dir z)

theorem rad_ge {p : ℝ × ℂ} (hp : Coord p) : 1 / 4 ≤ rad p := by
  have h2 := mul_nonneg (sub_nonneg.2 hp.2.1) (brim_sub_pos hp.2.2).le
  rw [rad]
  linarith

theorem rad_le {p : ℝ × ℂ} (hp : Coord p) : rad p ≤ brim p.2 := by
  have h2 := mul_nonneg hp.1 (brim_sub_pos hp.2.2).le
  rw [rad]
  linarith

theorem norm_ofPolar {p : ℝ × ℂ} (hp : Coord p) : ‖ofPolar p‖ = rad p := by
  have h : 0 ≤ rad p := le_trans (by norm_num) (rad_ge hp)
  rw [ofPolar, norm_mul, Complex.norm_real, Real.norm_of_nonneg h, hp.2.2, mul_one]

theorem sqNorm_ofPolar {p : ℝ × ℂ} (hp : Coord p) : sqNorm (ofPolar p) ≤ 1 := by
  have h : 0 ≤ rad p := le_trans (by norm_num) (rad_ge hp)
  have h1 : 0 < sqNorm p.2 := one_pos.trans_le (one_le_sqNorm hp.2.2)
  rw [ofPolar, sqNorm_mul h]
  exact (le_div_iff₀ h1).1 (rad_le hp)

theorem ofPolar_idle : ofPolar idle = 1 := by
  have h : rad idle = 1 := by
    change (1 - (0 : ℝ)) * brim 1 + (0 : ℝ) / 4 = 1
    rw [brim_one]
    norm_num
  rw [ofPolar, h, Complex.ofReal_one, one_mul]
  rfl

theorem norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

theorem mul_dir {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * dir z = z := by
  have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [dir, ← mul_div_assoc, mul_div_cancel_left₀ _ h]

theorem dir_mul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) : dir ((r : ℂ) * u) = u := by
  have h : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hu, mul_one]
  rw [dir, h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

theorem toPolar_ofPolar {p : ℝ × ℂ} (hp : Coord p) : toPolar (ofPolar p) = p := by
  have h : 0 < rad p := lt_of_lt_of_le (by norm_num) (rad_ge hp)
  have h2 := (brim_sub_pos hp.2.2).ne'
  have hd : dir (ofPolar p) = p.2 := dir_mul h hp.2.2
  refine Prod.ext ?_ hd
  change (brim (dir (ofPolar p)) - ‖ofPolar p‖) / (brim (dir (ofPolar p)) - 1 / 4) = p.1
  rw [hd, norm_ofPolar hp, div_eq_iff h2, rad]
  ring

theorem ne_zero_of_quarter {z : ℂ} (h : 1 / 4 ≤ ‖z‖) : z ≠ 0 := by
  intro e
  rw [e, norm_zero] at h
  norm_num at h

theorem norm_le_brim {z : ℂ} (hz : z ≠ 0) (h : sqNorm z ≤ 1) : ‖z‖ ≤ brim (dir z) := by
  refine (le_div_iff₀ (one_pos.trans_le (one_le_sqNorm (norm_dir hz)))).2 ?_
  rw [← sqNorm_mul (norm_nonneg z), mul_dir hz]
  exact h

theorem coord_toPolar {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h2 : sqNorm z ≤ 1) : Coord (toPolar z) := by
  have hz := ne_zero_of_quarter h1
  have h3 := brim_gt (norm_dir hz)
  have h4 := norm_le_brim hz h2
  refine ⟨div_nonneg (by linarith) (by linarith), ?_, norm_dir hz⟩
  exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem ofPolar_toPolar {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) : ofPolar (toPolar z) = z := by
  have hz := ne_zero_of_quarter h1
  have h4 := (brim_sub_pos (norm_dir hz)).ne'
  have h5 : rad (toPolar z) = ‖z‖ := by
    have h6 : (toPolar z).1 * (brim (dir z) - 1 / 4) = brim (dir z) - ‖z‖ := div_mul_cancel₀ _ h4
    change (1 - (toPolar z).1) * brim (dir z) + (toPolar z).1 / 4 = ‖z‖
    linear_combination -h6
  rw [ofPolar, h5]
  exact mul_dir hz

theorem toPolar_one : toPolar 1 = idle := by
  have h : dir 1 = 1 := by rw [dir, norm_one, Complex.ofReal_one, div_one]
  refine Prod.ext ?_ h
  change (brim (dir 1) - ‖(1 : ℂ)‖) / (brim (dir 1) - 1 / 4) = 0
  rw [h, brim_one, norm_one, sub_self, zero_div]

theorem depth_of_quarter {z : ℂ} (h : ‖z‖ = 1 / 4) : (toPolar z).1 = 1 := by
  have h3 := (brim_sub_pos (norm_dir (ne_zero_of_quarter h.ge))).ne'
  change (brim (dir z) - ‖z‖) / (brim (dir z) - 1 / 4) = 1
  rw [h]
  exact div_self h3

variable {Z : Type*} [TopologicalSpace Z]

theorem continuous_brim {g : Z → ℂ} (hg : Continuous g) (h : ∀ z, ‖g z‖ = 1) :
    Continuous fun z ↦ brim (g z) :=
  continuous_const.div (continuous_sqNorm.comp hg) fun z ↦
    (one_pos.trans_le (one_le_sqNorm (h z))).ne'

theorem continuous_ofPolar {g : Z → ℝ × ℂ} (hg : Continuous g) (h : ∀ z, ‖(g z).2‖ = 1) :
    Continuous fun z ↦ ofPolar (g z) := by
  have h1 : Continuous fun z ↦ (g z).1 := continuous_fst.comp hg
  have h2 : Continuous fun z ↦ (g z).2 := continuous_snd.comp hg
  exact (Complex.continuous_ofReal.comp
    (((continuous_const.sub h1).mul (continuous_brim h2 h)).add (h1.div_const 4))).mul h2

theorem continuous_toPolar {g : Z → ℂ} (hg : Continuous g) (h : ∀ z, 1 / 4 ≤ ‖g z‖) :
    Continuous fun z ↦ toPolar (g z) := by
  have h0 : ∀ z, g z ≠ 0 := fun z ↦ ne_zero_of_quarter (h z)
  have h1 : Continuous fun z ↦ dir (g z) := hg.div (Complex.continuous_ofReal.comp hg.norm)
    fun z ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z))
  have h2 := continuous_brim h1 fun z ↦ norm_dir (h0 z)
  exact ((h2.sub hg.norm).div (h2.sub continuous_const)
    fun z ↦ (brim_sub_pos (norm_dir (h0 z))).ne').prodMk h1

/-! ### The two coordinates of a pair -/

theorem coord_true (z : ℂ) : coord z true = (1 - z.re + z.im) / 2 := if_pos rfl

theorem coord_false (z : ℂ) : coord z false = (1 - z.re - z.im) / 2 := if_neg Bool.false_ne_true

theorem continuous_coord (b : Bool) : Continuous fun z ↦ coord z b := by
  cases b
  · have e : (fun z ↦ coord z false) = fun z : ℂ ↦ (1 - z.re - z.im) / 2 := funext coord_false
    rw [e]
    exact ((continuous_const.sub Complex.continuous_re).sub Complex.continuous_im).div_const 2
  · have e : (fun z ↦ coord z true) = fun z : ℂ ↦ (1 - z.re + z.im) / 2 := funext coord_true
    rw [e]
    exact ((continuous_const.sub Complex.continuous_re).add Complex.continuous_im).div_const 2

theorem coord_mem {z : ℂ} (h : sqNorm z ≤ 1) (b : Bool) : 0 ≤ coord z b ∧ coord z b ≤ 1 := by
  have h0 : |z.re| + |z.im| ≤ 1 := h
  have h1 := le_abs_self z.re
  have h2 := neg_abs_le z.re
  have h3 := le_abs_self z.im
  have h4 := neg_abs_le z.im
  cases b
  · rw [coord_false]
    constructor <;> linarith
  · rw [coord_true]
    constructor <;> linarith

theorem coord_one (b : Bool) : coord 1 b = 0 := by
  cases b
  · rw [coord_false, Complex.one_re, Complex.one_im]
    norm_num
  · rw [coord_true, Complex.one_re, Complex.one_im]
    norm_num

end Square

/-! ## The complex numbers of a point -/

namespace Sphere

variable {V J : Type} {G : SimpleGraph V} (S : Sphere G J)

theorem om_of_coord {x : S.U → ℝ} {y : V} {z : ℂ} (h : ∀ b, x (S.ι (y, b)) = coord z b) :
    S.om y x = z := by
  refine Complex.ext ?_ ?_
  · change 1 - x (S.ι (y, true)) - x (S.ι (y, false)) = z.re
    rw [h, h, coord_true, coord_false]
    ring
  · change x (S.ι (y, true)) - x (S.ι (y, false)) = z.im
    rw [h, h, coord_true, coord_false]
    ring

theorem coord_om (x : S.U → ℝ) (y : V) (b : Bool) : coord (S.om y x) b = x (S.ι (y, b)) := by
  cases b
  · rw [coord_false]
    change (1 - (1 - x (S.ι (y, true)) - x (S.ι (y, false))) -
      (x (S.ι (y, true)) - x (S.ι (y, false)))) / 2 = _
    ring
  · rw [coord_true]
    change (1 - (1 - x (S.ι (y, true)) - x (S.ι (y, false))) +
      (x (S.ι (y, true)) - x (S.ι (y, false)))) / 2 = _
    ring

theorem sqNorm_om {x : S.U → ℝ} (hx : x ∈ S.Ball) (y : V) : sqNorm (S.om y x) ≤ 1 := by
  have h1 := hx.1.1 (S.ι (y, true))
  have h2 := hx.1.1 (S.ι (y, false))
  have h3 := hx.2 (S.ι (y, true))
  have h4 := hx.2 (S.ι (y, false))
  change |1 - x (S.ι (y, true)) - x (S.ι (y, false))| +
    |x (S.ι (y, true)) - x (S.ι (y, false))| ≤ 1
  rcases abs_cases (1 - x (S.ι (y, true)) - x (S.ι (y, false))) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases abs_cases (x (S.ι (y, true)) - x (S.ι (y, false))) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rw [e1, e2] <;> linarith

theorem continuous_om (y : V) : Continuous (S.om y) := by
  have e : S.om y = fun x : S.U → ℝ ↦
      ((1 - x (S.ι (y, true)) - x (S.ι (y, false)) : ℝ) : ℂ) +
        ((x (S.ι (y, true)) - x (S.ι (y, false)) : ℝ) : ℂ) * Complex.I :=
    funext fun x ↦ Complex.mk_eq_add_mul_I _ _
  have h1 : Continuous fun x : S.U → ℝ ↦ x (S.ι (y, true)) := continuous_apply _
  have h2 : Continuous fun x : S.U → ℝ ↦ x (S.ι (y, false)) := continuous_apply _
  rw [e]
  exact (Complex.continuous_ofReal.comp ((continuous_const.sub h1).sub h2)).add
    ((Complex.continuous_ofReal.comp (h1.sub h2)).mul continuous_const)

theorem om_eq_one {x : S.U → ℝ} {y : V} (h : ∀ b, x (S.ι (y, b)) = 0) : S.om y x = 1 :=
  S.om_of_coord fun b ↦ (h b).trans (coord_one b).symm

theorem exists_of_om_ne {x : S.U → ℝ} {y : V} (h : S.om y x ≠ 1) : ∃ b, x (S.ι (y, b)) ≠ 0 := by
  by_contra h'
  exact h (S.om_eq_one fun b ↦ by
    by_contra h2
    exact h' ⟨b, h2⟩)

/-! ## Into `Theta` -/

/-- The point with given polar coordinates of all pairs, and all other coordinates `0`. -/
def fill (g : V → ℝ × ℂ) : S.U → ℝ :=
  Function.extend S.ι (fun e ↦ coord (ofPolar (g e.1)) e.2) 0

theorem fill_ι (g : V → ℝ × ℂ) (e : V × Bool) :
    S.fill g (S.ι e) = coord (ofPolar (g e.1)) e.2 :=
  S.ι.injective.extend_apply _ _ e

theorem fill_other (g : V → ℝ × ℂ) {v : S.U} (h : ¬ ∃ e, S.ι e = v) : S.fill g v = 0 :=
  Function.extend_apply' _ _ v h

theorem om_fill (g : V → ℝ × ℂ) (y : V) : S.om y (S.fill g) = ofPolar (g y) :=
  S.om_of_coord fun b ↦ S.fill_ι g (y, b)

theorem fill_mem {f : V → ℝ × ℂ} (hf : f ∈ XX G Set.univ) : S.fill f ∈ S.Theta := by
  have idle0 : ∀ e : V × Bool, f e.1 = idle → S.fill f (S.ι e) = 0 := by
    intro e h
    rw [fill_ι, h, ofPolar_idle, coord_one]
  have hval : ∀ v, 0 ≤ S.fill f v ∧ S.fill f v ≤ 1 := by
    intro v
    by_cases h : ∃ e, S.ι e = v
    · obtain ⟨e, rfl⟩ := h
      rw [fill_ι]
      exact coord_mem (sqNorm_ofPolar (hf.1.1 e.1)) e.2
    · rw [S.fill_other f h]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨⟨fun v ↦ (hval v).1, fun v w hvw ha ↦ ?_⟩, fun v ↦ (hval v).2⟩, fun y ↦ ?_, ?_⟩
  · by_cases h : ∃ e, S.ι e = v
    · by_cases h' : ∃ e, S.ι e = w
      · obtain ⟨a, rfl⟩ := h
        obtain ⟨b, rfl⟩ := h'
        have hab : a ≠ b := fun e ↦ hvw (congrArg S.ι e)
        have h1 : a.1 ≠ b.1 := fun e ↦ ha ((S.full a b).2 ⟨hab, Or.inl e⟩)
        have h2 : ¬ G.Adj a.1 b.1 := fun e ↦ ha ((S.full a b).2 ⟨hab, Or.inr e⟩)
        exact (hf.1.2 a.1 b.1 h1 h2).imp (idle0 a) (idle0 b)
      · exact Or.inr (S.fill_other f h')
    · exact Or.inl (S.fill_other f h)
  · rw [om_fill, norm_ofPolar (hf.1.1 y)]
    exact rad_ge (hf.1.1 y)
  · obtain ⟨y, hy⟩ := hf.2.2
    refine ⟨y, ?_⟩
    rw [om_fill, norm_ofPolar (hf.1.1 y), rad, hy, sub_self, zero_mul, zero_add]

theorem continuous_fill : Continuous fun f : XX G Set.univ ↦ S.fill f.1 := by
  refine continuous_pi fun v ↦ ?_
  by_cases h : ∃ e, S.ι e = v
  · obtain ⟨e, rfl⟩ := h
    have h1 : (fun f : XX G Set.univ ↦ S.fill f.1 (S.ι e)) =
        fun f ↦ coord (ofPolar (f.1 e.1)) e.2 := funext fun f ↦ S.fill_ι f.1 e
    rw [h1]
    exact (continuous_coord e.2).comp (continuous_ofPolar
      ((continuous_apply e.1).comp continuous_subtypeVal) fun f ↦ (f.2.1.1 e.1).2.2)
  · have h1 : (fun f : XX G Set.univ ↦ S.fill f.1 v) = fun _ ↦ 0 :=
      funext fun f ↦ S.fill_other f.1 h
    rw [h1]
    exact continuous_const

/-! ## Out of `Theta` -/

theorem polar_mem {x : S.U → ℝ} (hx : x ∈ S.Theta) :
    (fun y ↦ toPolar (S.om y x)) ∈ XX G Set.univ := by
  refine ⟨⟨fun y ↦ coord_toPolar (hx.2.1 y) (S.sqNorm_om hx.1 y), fun y z hyz ha ↦ ?_⟩,
    fun y hy ↦ absurd (Set.mem_univ y) hy, ?_⟩
  · by_cases h : S.om y x = 1
    · have e : toPolar (S.om y x) = idle := by rw [h, toPolar_one]
      exact Or.inl e
    · obtain ⟨b, hb⟩ := S.exists_of_om_ne h
      have h1 : S.om z x = 1 := S.om_eq_one fun b' ↦
        (hx.1.1.2 (S.ι (y, b)) (S.ι (z, b'))
          (fun e ↦ hyz (congrArg Prod.fst (S.ι.injective e)))
          fun e ↦ ((S.full _ _).1 e).2.elim hyz ha).resolve_left hb
      have e : toPolar (S.om z x) = idle := by rw [h1, toPolar_one]
      exact Or.inr e
  · obtain ⟨y, hy⟩ := hx.2.2
    exact ⟨y, depth_of_quarter hy⟩

theorem continuous_polar : Continuous fun x : S.Theta ↦ fun y ↦ toPolar (S.om y x.1) := by
  refine continuous_pi fun y ↦ ?_
  have h1 : Continuous fun x : S.Theta ↦ S.om y x.1 :=
    (S.continuous_om y).comp continuous_subtypeVal
  exact continuous_toPolar h1 fun x ↦ x.2.2.1 y

/-! ## The deformation -/

open Classical in
/-- Shrink the coordinates outside of the pairs. -/
def shrink (t : ℝ) (x : S.U → ℝ) (v : S.U) : ℝ := if ∃ e, S.ι e = v then x v else (1 - t) * x v

theorem shrink_ι (t : ℝ) (x : S.U → ℝ) (e : V × Bool) : S.shrink t x (S.ι e) = x (S.ι e) :=
  if_pos ⟨e, rfl⟩

theorem shrink_other (t : ℝ) (x : S.U → ℝ) {v : S.U} (h : ¬ ∃ e, S.ι e = v) :
    S.shrink t x v = (1 - t) * x v := if_neg h

theorem om_shrink (t : ℝ) (x : S.U → ℝ) (y : V) : S.om y (S.shrink t x) = S.om y x :=
  S.om_of_coord fun b ↦ (S.shrink_ι t x (y, b)).trans (S.coord_om x y b).symm

theorem shrink_mem (t : I) {x : S.U → ℝ} (hx : x ∈ S.Theta) : S.shrink t x ∈ S.Theta := by
  have hval : ∀ v, 0 ≤ S.shrink t x v ∧ S.shrink t x v ≤ x v := by
    intro v
    have h0 := hx.1.1.1 v
    by_cases h : ∃ e, S.ι e = v
    · obtain ⟨e, rfl⟩ := h
      rw [shrink_ι]
      exact ⟨h0, le_rfl⟩
    · rw [S.shrink_other _ _ h]
      exact ⟨mul_nonneg (sub_nonneg.2 t.2.2) h0,
        mul_le_of_le_one_left h0 (sub_le_self _ t.2.1)⟩
  have hzero : ∀ v, x v = 0 → S.shrink t x v = 0 := fun v h ↦
    le_antisymm ((hval v).2.trans h.le) (hval v).1
  refine ⟨⟨⟨fun v ↦ (hval v).1, fun v w hvw ha ↦
    (hx.1.1.2 v w hvw ha).imp (hzero v) (hzero w)⟩, fun v ↦ (hval v).2.trans (hx.1.2 v)⟩,
    fun y ↦ ?_, ?_⟩
  · rw [om_shrink]
    exact hx.2.1 y
  · obtain ⟨y, hy⟩ := hx.2.2
    exact ⟨y, by rw [om_shrink]; exact hy⟩

theorem continuous_shrink : Continuous fun q : I × S.Theta ↦ S.shrink (q.1 : ℝ) q.2.1 := by
  refine continuous_pi fun v ↦ ?_
  have h2 : Continuous fun q : I × S.Theta ↦ q.2.1 v :=
    (continuous_apply v).comp (continuous_subtypeVal.comp continuous_snd)
  by_cases h : ∃ e, S.ι e = v
  · have h1 : (fun q : I × S.Theta ↦ S.shrink (q.1 : ℝ) q.2.1 v) = fun q ↦ q.2.1 v :=
      funext fun q ↦ if_pos h
    rw [h1]
    exact h2
  · have h1 : (fun q : I × S.Theta ↦ S.shrink (q.1 : ℝ) q.2.1 v) =
        fun q ↦ (1 - (q.1 : ℝ)) * q.2.1 v := funext fun q ↦ S.shrink_other _ _ h
    rw [h1]
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul h2

/-- **`Theta` deforms to the space of tori.** -/
def thetaRetract : Retract S.Theta (XX G Set.univ) where
  i := ⟨fun f ↦ ⟨S.fill f.1, S.fill_mem f.2⟩, S.continuous_fill.subtype_mk _⟩
  r := ⟨fun x ↦ ⟨fun y ↦ toPolar (S.om y x.1), S.polar_mem x.2⟩, S.continuous_polar.subtype_mk _⟩
  H := ⟨fun q ↦ ⟨S.shrink (q.1 : ℝ) q.2.1, S.shrink_mem q.1 q.2.2⟩,
    S.continuous_shrink.subtype_mk _⟩
  r_i f := by
    refine Subtype.ext (funext fun y ↦ ?_)
    change toPolar (S.om y (S.fill f.1)) = f.1 y
    rw [om_fill, toPolar_ofPolar (f.2.1.1 y)]
  H_zero x := by
    refine Subtype.ext (funext fun v ↦ ?_)
    change S.shrink 0 x.1 v = x.1 v
    by_cases h : ∃ e, S.ι e = v
    · exact if_pos h
    · rw [S.shrink_other _ _ h, sub_zero, one_mul]
  H_one x := by
    refine Subtype.ext (funext fun v ↦ ?_)
    change S.shrink 1 x.1 v = S.fill (fun y ↦ toPolar (S.om y x.1)) v
    by_cases h : ∃ e, S.ι e = v
    · obtain ⟨e, rfl⟩ := h
      rw [shrink_ι, fill_ι, ofPolar_toPolar (x.2.2.1 e.1)]
      exact (S.coord_om x.1 e.1 e.2).symm
    · rw [S.shrink_other _ _ h, S.fill_other _ h, sub_self, zero_mul]
  H_i t f := by
    refine Subtype.ext (funext fun v ↦ ?_)
    change S.shrink (t : ℝ) (S.fill f.1) v = S.fill f.1 v
    by_cases h : ∃ e, S.ι e = v
    · exact if_pos h
    · rw [S.shrink_other _ _ h, S.fill_other _ h, mul_zero]

end Sphere

end

end AsphericalHopfQuestion.Aspherical
