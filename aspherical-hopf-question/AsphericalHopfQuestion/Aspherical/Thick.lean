/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WCover

/-!
# A product neighbourhood of `W` in the ball

`W` has codimension two in the ball of the fan.  This file writes down an open embedding of `W × ℝ × ℝ`
into the ball that keeps every mirror (`Sphere.exists_thick`).

* One direction is the flow of `Theta`: `W` is the fibre of the map to the circle, and this map turns
  with constant speed along the flow.
* In the other direction the numbers `5/16 - ‖om y‖` are multiplied by a factor `c`, for all `y` where
  they are positive (`Sphere.grow`).  Let `level` be the largest of the numbers `max 0 (5/16 - ‖om y‖)`.
  It is multiplied by `c` too, and `Theta` is the part of the ball where it is `1/16`.

Both maps move only coordinates between `1/5` and `4/5`, and such coordinates do not matter for the
mirrors.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

/-! ## 1. General remarks -/

/-- A map with a continuous inverse on an open set is an open embedding. -/
theorem isOpenEmbedding_of_inverse {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {f : A → Y}
    {O : Set Y} (hO : IsOpen O) (hf : Continuous f) (hfO : ∀ a, f a ∈ O) (g : O → A)
    (hg : Continuous g) (h1 : ∀ a, g ⟨f a, hfO a⟩ = a) (h2 : ∀ y : O, f (g y) = y) :
    IsOpenEmbedding f :=
  let e : A ≃ₜ O :=
    { toFun := fun a ↦ ⟨f a, hfO a⟩
      invFun := g
      left_inv := h1
      right_inv := fun y ↦ Subtype.ext (h2 y)
      continuous_toFun := hf.subtype_mk _
      continuous_invFun := hg }
  hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The line is an open interval. -/
def lineIoo : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

theorem turn_eq_circle (t : ℝ) : Sphere.turn t = (Circle.exp (2 * Real.pi * t) : ℂ) := by
  rw [Circle.coe_exp]
  simp only [Sphere.turn, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem turn_arg {z : ℂ} (hz : ‖z‖ = 1) : Sphere.turn (Complex.arg z / (2 * Real.pi)) = z := by
  have h1 : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z :=
    mul_div_cancel₀ _ Real.two_pi_pos.ne'
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h2
  rw [turn_eq_circle, h1, Circle.coe_exp]
  exact h2

theorem arg_turn {t : ℝ} (h1 : -(1 / 2) < t) (h2 : t < 1 / 2) : Complex.arg (Sphere.turn t) = 2 * Real.pi * t := by
  have h3 : 0 < Real.pi * (t + 1 / 2) := mul_pos Real.pi_pos (by linarith)
  have h4 : 0 < Real.pi * (1 / 2 - t) := mul_pos Real.pi_pos (by linarith)
  rw [turn_eq_circle]
  exact Circle.arg_exp (by linarith) (by linarith)

/-! ## 2. Multiplying the distance to `5/16` -/

/-- Multiplication by `gain c t` takes a number of norm `t` to one whose norm has `c` times the distance
to `5/16`, if `t < 5/16`. -/
def gain (c t : ℝ) : ℝ := 1 + (1 - c) * (max 0 (5 / 16 - t) / t)

theorem gain_mul (c : ℝ) {t : ℝ} (h : t ≠ 0) : gain c t * t = t + (1 - c) * max 0 (5 / 16 - t) := by
  rw [gain, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h]

theorem gain_far (c : ℝ) {t : ℝ} (h : 5 / 16 ≤ t) : gain c t = 1 := by
  rw [gain, max_eq_left (sub_nonpos.2 h), zero_div, mul_zero, add_zero]

theorem gain_one (t : ℝ) : gain 1 t = 1 := by
  rw [gain, sub_self, zero_mul, add_zero]

theorem gap_new {c t : ℝ} (hc : 0 ≤ c) :
    max 0 (5 / 16 - (t + (1 - c) * max 0 (5 / 16 - t))) = c * max 0 (5 / 16 - t) := by
  rcases le_total (5 / 16) t with h | h
  · have h1 : max 0 (5 / 16 - t) = 0 := max_eq_left (sub_nonpos.2 h)
    rw [h1, mul_zero, add_zero, h1, mul_zero]
  · have h1 : max 0 (5 / 16 - t) = 5 / 16 - t := max_eq_right (sub_nonneg.2 h)
    have h2 : 5 / 16 - (t + (1 - c) * (5 / 16 - t)) = c * (5 / 16 - t) := by ring
    rw [h1, h2]
    exact max_eq_right (mul_nonneg hc (sub_nonneg.2 h))

theorem new_pos {c t : ℝ} (ht : 0 < t) (h : c * max 0 (5 / 16 - t) < 5 / 16) :
    0 < t + (1 - c) * max 0 (5 / 16 - t) := by
  rcases le_total (5 / 16) t with h1 | h1
  · rw [max_eq_left (sub_nonpos.2 h1), mul_zero, add_zero]
    exact ht
  · rw [max_eq_right (sub_nonneg.2 h1)] at h ⊢
    have e : t + (1 - c) * (5 / 16 - t) = 5 / 16 - c * (5 / 16 - t) := by ring
    rw [e]
    exact sub_pos.2 h

theorem gain_gain {c c' t : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (h : c * max 0 (5 / 16 - t) < 5 / 16) :
    gain c' (t + (1 - c) * max 0 (5 / 16 - t)) * gain c t = gain (c' * c) t := by
  refine mul_right_cancel₀ ht.ne' ?_
  rw [mul_assoc, gain_mul c ht.ne', gain_mul (c' * c) ht.ne', gain_mul c' (new_pos ht h).ne', gap_new hc]
  ring

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- Multiply all positive numbers `5/16 - ‖om y‖` by `c`. -/
def grow (c : ℝ) (x : S.U → ℝ) : S.U → ℝ := S.tw (fun y ↦ (gain c ‖S.om y x‖ : ℂ)) x

/-- The condition under which `grow c` has an inverse: no `om y` is zero, before and after. -/
def Fit (c : ℝ) (x : S.U → ℝ) : Prop := ∀ y, 0 < ‖S.om y x‖ ∧ c * S.wt y x < 5 / 16

theorem om_grow (c : ℝ) (x : S.U → ℝ) (y : V) :
    S.om y (S.grow c x) = (gain c ‖S.om y x‖ : ℂ) * S.om y x := S.om_tw _ x y

variable {S}

theorem Fit.norm_om {c : ℝ} {x : S.U → ℝ} (h : S.Fit c x) (y : V) :
    ‖S.om y (S.grow c x)‖ = ‖S.om y x‖ + (1 - c) * S.wt y x := by
  have h1 : gain c ‖S.om y x‖ * ‖S.om y x‖ = ‖S.om y x‖ + (1 - c) * S.wt y x := gain_mul c (h y).1.ne'
  have h2 : 0 < ‖S.om y x‖ + (1 - c) * S.wt y x := new_pos (h y).1 (h y).2
  have h3 : 0 < gain c ‖S.om y x‖ := (mul_pos_iff_of_pos_right (h y).1).1 (h2.trans_eq h1.symm)
  rw [S.om_grow, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le, h1]

theorem Fit.wt_grow {c : ℝ} {x : S.U → ℝ} (h : S.Fit c x) (hc : 0 ≤ c) (y : V) :
    S.wt y (S.grow c x) = c * S.wt y x := by
  have h1 : max 0 (5 / 16 - (‖S.om y x‖ + (1 - c) * S.wt y x)) = c * S.wt y x := gap_new hc
  rw [← h.norm_om y] at h1
  exact h1

theorem Fit.grow_grow {c : ℝ} {x : S.U → ℝ} (h : S.Fit c x) (hc : 0 ≤ c) (c' : ℝ) :
    S.grow c' (S.grow c x) = S.grow (c' * c) x := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · have k : gain c' (‖S.om y x‖ + (1 - c) * S.wt y x) * gain c ‖S.om y x‖ = gain (c' * c) ‖S.om y x‖ :=
      gain_gain (h y).1 hc (h y).2
    have e : S.om y (S.grow c' (S.grow c x)) = S.om y (S.grow (c' * c) x) := by
      rw [S.om_grow c', h.norm_om y, S.om_grow c, S.om_grow (c' * c), ← mul_assoc, ← Complex.ofReal_mul, k]
    exact (S.coord_om_eq y b _).symm.trans
      ((congrArg (fun z ↦ coord z b) e).trans (S.coord_om_eq y b _))
  · exact (S.tw_of_ne _ _ hv).trans ((S.tw_of_ne _ x hv).trans (S.tw_of_ne _ x hv).symm)

/-- `grow` moves only coordinates in `[1/5, 4/5]`. -/
theorem Fit.coord {c : ℝ} {x : S.U → ℝ} (h : S.Fit c x) (hc : 0 ≤ c) (v : S.U) : S.grow c x v = x v ∨
    (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ S.grow c x v ∧ S.grow c x v ≤ 4 / 5 := by
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · rcases le_total (5 / 16) ‖S.om y x‖ with h1 | h1
    · refine Or.inl (S.tw_of_one x ?_ b)
      rw [gain_far c h1, Complex.ofReal_one]
    · refine Or.inr ⟨S.om_near' h1 b, S.om_near' ?_ b⟩
      have h2 : S.wt y x = 5 / 16 - ‖S.om y x‖ := max_eq_right (sub_nonneg.2 h1)
      have h3 : 0 ≤ c * S.wt y x := mul_nonneg hc (S.wt_nonneg y x)
      have h4 : (1 - c) * S.wt y x = S.wt y x - c * S.wt y x := by ring
      rw [h.norm_om y, h4]
      linarith
  · exact Or.inl (S.tw_of_ne _ x hv)

variable (S)

theorem grow_one (x : S.U → ℝ) : S.grow 1 x = x := S.tw_one x fun y ↦ by
  rw [gain_one, Complex.ofReal_one]

theorem continuous_grow {A : Type*} [TopologicalSpace A] {c : A → ℝ} {g : A → S.U → ℝ}
    (hc : Continuous c) (hg : Continuous g) (h0 : ∀ a y, ‖S.om y (g a)‖ ≠ 0) :
    Continuous fun a ↦ S.grow (c a) (g a) := by
  refine S.continuous_tw (f := fun a y ↦ (gain (c a) ‖S.om y (g a)‖ : ℂ)) (fun y ↦ ?_) hg
  have h1 : Continuous fun a ↦ ‖S.om y (g a)‖ := ((S.om_continuous y).comp hg).norm
  have h2 : Continuous fun a ↦ 1 + (1 - c a) * (max 0 (5 / 16 - ‖S.om y (g a)‖) / ‖S.om y (g a)‖) :=
    continuous_const.add ((continuous_const.sub hc).mul
      ((continuous_const.max (continuous_const.sub h1)).div h1 fun a ↦ h0 a y))
  exact Complex.continuous_ofReal.comp h2

/-! ## 3. Coordinates in `[1/5, 4/5]` do not matter -/

theorem mem_Ball_of_coord {x x' : S.U → ℝ} (hx : x ∈ S.Ball) (h : ∀ v, x' v = x v ∨
    (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ x' v ∧ x' v ≤ 4 / 5) : x' ∈ S.Ball := by
  have h0 : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1 := fun v ↦ by
    rcases h v with e | ⟨-, h1, h2⟩
    · rw [e]
      exact ⟨hx.1.1 v, hx.2 v⟩
    · exact ⟨by linarith, by linarith⟩
  have h1 : ∀ v, x v = 0 → x' v = 0 := fun v hv ↦ by
    rcases h v with e | ⟨⟨h2, -⟩, -⟩
    · rw [e, hv]
    · rw [hv] at h2
      norm_num at h2
  exact ⟨⟨fun v ↦ (h0 v).1, fun v w hvw hadj ↦ (hx.1.2 v w hvw hadj).imp (h1 v) (h1 w)⟩, fun v ↦ (h0 v).2⟩

section Mirrors

variable [Nonempty V]

theorem mir_zero_of_coord {x x' : S.U → ℝ} (hx : x ∈ S.Ball) (hx' : x' ∈ S.Ball) (h : ∀ v, x' v = x v ∨
    (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ x' v ∧ x' v ≤ 4 / 5) {r : HalfCube.Cell S.U}
    (e : S.mir r x = 0) : S.mir r x' = 0 := by
  have h1 : ‖x‖ = 1 := ((HalfCube.mir_eq_zero_iff (S.norm_le_one hx) r).1 e).1
  have h2 : 9 / 10 ≤ ‖x‖ := by
    rw [h1]
    norm_num
  exact (HalfCube.mir_congr hx.1.1 hx'.1.1 h2 h r).trans e

theorem mir_zero_iff_of_coord {x x' : S.U → ℝ} (hx : x ∈ S.Ball) (hx' : x' ∈ S.Ball) (h : ∀ v, x' v = x v ∨
    (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ x' v ∧ x' v ≤ 4 / 5) (r : HalfCube.Cell S.U) :
    S.mir r x' = 0 ↔ S.mir r x = 0 :=
  ⟨S.mir_zero_of_coord hx' hx fun v ↦ (h v).imp Eq.symm And.symm, S.mir_zero_of_coord hx hx' h⟩

end Mirrors

/-! ## 4. The level -/

section Level

/-- The largest of the numbers `max 0 (5/16 - ‖om y‖)`. -/
def level (x : S.U → ℝ) : ℝ := ⨆ y, S.wt y x

variable {S}

theorem Fit.level_grow {c : ℝ} {x : S.U → ℝ} (h : S.Fit c x) (hc : 0 ≤ c) :
    S.level (S.grow c x) = c * S.level x := by
  have h1 : S.level (S.grow c x) = ⨆ y, c * S.wt y x := iSup_congr fun y ↦ h.wt_grow hc y
  exact h1.trans (Real.mul_iSup_of_nonneg hc _).symm

variable (S) [Fintype V]

theorem wt_le_level (x : S.U → ℝ) (y : V) : S.wt y x ≤ S.level x :=
  le_ciSup (f := fun z ↦ S.wt z x) (Set.finite_range _).bddAbove y

variable {S}

/-- Near `Theta` the factor may be anything that keeps the level small. -/
theorem fit_of_level {c : ℝ} {x : S.U → ℝ} (hc : 0 ≤ c) (h1 : S.level x < 5 / 16)
    (h2 : c * S.level x < 5 / 16) : S.Fit c x := fun y ↦ by
  have h3 : 5 / 16 - ‖S.om y x‖ ≤ S.wt y x := le_max_right _ _
  have h4 := S.wt_le_level x y
  exact ⟨by linarith, (mul_le_mul_of_nonneg_left h4 hc).trans_lt h2⟩

variable (S)

/-- The points of the ball that are near `Theta`. -/
def NearTheta : Set S.Ball := {z | 0 < S.level z.1 ∧ S.level z.1 < 1 / 8}

theorem fit_NearTheta (z : S.NearTheta) : S.Fit (16 * S.level z.1.1)⁻¹ z.1.1 := by
  have h1 : 0 < 16 * S.level z.1.1 := mul_pos (by norm_num) z.2.1
  refine fit_of_level (inv_nonneg.2 h1.le) (z.2.2.trans (by norm_num)) ?_
  have h2 : (16 * S.level z.1.1)⁻¹ * S.level z.1.1 = 1 / 16 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ z.2.1.ne', mul_one, one_div]
  rw [h2]
  norm_num

end Level

section Flow

variable [Fintype V]

/-! ## 5. A product neighbourhood of `W` in `Theta` -/

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The map from `W × ℝ` to `Theta`: follow the flow, for a time between `-1/2` and `1/2`. -/
def thickW (p : S.W γ l × ℝ) : S.Theta := S.flowT ((lineIoo p.2 : ℝ) / 2) ⟨p.1.1, p.1.2.1⟩

theorem phase_thickW (p : S.W γ l × ℝ) : S.phase γ l (S.thickW γ l p) = turn ((lineIoo p.2 : ℝ) / 2) := by
  have h : S.phase γ l ⟨p.1.1, p.1.2.1⟩ = 1 := (S.mem_W_iff_phase γ l ⟨p.1.1, p.1.2.1⟩).1 p.1.2
  exact (S.phase_flowT γ l _ _).trans (by rw [h, mul_one])

theorem arg_phase_thickW (p : S.W γ l × ℝ) :
    Complex.arg (S.phase γ l (S.thickW γ l p)) = Real.pi * lineIoo p.2 := by
  have h1 := (lineIoo p.2).2.1
  have h2 := (lineIoo p.2).2.2
  have h3 := arg_turn (t := (lineIoo p.2 : ℝ) / 2) (by linarith) (by linarith)
  rw [S.phase_thickW γ l p, h3]
  ring

/-- The part of `Theta` that does not lie over `-1`. -/
def Slit : Set S.Theta := {x | S.phase γ l x ∈ Complex.slitPlane}

theorem thickW_mem (p : S.W γ l × ℝ) : S.thickW γ l p ∈ S.Slit γ l := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun e ↦ ?_, norm_pos_iff.1 (one_pos.trans_eq (S.norm_phase γ l _).symm)⟩
  rw [S.arg_phase_thickW γ l p] at e
  have h : Real.pi * (lineIoo p.2 : ℝ) < Real.pi * 1 :=
    mul_lt_mul_of_pos_left (lineIoo p.2).2.2 Real.pi_pos
  rw [e, mul_one] at h
  exact lt_irrefl _ h

theorem arg_mem_line (x : S.Slit γ l) : Complex.arg (S.phase γ l x.1) / Real.pi ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rw [lt_div_iff₀ Real.pi_pos, neg_one_mul]
    exact Complex.neg_pi_lt_arg _
  · rw [div_lt_one Real.pi_pos]
    exact lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 x.2).1

/-- Follow the flow back to `W`. -/
theorem flow_back_mem (x : S.Theta) :
    (S.flowT (-(Complex.arg (S.phase γ l x) / (2 * Real.pi))) x).1 ∈ S.W γ l := by
  refine (S.mem_W_iff_phase γ l _).2 ?_
  have h : turn (-(Complex.arg (S.phase γ l x) / (2 * Real.pi))) *
      turn (Complex.arg (S.phase γ l x) / (2 * Real.pi)) = 1 := by
    rw [← turn_add, neg_add_cancel, turn_zero]
  rw [turn_arg (S.norm_phase γ l x)] at h
  exact (S.phase_flowT γ l _ x).trans h

theorem flowT_flowT (s t : ℝ) (x : S.Theta) (h : s + t = 0) : S.flowT s (S.flowT t x) = x := by
  refine (S.actsOn_flow.add s t x (mem_univ x)).trans ?_
  rw [h]
  exact S.actsOn_flow.zero x (mem_univ x)

/-- From the part of `Theta` that does not lie over `-1` to `W × ℝ`: follow the flow back to `W`, and
remember the time. -/
def unthick (x : S.Slit γ l) : S.W γ l × ℝ :=
  (⟨(S.flowT (-(Complex.arg (S.phase γ l x.1) / (2 * Real.pi))) x.1).1, S.flow_back_mem γ l x.1⟩,
    lineIoo.symm ⟨Complex.arg (S.phase γ l x.1) / Real.pi, S.arg_mem_line γ l x⟩)

/-- **`W × ℝ` is an open piece of `Theta`.** -/
theorem isOpenEmbedding_thickW : IsOpenEmbedding (S.thickW γ l) := by
  have hO : IsOpen (S.Slit γ l) := Complex.isOpen_slitPlane.preimage (S.continuous_phase γ l)
  have hF : Continuous fun q : ℝ × S.Theta ↦ S.flowT q.1 q.2 := by
    have h := S.actsOn_flow.cont
    rwa [univ_prod_univ, continuousOn_univ] at h
  have harg : Continuous fun x : S.Slit γ l ↦ Complex.arg (S.phase γ l x.1) :=
    Complex.continuousOn_arg.comp_continuous ((S.continuous_phase γ l).comp continuous_subtypeVal)
      fun x ↦ x.2
  -- the map is continuous
  have c1 : Continuous fun p : S.W γ l × ℝ ↦ (lineIoo p.2 : ℝ) / 2 :=
    (continuous_subtypeVal.comp (lineIoo.continuous.comp continuous_snd)).div_const 2
  have c2 : Continuous fun p : S.W γ l × ℝ ↦ (⟨p.1.1, p.1.2.1⟩ : S.Theta) :=
    (continuous_subtypeVal.comp continuous_fst).subtype_mk _
  have c3 := hF.comp (c1.prodMk c2)
  have c4 : Continuous (S.thickW γ l) := c3
  -- the inverse is continuous
  have d1 : Continuous fun x : S.Slit γ l ↦ -(Complex.arg (S.phase γ l x.1) / (2 * Real.pi)) :=
    (harg.div_const _).neg
  have d2 := hF.comp (d1.prodMk continuous_subtypeVal)
  have d3 : Continuous fun x : S.Slit γ l ↦
      S.flowT (-(Complex.arg (S.phase γ l x.1) / (2 * Real.pi))) x.1 := d2
  have d4 : Continuous fun x : S.Slit γ l ↦
      (⟨(S.flowT (-(Complex.arg (S.phase γ l x.1) / (2 * Real.pi))) x.1).1,
        S.flow_back_mem γ l x.1⟩ : S.W γ l) := (continuous_subtypeVal.comp d3).subtype_mk _
  have d5 : Continuous fun x : S.Slit γ l ↦
      (⟨Complex.arg (S.phase γ l x.1) / Real.pi, S.arg_mem_line γ l x⟩ : Ioo (-1 : ℝ) 1) :=
    (harg.div_const _).subtype_mk _
  have d6 := d4.prodMk (lineIoo.symm.continuous.comp d5)
  have d7 : Continuous (S.unthick γ l) := d6
  refine isOpenEmbedding_of_inverse hO c4 (S.thickW_mem γ l) (S.unthick γ l) d7 (fun p ↦ ?_) fun x ↦ ?_
  · have h := S.arg_phase_thickW γ l p
    refine Prod.ext (Subtype.ext ?_) ?_
    · have h1 : -(Complex.arg (S.phase γ l (S.thickW γ l p)) / (2 * Real.pi)) + (lineIoo p.2 : ℝ) / 2 = 0 := by
        rw [h, mul_comm 2 Real.pi, mul_div_mul_left _ _ Real.pi_ne_zero, neg_add_cancel]
      have h2 := congrArg Subtype.val (S.flowT_flowT _ _ ⟨p.1.1, p.1.2.1⟩ h1)
      exact h2
    · have h1 : Complex.arg (S.phase γ l (S.thickW γ l p)) / Real.pi = (lineIoo p.2 : ℝ) := by
        rw [h, mul_div_cancel_left₀ _ Real.pi_ne_zero]
      have h2 : (⟨_, S.arg_mem_line γ l ⟨S.thickW γ l p, S.thickW_mem γ l p⟩⟩ : Ioo (-1 : ℝ) 1) =
          lineIoo p.2 := Subtype.ext h1
      exact (congrArg lineIoo.symm h2).trans (lineIoo.symm_apply_apply p.2)
  · have h1 : Complex.arg (S.phase γ l x.1) / Real.pi / 2 +
        -(Complex.arg (S.phase γ l x.1) / (2 * Real.pi)) = 0 := by
      rw [div_div, mul_comm Real.pi 2, add_neg_cancel]
    have h2 : lineIoo (lineIoo.symm ⟨_, S.arg_mem_line γ l x⟩) = ⟨_, S.arg_mem_line γ l x⟩ :=
      lineIoo.apply_symm_apply _
    have h3 : S.flowT (((lineIoo (lineIoo.symm ⟨_, S.arg_mem_line γ l x⟩) : Ioo (-1 : ℝ) 1) : ℝ) / 2)
        (S.flowT (-(Complex.arg (S.phase γ l x.1) / (2 * Real.pi))) x.1) = x.1 := by
      rw [h2]
      exact S.flowT_flowT _ _ x.1 h1
    exact h3

end Flow

section Ball

variable [Fintype V] [Nonempty V]

theorem exists_wt_eq_level (x : S.U → ℝ) : ∃ y, S.wt y x = S.level x :=
  exists_eq_ciSup_of_finite (f := fun y ↦ S.wt y x)

theorem continuous_level : Continuous S.level := by
  have e : S.level = fun x ↦ (Finset.univ : Finset V).sup' Finset.univ_nonempty fun y ↦ S.wt y x :=
    funext fun x ↦ (Finset.sup'_univ_eq_ciSup fun y ↦ S.wt y x).symm
  rw [e]
  exact Continuous.finset_sup'_apply _ fun y _ ↦ S.continuous_wt y

/-- **`Theta` is a level set.** -/
theorem mem_Theta_iff_level {x : S.U → ℝ} (hx : x ∈ S.Ball) : x ∈ S.Theta ↔ S.level x = 1 / 16 := by
  constructor
  · rintro ⟨-, h1, y, hy⟩
    refine le_antisymm (ciSup_le fun z ↦ max_le (by norm_num) (by linarith [h1 z])) ?_
    have h2 : 5 / 16 - ‖S.om y x‖ ≤ S.wt y x := le_max_right _ _
    rw [hy] at h2
    have h3 := S.wt_le_level x y
    linarith
  · intro h
    refine ⟨hx, fun y ↦ ?_, ?_⟩
    · have h1 : 5 / 16 - ‖S.om y x‖ ≤ S.wt y x := le_max_right _ _
      have h2 := S.wt_le_level x y
      linarith
    · obtain ⟨y, hy⟩ := S.exists_wt_eq_level x
      refine ⟨y, ?_⟩
      rcases max_choice 0 (5 / 16 - ‖S.om y x‖) with e | e
      · have e' : S.wt y x = 0 := e
        exfalso
        linarith
      · have e' : S.wt y x = 5 / 16 - ‖S.om y x‖ := e
        linarith

/-! ## 6. A product neighbourhood of `Theta` in the ball -/

/-- The factor that belongs to a point of the line. -/
def gainAt (t : ℝ) : ℝ := 1 + lineIoo t

theorem gainAt_pos (t : ℝ) : 0 < gainAt t := by
  have h := (lineIoo t).2.1
  unfold gainAt
  linarith

theorem gainAt_lt (t : ℝ) : gainAt t < 2 := by
  have h := (lineIoo t).2.2
  unfold gainAt
  linarith

theorem fit_Theta (x : S.Theta) (t : ℝ) : S.Fit (gainAt t) x.1 := by
  have h : S.level x.1 = 1 / 16 := (S.mem_Theta_iff_level x.2.1).1 x.2
  have h1 := gainAt_lt t
  refine fit_of_level (gainAt_pos t).le ?_ ?_
  · rw [h]
    norm_num
  · rw [h]
    linarith

theorem isOpen_NearTheta : IsOpen S.NearTheta :=
  (isOpen_lt continuous_const (S.continuous_level.comp continuous_subtypeVal)).inter
    (isOpen_lt (S.continuous_level.comp continuous_subtypeVal) continuous_const)

/-- The map from `Theta × ℝ` to the ball. -/
def thickTheta (p : S.Theta × ℝ) : S.Ball :=
  ⟨S.grow (gainAt p.2) p.1.1, S.mem_Ball_of_coord p.1.2.1 ((S.fit_Theta p.1 p.2).coord (gainAt_pos p.2).le)⟩

theorem level_thickTheta (p : S.Theta × ℝ) : 16 * S.level (S.thickTheta p).1 = gainAt p.2 := by
  have h : S.level (S.thickTheta p).1 = gainAt p.2 * S.level p.1.1 :=
    (S.fit_Theta p.1 p.2).level_grow (gainAt_pos p.2).le
  rw [h, (S.mem_Theta_iff_level p.1.2.1).1 p.1.2]
  ring

theorem thickTheta_mem (p : S.Theta × ℝ) : S.thickTheta p ∈ S.NearTheta := by
  have h := S.level_thickTheta p
  have h1 := gainAt_pos p.2
  have h2 := gainAt_lt p.2
  exact ⟨by linarith, by linarith⟩

/-- The point of `Theta` below a point near `Theta`. -/
def ground (z : S.NearTheta) : S.Theta :=
  ⟨S.grow (16 * S.level z.1.1)⁻¹ z.1.1, by
    have h1 : 0 ≤ (16 * S.level z.1.1)⁻¹ := inv_nonneg.2 (mul_pos (by norm_num) z.2.1).le
    refine (S.mem_Theta_iff_level (S.mem_Ball_of_coord z.1.2 ((S.fit_NearTheta z).coord h1))).2 ?_
    rw [(S.fit_NearTheta z).level_grow h1, mul_inv, mul_assoc, inv_mul_cancel₀ z.2.1.ne', mul_one, one_div]⟩

/-- **`Theta × ℝ` is an open piece of the ball.** -/
theorem isOpenEmbedding_thickTheta : IsOpenEmbedding S.thickTheta := by
  have hpos : ∀ z : S.NearTheta, 0 < 16 * S.level z.1.1 := fun z ↦ mul_pos (by norm_num) z.2.1
  have hline : ∀ z : S.NearTheta, 16 * S.level z.1.1 - 1 ∈ Ioo (-1 : ℝ) 1 := fun z ↦
    ⟨by linarith [hpos z], by linarith [z.2.2]⟩
  have hlev : Continuous fun z : S.NearTheta ↦ 16 * S.level z.1.1 :=
    continuous_const.mul (S.continuous_level.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  refine isOpenEmbedding_of_inverse S.isOpen_NearTheta ?_ S.thickTheta_mem
    (fun z ↦ (S.ground z, lineIoo.symm ⟨16 * S.level z.1.1 - 1, hline z⟩)) ?_ (fun p ↦ ?_) fun z ↦ ?_
  · refine Continuous.subtype_mk (S.continuous_grow (c := fun p : S.Theta × ℝ ↦ gainAt p.2)
      (g := fun p ↦ p.1.1) ?_ (continuous_subtypeVal.comp continuous_fst)
      fun p y ↦ (S.norm_om_pos y p.1).ne') _
    exact continuous_const.add (continuous_subtypeVal.comp (lineIoo.continuous.comp continuous_snd))
  · refine Continuous.prodMk (Continuous.subtype_mk (S.continuous_grow (hlev.inv₀ fun z ↦ (hpos z).ne')
      (continuous_subtypeVal.comp continuous_subtypeVal) fun z y ↦ (S.fit_NearTheta z y).1.ne') _) ?_
    exact lineIoo.symm.continuous.comp ((hlev.sub continuous_const).subtype_mk _)
  · have h := S.level_thickTheta p
    refine Prod.ext (Subtype.ext ?_) ?_
    · change S.grow (16 * S.level (S.thickTheta p).1)⁻¹ (S.grow (gainAt p.2) p.1.1) = p.1.1
      rw [h, (S.fit_Theta p.1 p.2).grow_grow (gainAt_pos p.2).le, inv_mul_cancel₀ (gainAt_pos p.2).ne',
        S.grow_one]
    · have h1 : 16 * S.level (S.thickTheta p).1 - 1 = (lineIoo p.2 : ℝ) := by
        rw [h, gainAt, add_sub_cancel_left]
      have h2 : (⟨_, hline ⟨S.thickTheta p, S.thickTheta_mem p⟩⟩ : Ioo (-1 : ℝ) 1) = lineIoo p.2 :=
        Subtype.ext h1
      exact (congrArg lineIoo.symm h2).trans (lineIoo.symm_apply_apply p.2)
  · refine Subtype.ext ?_
    have h : gainAt (lineIoo.symm ⟨16 * S.level z.1.1 - 1, hline z⟩) = 16 * S.level z.1.1 := by
      rw [gainAt, Homeomorph.apply_symm_apply]
      exact add_sub_cancel _ _
    change S.grow (gainAt (lineIoo.symm ⟨16 * S.level z.1.1 - 1, hline z⟩))
      (S.grow (16 * S.level z.1.1)⁻¹ z.1.1) = z.1.1
    rw [h, (S.fit_NearTheta z).grow_grow (inv_nonneg.2 (hpos z).le), mul_inv_cancel₀ (hpos z).ne', S.grow_one]

theorem mir_thickTheta (p : S.Theta × ℝ) (r : HalfCube.Cell S.U) :
    S.mir r (S.thickTheta p).1 = 0 ↔ S.mir r p.1.1 = 0 :=
  S.mir_zero_iff_of_coord p.1.2.1 (S.thickTheta p).2 ((S.fit_Theta p.1 p.2).coord (gainAt_pos p.2).le) r

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

theorem mir_thickW (p : S.W γ l × ℝ) (r : HalfCube.Cell S.U) :
    S.mir r (S.thickW γ l p).1 = 0 ↔ S.mir r p.1.1 = 0 :=
  S.mir_zero_iff_of_coord p.1.2.1.1 (S.thickW γ l p).2.1 (S.flow_coord ((lineIoo p.2 : ℝ) / 2) p.1.1) r

/-! ## 7. Both together -/

/-- **`W × ℝ × ℝ` is an open piece of the ball**, with the same mirrors. -/
theorem exists_thick : ∃ w : S.W γ l × (ℝ × ℝ) → S.Ball, IsOpenEmbedding w ∧
    ∀ q (r : HalfCube.Cell S.U), S.mir r (w q).1 = 0 ↔ S.mir r q.1.1 = 0 := by
  refine ⟨fun q ↦ S.thickTheta (S.thickW γ l (q.1, q.2.1), q.2.2), ?_, fun q r ↦ ?_⟩
  · have e1 : IsOpenEmbedding (Prod.map (S.thickW γ l) (id : ℝ → ℝ)) :=
      (S.isOpenEmbedding_thickW γ l).prodMap IsOpenEmbedding.id
    have e2 := e1.comp (Homeomorph.prodAssoc (S.W γ l) ℝ ℝ).symm.isOpenEmbedding
    have e3 : IsOpenEmbedding fun q : S.W γ l × (ℝ × ℝ) ↦ (S.thickW γ l (q.1, q.2.1), q.2.2) := e2
    have e4 := S.isOpenEmbedding_thickTheta.comp e3
    exact e4
  · exact (S.mir_thickTheta _ r).trans (S.mir_thickW γ l _ r)

end Ball

end Sphere

end

end AsphericalHopfQuestion.Aspherical
