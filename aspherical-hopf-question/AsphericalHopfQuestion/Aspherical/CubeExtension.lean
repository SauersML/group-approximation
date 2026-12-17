/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.AllDegrees

/-!
# Extending a map from the boundary of a cube to the cube

Let `X` be simply connected, with vanishing homotopy groups in degree at least two.  Then every
continuous map from the unit sphere of `ι → ℝ`, for the maximum norm, to `X` extends to the closed
ball: `HigherHomotopyTrivial.exists_extension_sphere`.

This is not the definition of the homotopy groups.  There the boundary of a cube goes to one point;
here a map of a whole sphere is given.  The proof turns the sphere.  Choose a direction `i`.  The
homotopy `turn i t`, for `t` from `0` to `1`, starts with the identity, and at the end the whole
sphere without the open top face `z i = 1` lies at the lowest point `pole i`.  So after the turn the
map is given by a map of the top face that sends the boundary to one point.  This map is
null-homotopic, and the null-homotopy extends the turned map to the ball
(`SphereExtension.exists_extension`).  Then undo the turn on the outer half of the ball
(`SphereExtension.exists_radial`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace SphereExtension

/-! ## The maximum norm -/

section Norm

variable {ι : Type*} [Fintype ι] {z : ι → ℝ}

theorem abs_le_one (hz : ‖z‖ ≤ 1) (k : ι) : |z k| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm z k).trans hz

theorem norm_le_one (h : ∀ k, |z k| ≤ 1) : ‖z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (Real.norm_eq_abs (z k)).le.trans (h k)

theorem one_le_norm {k : ι} (h : |z k| = 1) : 1 ≤ ‖z‖ := by
  have h1 := norm_le_pi_norm z k
  rw [Real.norm_eq_abs, h] at h1
  exact h1

theorem exists_abs_eq_one (hz : ‖z‖ = 1) : ∃ k, |z k| = 1 := by
  by_contra hne
  have h1 : ∀ k, ‖z k‖ < 1 := fun k ↦ by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne (abs_le_one hz.le k) fun h ↦ hne ⟨k, h⟩
  exact ((pi_norm_lt_iff one_pos).2 h1).ne hz

end Norm

/-! ## Turning the sphere towards its lowest point -/

section Tilt

variable {ι : Type*} [DecidableEq ι]

/-- The lowest point in the direction `i`. -/
def south (i : ι) (k : ι) : ℝ := if k = i then -1 else 0

theorem south_same (i : ι) : south i i = -1 := if_pos rfl

theorem south_of_ne {i k : ι} (h : k ≠ i) : south i k = 0 := if_neg h

/-- Move `p` on a straight line towards the lowest point. -/
def tilt (i : ι) (a : ℝ) (p : ι → ℝ) : ι → ℝ := (1 - a) • p + a • south i

theorem tilt_zero (i : ι) (p : ι → ℝ) : tilt i 0 p = p := by
  rw [tilt, sub_zero, one_smul, zero_smul, add_zero]

theorem tilt_one (i : ι) (p : ι → ℝ) : tilt i 1 p = south i := by
  rw [tilt, sub_self, zero_smul, one_smul, zero_add]

end Tilt

section Turn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {p : ι → ℝ}

/-- The norm of the coordinates other than `i`. -/
def side (i : ι) (p : ι → ℝ) : ℝ := ‖fun j : {j // j ≠ i} ↦ p j‖

/-- How far a point is moved at the end.  On the sphere this is `1` outside of the open top face,
and it is `0` at the centre of the top face, the only point that cannot be moved. -/
def reach (i : ι) (p : ι → ℝ) : ℝ := max (-p i) (side i p)

/-- The homotopy of the sphere. -/
def turn (i : ι) (t : ℝ) (p : ι → ℝ) : ι → ℝ :=
  ‖tilt i (t * reach i p) p‖⁻¹ • tilt i (t * reach i p) p

/-- The lowest point, on the sphere. -/
def pole (i : ι) : ι → ℝ := ‖south i‖⁻¹ • south i

theorem abs_le_side {j : ι} (h : j ≠ i) (p : ι → ℝ) : |p j| ≤ side i p := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j : {j // j ≠ i} ↦ p j) ⟨j, h⟩

theorem side_nonneg (i : ι) (p : ι → ℝ) : 0 ≤ side i p := norm_nonneg _

theorem reach_nonneg (i : ι) (p : ι → ℝ) : 0 ≤ reach i p :=
  (side_nonneg i p).trans (le_max_right (-p i) (side i p))

theorem reach_le_one (hp : ‖p‖ ≤ 1) : reach i p ≤ 1 := by
  have h : ‖fun j : {j // j ≠ i} ↦ p j‖ ≤ 1 := norm_le_one fun j ↦ abs_le_one hp j.1
  exact max_le ((neg_le_abs (p i)).trans (abs_le_one hp i)) h

theorem reach_eq_one_of_side {j : ι} (h : j ≠ i) (hp : ‖p‖ ≤ 1) (hj : |p j| = 1) :
    reach i p = 1 :=
  le_antisymm (reach_le_one hp)
    ((hj.symm.le.trans (abs_le_side h p)).trans (le_max_right (-p i) (side i p)))

theorem reach_eq_one_of_neg (hp : ‖p‖ ≤ 1) (hi : p i = -1) : reach i p = 1 := by
  have h : 1 ≤ -p i := by linarith
  exact le_antisymm (reach_le_one hp) (h.trans (le_max_left (-p i) (side i p)))

theorem continuous_reach (i : ι) : Continuous (reach i) := by
  have h1 : Continuous fun p : ι → ℝ ↦ -p i := (continuous_apply i).neg
  have h2 : Continuous fun (p : ι → ℝ) (j : {j // j ≠ i}) ↦ p j :=
    continuous_pi fun j ↦ continuous_apply j.1
  exact h1.max h2.norm

/-- On the way the point `0` is never met. -/
theorem tilt_ne_zero {a : ℝ} (ha : 0 ≤ a) (har : a ≤ reach i p) (hp : ‖p‖ = 1) :
    tilt i a p ≠ 0 := by
  intro h
  have h1 : ∀ k, (1 - a) * p k + a * south i k = 0 := fun k ↦ congrFun h k
  have hi : (1 - a) * p i - a = 0 := by
    have h2 := h1 i
    rw [south_same] at h2
    linarith
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne (har.trans (reach_le_one hp.le)) fun h2 ↦ ?_
    rw [h2] at hi
    norm_num at hi
  have hpos : 0 < 1 - a := sub_pos.2 ha1
  have hk : ∀ k, k ≠ i → p k = 0 := by
    intro k hki
    have h2 := h1 k
    rw [south_of_ne hki, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
  have hside : side i p = 0 := by
    have h2 : (fun j : {j // j ≠ i} ↦ p j) = 0 := funext fun j ↦ hk j.1 j.2
    exact norm_eq_zero.2 h2
  have hpi : 0 ≤ p i := by
    by_contra hn
    have h2 := mul_neg_of_pos_of_neg hpos (not_le.1 hn)
    linarith
  have hr : reach i p = 0 := by
    have h2 : max (-p i) (side i p) = 0 := by
      rw [hside]
      exact max_eq_right (neg_nonpos.2 hpi)
    exact h2
  have ha0 : a = 0 := le_antisymm (har.trans hr.le) ha
  have hp0 : p = 0 := by
    funext k
    by_cases hki : k = i
    · rw [ha0] at hi
      have h2 : p i = 0 := by linarith
      rw [hki]
      exact h2
    · exact hk k hki
  rw [hp0, norm_zero] at hp
  exact zero_ne_one hp

theorem tilt_reach_ne_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : ‖p‖ = 1) :
    tilt i (t * reach i p) p ≠ 0 :=
  tilt_ne_zero (mul_nonneg h0 (reach_nonneg i p)) (mul_le_of_le_one_left (reach_nonneg i p) h1) hp

theorem norm_turn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : ‖p‖ = 1) : ‖turn i t p‖ = 1 := by
  rw [turn, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (tilt_reach_ne_zero (i := i) h0 h1 hp))]

theorem turn_zero (hp : ‖p‖ = 1) : turn i 0 p = p := by
  rw [turn, zero_mul, tilt_zero, hp, inv_one, one_smul]

theorem turn_one (h : reach i p = 1) : turn i 1 p = pole i := by
  rw [turn, h, mul_one, tilt_one, pole]

variable (ι) in
/-- The times from `0` to `1` and the points of the sphere. -/
def turnDomain : Set (ℝ × (ι → ℝ)) := {q | (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ ‖q.2‖ = 1}

theorem continuousOn_turn (i : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ turn i q.1 q.2) (turnDomain ι) := by
  have ha : Continuous fun q : ℝ × (ι → ℝ) ↦ q.1 * reach i q.2 :=
    continuous_fst.mul ((continuous_reach i).comp continuous_snd)
  have hc : Continuous fun q : ℝ × (ι → ℝ) ↦ tilt i (q.1 * reach i q.2) q.2 :=
    ((continuous_const.sub ha).smul continuous_snd).add (ha.smul continuous_const)
  exact (hc.norm.continuousOn.inv₀ fun q (hq : q ∈ turnDomain ι) ↦
    norm_ne_zero_iff.2 (tilt_reach_ne_zero hq.1.1 hq.1.2 hq.2)).smul hc.continuousOn

/-! ## Undoing the turn on the outer half of the ball -/

-- from here on only the lemmas above are used, never the formula
attribute [local irreducible] turn

variable (ι) in
/-- The outer half of the ball. -/
def outerHalf : Set (ι → ℝ) := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

omit [DecidableEq ι] in
theorem norm_ne_zero_of_outer {z : ι → ℝ} (hz : z ∈ outerHalf ι) : ‖z‖ ≠ 0 :=
  (lt_of_lt_of_le one_half_pos hz.1).ne'

omit [DecidableEq ι] in
theorem mem_turnDomain_of_outer {z : ι → ℝ} (hz : z ∈ outerHalf ι) :
    (2 - 2 * ‖z‖, ‖z‖⁻¹ • z) ∈ turnDomain ι := by
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_of_outer hz
  have h1 : 1 / 2 ≤ ‖z‖ := hz.1
  have h2 : ‖z‖ ≤ 1 := hz.2
  have h3 : 0 ≤ 2 - 2 * ‖z‖ := by linarith
  have h4 : 2 - 2 * ‖z‖ ≤ 1 := by linarith
  have h5 : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  exact ⟨⟨h3, h4⟩, h5⟩

theorem continuousOn_turn_outer (i : ι) :
    ContinuousOn (fun z : ι → ℝ ↦ turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) (outerHalf ι) := by
  have k1 : Continuous fun z : ι → ℝ ↦ 2 - 2 * ‖z‖ :=
    continuous_const.sub (continuous_const.mul continuous_norm)
  have k2 : ContinuousOn (fun z : ι → ℝ ↦ ‖z‖) (outerHalf ι) := continuous_norm.continuousOn
  have k3 : ContinuousOn (fun z : ι → ℝ ↦ ‖z‖⁻¹ • z) (outerHalf ι) :=
    (k2.inv₀ fun _ hz ↦ norm_ne_zero_of_outer hz).smul continuousOn_id
  have k4 : ContinuousOn (fun z : ι → ℝ ↦ (2 - 2 * ‖z‖, ‖z‖⁻¹ • z)) (outerHalf ι) :=
    k1.continuousOn.prodMk k3
  have k5 : MapsTo (fun z : ι → ℝ ↦ (2 - 2 * ‖z‖, ‖z‖⁻¹ • z)) (outerHalf ι) (turnDomain ι) :=
    fun _ hz ↦ mem_turnDomain_of_outer hz
  have k6 := (continuousOn_turn i).comp k4 k5
  exact k6

theorem mapsTo_turn_outer (i : ι) :
    MapsTo (fun z : ι → ℝ ↦ turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) (outerHalf ι) (sphere 0 1) := by
  intro z hz
  have h1 := mem_turnDomain_of_outer hz
  have h2 : 0 ≤ 2 - 2 * ‖z‖ := h1.1.1
  have h3 : 2 - 2 * ‖z‖ ≤ 1 := h1.1.2
  have h4 : ‖‖z‖⁻¹ • z‖ = 1 := h1.2
  have h5 : ‖turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)‖ = 1 := norm_turn h2 h3 h4
  exact mem_sphere_zero_iff_norm.2 h5

/-- The map `g₀` on the inner half of the ball, and the turn undone on the outer half. -/
def radial (i : ι) (f g₀ : (ι → ℝ) → X) (z : ι → ℝ) : X :=
  if ‖z‖ ≤ 1 / 2 then g₀ ((2 : ℝ) • z) else f (turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z))

omit [TopologicalSpace X] in
theorem radial_of_le {f g₀ : (ι → ℝ) → X} {z : ι → ℝ} (hz : ‖z‖ ≤ 1 / 2) :
    radial i f g₀ z = g₀ ((2 : ℝ) • z) := if_pos hz

omit [TopologicalSpace X] in
theorem radial_of_ge {f g₀ : (ι → ℝ) → X} (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) {z : ι → ℝ}
    (hz : 1 / 2 ≤ ‖z‖) : radial i f g₀ z = f (turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) := by
  rcases hz.eq_or_lt with hz' | hz'
  · have h1 : ‖z‖⁻¹ = 2 := by
      rw [← hz']
      norm_num
    have h2 : 2 - 2 * ‖z‖ = 1 := by
      rw [← hz']
      norm_num
    have h3 : ‖(2 : ℝ) • z‖ = 1 := by
      rw [norm_smul, ← hz', Real.norm_eq_abs, abs_two]
      norm_num
    rw [radial_of_le hz'.symm.le, h1, h2]
    exact h _ h3
  · exact if_neg (not_le.2 hz')

theorem continuousOn_radial_outer {f g₀ : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1))
    (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) : ContinuousOn (radial i f g₀) (outerHalf ι) := by
  have h1 := hf.comp (continuousOn_turn_outer i) (mapsTo_turn_outer i)
  exact h1.congr fun _ hz ↦ radial_of_ge h hz.1

theorem continuousOn_radial_inner {f g₀ : (ι → ℝ) → X} (hg₀ : Continuous g₀) :
    ContinuousOn (radial i f g₀) {z : ι → ℝ | ‖z‖ ≤ 1 / 2} := by
  have h1 : Continuous fun z : ι → ℝ ↦ g₀ ((2 : ℝ) • z) :=
    hg₀.comp (continuous_const_smul (2 : ℝ))
  exact h1.continuousOn.congr fun _ hz ↦ radial_of_le hz

/-- If the turned map extends to the ball, then so does the map. -/
theorem exists_radial {f g₀ : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1))
    (hg₀ : Continuous g₀) (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  have hA1 : IsClosed {z : ι → ℝ | ‖z‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
  have hA2 : IsClosed (outerHalf ι) := by
    have k1 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have k2 : IsClosed {z : ι → ℝ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    exact k1.inter k2
  have hc1 : ContinuousOn (radial i f g₀) {z : ι → ℝ | ‖z‖ ≤ 1 / 2} :=
    continuousOn_radial_inner hg₀
  have hc2 : ContinuousOn (radial i f g₀) (outerHalf ι) := continuousOn_radial_outer hf h
  refine ⟨radial i f g₀, (hc1.union_of_isClosed hc2 hA1 hA2).mono ?_, ?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hz'⟩
  · intro z hz
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h0 : 1 / 2 ≤ ‖z‖ := by linarith
    have h1 : 2 - 2 * ‖z‖ = 0 := by linarith
    have h2 : ‖z‖⁻¹ • z = z := by rw [hz', inv_one, one_smul]
    rw [radial_of_ge h h0, h1, h2, turn_zero hz']

/-! ## The top face -/

/-- The point of the top face with given other coordinates. -/
def face (i : ι) (y : {j // j ≠ i} → I) (k : ι) : ℝ :=
  if hk : k = i then 1 else 2 * (y ⟨k, hk⟩ : ℝ) - 1

omit [Fintype ι] in
theorem face_of_eq {k : ι} (hk : k = i) (y : {j // j ≠ i} → I) : face i y k = 1 := dif_pos hk

omit [Fintype ι] in
theorem face_of_ne {k : ι} (hk : k ≠ i) (y : {j // j ≠ i} → I) :
    face i y k = 2 * (y ⟨k, hk⟩ : ℝ) - 1 := dif_neg hk

omit [Fintype ι] in
theorem continuous_face (i : ι) : Continuous (face i) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k = i
  · have h : Continuous fun _ : {j // j ≠ i} → I ↦ (1 : ℝ) := continuous_const
    exact h.congr fun y ↦ (face_of_eq hk y).symm
  · have h : Continuous fun y : {j // j ≠ i} → I ↦ 2 * (y ⟨k, hk⟩ : ℝ) - 1 :=
      (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply _))).sub continuous_const
    exact h.congr fun y ↦ (face_of_ne hk y).symm

theorem norm_face (i : ι) (y : {j // j ≠ i} → I) : ‖face i y‖ = 1 := by
  refine le_antisymm (norm_le_one fun k ↦ ?_)
    (one_le_norm (k := i) ((congrArg abs (face_of_eq rfl y)).trans abs_one))
  by_cases hk : k = i
  · exact (congrArg abs (face_of_eq hk y)).le.trans abs_one.le
  · have h0 : 0 ≤ (y ⟨k, hk⟩ : ℝ) := (y ⟨k, hk⟩).2.1
    have h1 : (y ⟨k, hk⟩ : ℝ) ≤ 1 := (y ⟨k, hk⟩).2.2
    rw [face_of_ne hk]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem reach_face {y : {j // j ≠ i} → I} (hy : y ∈ Cube.boundary {j // j ≠ i}) :
    reach i (face i y) = 1 := by
  obtain ⟨j, hj⟩ := hy
  have h1 : face i y j.1 = 2 * (y j : ℝ) - 1 := face_of_ne j.2 y
  have h2 : |face i y j.1| = 1 := by
    rw [h1]
    rcases hj with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  exact reach_eq_one_of_side j.2 (norm_face i y).le h2

/-- From `[-1, 1]` to the unit interval. -/
def toUnit (r : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one ((r + 1) / 2)

theorem continuous_toUnit : Continuous toUnit := by
  have h : Continuous fun r : ℝ ↦ (r + 1) / 2 := by fun_prop
  exact continuous_projIcc.comp h

theorem coe_toUnit {r : ℝ} (hr : |r| ≤ 1) : (toUnit r : ℝ) = (r + 1) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h : (r + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)

theorem toUnit_neg_one : toUnit (-1) = 0 := by
  have h : ((-1 : ℝ) + 1) / 2 ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 h

theorem toUnit_one : toUnit 1 = 1 := by
  have h : (1 : ℝ) ≤ (1 + 1) / 2 := by norm_num
  exact projIcc_eq_one.2 h

/-! ## The extension -/

/-- The turned map on the top face is continuous. -/
theorem continuous_turned_face {f : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1)) (i : ι) :
    Continuous fun y : {j // j ≠ i} → I ↦ f (turn i 1 (face i y)) := by
  have h0 : Continuous fun y : {j // j ≠ i} → I ↦ ((1 : ℝ), face i y) :=
    continuous_const.prodMk (continuous_face i)
  have hm : ∀ y : {j // j ≠ i} → I, ((1 : ℝ), face i y) ∈ turnDomain ι :=
    fun y ↦ ⟨⟨zero_le_one, le_rfl⟩, norm_face i y⟩
  have h1 := (continuousOn_turn i).comp_continuous h0 hm
  have h2 : Continuous fun y : {j // j ≠ i} → I ↦ turn i 1 (face i y) := h1
  have h3 : ∀ y : {j // j ≠ i} → I, turn i 1 (face i y) ∈ sphere (0 : ι → ℝ) 1 :=
    fun y ↦ mem_sphere_zero_iff_norm.2 (norm_turn zero_le_one le_rfl (norm_face i y))
  exact hf.comp_continuous h2 h3

/-- A point of the top face is given by its other coordinates. -/
theorem face_toUnit {z : ι → ℝ} (hz : ‖z‖ = 1) (h1 : z i = 1) :
    face i (fun j : {j // j ≠ i} ↦ toUnit (z j)) = z := by
  funext l
  by_cases hl : l = i
  · rw [face_of_eq hl, hl, h1]
  · have h3 : (toUnit (z l) : ℝ) = (z l + 1) / 2 := coe_toUnit (abs_le_one hz.le l)
    have h4 : face i (fun j : {j // j ≠ i} ↦ toUnit (z j)) l = 2 * (toUnit (z l) : ℝ) - 1 :=
      face_of_ne hl _
    rw [h4, h3]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem toUnit_mem_boundary {z : ι → ℝ} {k : ι} (hki : k ≠ i) (hk : |z k| = 1) :
    (fun j : {j // j ≠ i} ↦ toUnit (z j)) ∈ Cube.boundary {j // j ≠ i} := by
  have h3 : toUnit (z k) = 0 ∨ toUnit (z k) = 1 := by
    rcases (abs_eq zero_le_one).1 hk with h1 | h1
    · right
      rw [h1]
      exact toUnit_one
    · left
      rw [h1]
      exact toUnit_neg_one
  exact ⟨⟨k, hki⟩, h3⟩

omit [TopologicalSpace X] in
/-- A null-homotopy of the turned map on the top face, read as a map of the ball, is the turned map
on the whole sphere. -/
theorem cap_eq {f : (ι → ℝ) → X} {Φ : I × ({j // j ≠ i} → I) → X}
    (h0 : ∀ y, Φ (0, y) = f (turn i 1 (face i y))) (h1 : ∀ y, Φ (1, y) = f (pole i))
    (h2 : ∀ t, ∀ y ∈ Cube.boundary {j // j ≠ i}, Φ (t, y) = f (pole i)) {z : ι → ℝ}
    (hz : ‖z‖ = 1) :
    Φ (toUnit (-z i), fun j : {j // j ≠ i} ↦ toUnit (z j)) = f (turn i 1 z) := by
  obtain ⟨k, hk⟩ := exists_abs_eq_one hz
  by_cases hki : k = i
  · rw [hki] at hk
    rcases (abs_eq zero_le_one).1 hk with h3 | h3
    · -- the top face
      have e1 : toUnit (-z i) = 0 := by
        rw [h3]
        exact toUnit_neg_one
      rw [e1, h0, face_toUnit hz h3]
    · -- the bottom face
      have e1 : toUnit (-z i) = 1 := by
        rw [h3, neg_neg]
        exact toUnit_one
      rw [e1, h1, turn_one (reach_eq_one_of_neg hz.le h3)]
  · -- the other faces
    rw [h2 _ _ (toUnit_mem_boundary hki hk), turn_one (reach_eq_one_of_side hki hz.le hk)]

/-- If all maps of the top face that send the boundary to one point are null-homotopic, then maps of
the sphere extend to the ball. -/
theorem exists_extension
    (h : ∀ {x : X} (φ : GenLoop {j // j ≠ i} X x), GenLoop.Homotopic φ GenLoop.const)
    {f : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  have hc := continuous_turned_face hf i
  have hb : ∀ y ∈ Cube.boundary {j // j ≠ i}, f (turn i 1 (face i y)) = f (pole i) :=
    fun y hy ↦ congrArg f (turn_one (reach_face hy))
  obtain ⟨Φ⟩ : (⟨fun y ↦ f (turn i 1 (face i y)), hc⟩ : C({j // j ≠ i} → I, X)).HomotopicRel
      (ContinuousMap.const _ (f (pole i))) (Cube.boundary {j // j ≠ i}) :=
    h (x := f (pole i)) ⟨⟨fun y ↦ f (turn i 1 (face i y)), hc⟩, hb⟩
  have e0 : ∀ y, Φ (0, y) = f (turn i 1 (face i y)) := fun y ↦ Φ.apply_zero y
  have e1 : ∀ y, Φ (1, y) = f (pole i) := fun y ↦ Φ.apply_one y
  have e2 : ∀ t, ∀ y ∈ Cube.boundary {j // j ≠ i}, Φ (t, y) = f (pole i) :=
    fun t y hy ↦ (Φ.eq_fst t hy).trans (hb y hy)
  have hg : Continuous fun z : ι → ℝ ↦
      Φ (toUnit (-z i), fun j : {j // j ≠ i} ↦ toUnit (z j)) := by
    have h1 : Continuous fun z : ι → ℝ ↦ toUnit (-z i) :=
      continuous_toUnit.comp (continuous_apply i).neg
    have h2 : Continuous fun (z : ι → ℝ) (j : {j // j ≠ i}) ↦ toUnit (z j) :=
      continuous_pi fun j ↦ continuous_toUnit.comp (continuous_apply j.1)
    exact Φ.continuous.comp (h1.prodMk h2)
  exact exists_radial hf hg fun _ hz ↦ cap_eq (Φ := ⇑Φ) e0 e1 e2 hz

end Turn

end SphereExtension

/-- **Extension from the boundary of a cube.**  Let `X` be simply connected, with vanishing homotopy
groups in degree at least two.  Then a continuous map from the unit sphere, for the maximum norm, to
`X` extends to the closed ball. -/
theorem HigherHomotopyTrivial.exists_extension_sphere [SimplyConnectedSpace X]
    (h : HigherHomotopyTrivial X) {ι : Type*} [Fintype ι] {f : (ι → ℝ) → X}
    (hf : ContinuousOn f (sphere 0 1)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | hne
  · haveI : Nonempty X := PathConnectedSpace.nonempty
    refine ⟨fun _ ↦ Classical.arbitrary X, continuousOn_const, fun z hz ↦ ?_⟩
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [Subsingleton.elim z 0, norm_zero] at hz'
    exact absurd hz' zero_ne_one
  · obtain ⟨i⟩ := hne
    exact SphereExtension.exists_extension (i := i)
      (fun φ ↦ homotopic_const_of_equiv (Fintype.equivFin {j // j ≠ i}).symm
        (fun g ↦ homotopic_const_of_simplyConnected h _ g) φ) hf

end

end AsphericalHopfQuestion.Aspherical
