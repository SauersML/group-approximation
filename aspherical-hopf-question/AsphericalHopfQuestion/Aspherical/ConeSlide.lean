/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.FanChart
public import AsphericalHopfQuestion.Aspherical.WSlide

/-!
# `Theta` near the copy of a subcomplex is a section of the cone

The cone of all points whose support is a clique carries the flow `x ↦ e^s x`.  Near the copy of the
complex of `V₁` every flow line meets `Theta` once: the smallest number `‖om y x‖` falls along it.
It also meets the section `‖corePart x‖ = 3/8` once.  So the lemma on sliding applies again
(`Sphere.exists_slide_cone`), inside the zero set of a linear function `φ`.

If `φ` has opposite values on the two rays of each pair in `V₁`, then this section is the conical space
`S.CoreNbhd V₁ φ`, up to scaling (`Sphere.sectionHomeo`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

/-- If `w = 1 - t (1 - z)` with `t > 1`, and both numbers are near the segment from `1/5` to `1/2`,
then `w` is closer to zero. -/
theorem norm_scale_lt {z w : ℂ} {t : ℝ} (ht : 1 < t) (hre : w.re = 1 - t * (1 - z.re))
    (him : w.im = t * z.im) (h1 : z.re < 1 / 2) (h2 : 1 / 5 < z.re) (h3 : |z.im| < 1 / 8)
    (h4 : 1 / 5 < w.re) (h5 : |w.im| < 1 / 8) : ‖w‖ < ‖z‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  have e : z.re * z.re + z.im * z.im - (w.re * w.re + w.im * w.im) =
      (t - 1) * ((1 - z.re) * (z.re + w.re) - z.im * (z.im + w.im)) := by
    rw [hre, him]
    ring
  have h6 : 1 / 2 * (2 / 5) ≤ (1 - z.re) * (z.re + w.re) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h7 : |z.im + w.im| ≤ 1 / 4 :=
    abs_le.2 ⟨by linarith [(abs_lt.1 h3).1, (abs_lt.1 h5).1],
      by linarith [(abs_lt.1 h3).2, (abs_lt.1 h5).2]⟩
  have h8 : z.im * (z.im + w.im) ≤ 1 / 8 * (1 / 4) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h3.le h7 (abs_nonneg _) (by norm_num)
  have h9 : 0 < (t - 1) * ((1 - z.re) * (z.re + w.re) - z.im * (z.im + w.im)) :=
    mul_pos (by linarith) (by linarith)
  linarith

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) {V₁ : Set V} {φ : (I → ℝ) →ₗ[ℝ] ℝ}

/-! ## 1. The flow on the cone -/

/-- The part of the cone where `φ` is zero. -/
def kerCone (φ : (I → ℝ) →ₗ[ℝ] ℝ) : Set (S.U → ℝ) :=
  {x | x ∈ CliqueCone S.H ∧ φ (S.toFan x) = 0}

variable {S} in
theorem smul_mem_kerCone {x : S.U → ℝ} (hx : x ∈ S.kerCone φ) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ S.kerCone φ :=
  ⟨S.cone_smul_mem hx.1 ht, by rw [S.fan_smul, map_smul, hx.2, smul_zero]⟩

/-- Multiply by `e^s`. -/
def scaleT (φ : (I → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (x : S.kerCone φ) : S.kerCone φ :=
  ⟨Real.exp s • x.1, smul_mem_kerCone x.2 (Real.exp_pos s).le⟩

theorem scaleT_coe (s : ℝ) (x : S.kerCone φ) : (S.scaleT φ s x).1 = Real.exp s • x.1 := rfl

theorem isFlow_scaleT : IsFlow (S.scaleT φ) where
  cont := Continuous.subtype_mk ((Real.continuous_exp.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)) _
  zero x := Subtype.ext (by
    change Real.exp 0 • x.1 = x.1
    rw [Real.exp_zero, one_smul])
  add s t x := Subtype.ext (by
    change Real.exp s • Real.exp t • x.1 = Real.exp (s + t) • x.1
    rw [smul_smul, ← Real.exp_add])

theorem om_smul_re (t : ℝ) (x : S.U → ℝ) (y : V) :
    (S.om y (t • x)).re = 1 - t * (1 - (S.om y x).re) := by
  rw [om_re, om_re, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem om_smul_im (t : ℝ) (x : S.U → ℝ) (y : V) : (S.om y (t • x)).im = t * (S.om y x).im := by
  rw [om_im, om_im, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The numbers `1 / ‖om y x‖`. -/
def invs (x : S.U → ℝ) (y : V) : ℝ := ‖S.om y x‖⁻¹

theorem invs_nonneg (x : S.U → ℝ) (y : V) : 0 ≤ S.invs x y := inv_nonneg.2 (norm_nonneg _)

variable {S} in
theorem om_pos_of_re {x : S.U → ℝ} {y : V} (h : 1 / 5 < (S.om y x).re) : 0 < ‖S.om y x‖ :=
  lt_of_lt_of_le (by linarith) (Complex.re_le_norm (S.om y x))

variable [Fintype V]

variable {S} in
/-- `Theta`, by the largest of the numbers `1 / ‖om y x‖`. -/
theorem mem_Theta_iff {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) (h1 : ∀ u, x u ≤ 1)
    (h2 : ∀ y, 0 < ‖S.om y x‖) : x ∈ S.Theta ↔ ‖S.invs x‖ = 4 := by
  constructor
  · rintro ⟨-, h3, y, hy⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun z ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (S.invs_nonneg x z)]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (h3 z)).trans_eq (by norm_num)
    · have h5 : ‖S.om y x‖⁻¹ ≤ ‖S.invs x‖ := HalfCube.coord_le_norm (S.invs_nonneg x) y
      rw [hy] at h5
      exact le_trans (by norm_num) h5
  · intro h
    have hV : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      have h3 : S.invs x = 0 := funext fun y ↦ hV.elim y
      rw [h3, norm_zero] at h
      norm_num at h
    refine ⟨⟨hx, h1⟩, fun z ↦ ?_, ?_⟩
    · have h5 : ‖S.om z x‖⁻¹ ≤ 4 := (HalfCube.coord_le_norm (S.invs_nonneg x) z).trans_eq h
      have h7 := mul_le_mul_of_nonneg_right h5 (h2 z).le
      rw [inv_mul_cancel₀ (h2 z).ne'] at h7
      linarith
    · obtain ⟨y, hy⟩ := HalfCube.exists_norm (S.invs_nonneg x)
      have h5 : ‖S.om y x‖⁻¹ = 4 := hy.trans h
      refine ⟨y, ?_⟩
      rw [← inv_inv ‖S.om y x‖, h5]
      norm_num

/-! ## 2. The neighbourhood in which both functions grow -/

variable (V₁ φ)

/-- All numbers `om y` are near the positive real axis, one of them is small, no coordinate is large,
and the part in the core is not zero. -/
def coneZone : Set (S.kerCone φ) :=
  {x | (∀ y, 1 / 5 < (S.om y x.1).re) ∧ (∀ y, |(S.om y x.1).im| < 1 / 8) ∧
    (∃ y, ‖S.om y x.1‖ < 1 / 3) ∧ (∀ u, x.1 u < 1) ∧ 0 < ‖S.corePart V₁ x.1‖}

omit [Fintype V] in
theorem isOpen_coneZone [Finite V] : IsOpen (S.coneZone V₁ φ) := by
  have e : S.coneZone V₁ φ = (⋂ y, {x : S.kerCone φ | 1 / 5 < (S.om y x.1).re}) ∩
      ((⋂ y, {x : S.kerCone φ | |(S.om y x.1).im| < 1 / 8}) ∩
        ((⋃ y, {x : S.kerCone φ | ‖S.om y x.1‖ < 1 / 3}) ∩
          ((⋂ u, {x : S.kerCone φ | x.1 u < 1}) ∩
            {x : S.kerCone φ | 0 < ‖S.corePart V₁ x.1‖}))) := by
    ext x
    simp only [coneZone, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
  rw [e]
  have h1 : ∀ y, Continuous fun x : S.kerCone φ ↦ S.om y x.1 := fun y ↦
    (S.om_continuous y).comp continuous_subtypeVal
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  · exact isOpen_iInter_of_finite fun y ↦
      isOpen_lt continuous_const (Complex.continuous_re.comp (h1 y))
  · exact isOpen_iInter_of_finite fun y ↦
      isOpen_lt (Complex.continuous_im.comp (h1 y)).abs continuous_const
  · exact isOpen_iUnion fun y ↦ isOpen_lt (h1 y).norm continuous_const
  · exact isOpen_iInter_of_finite fun u ↦
      isOpen_lt ((continuous_apply u).comp continuous_subtypeVal) continuous_const
  · exact isOpen_lt continuous_const
      ((S.continuous_corePart V₁).comp continuous_subtypeVal).norm

variable {S V₁ φ} in
theorem three_lt {x : S.kerCone φ} (hx : x ∈ S.coneZone V₁ φ) : 3 < ‖S.invs x.1‖ := by
  obtain ⟨y, hy⟩ := hx.2.2.1
  have h1 : (1 / 3 : ℝ)⁻¹ < ‖S.om y x.1‖⁻¹ := inv_strictAnti₀ (om_pos_of_re (hx.1 y)) hy
  have h2 : ‖S.om y x.1‖⁻¹ ≤ ‖S.invs x.1‖ := HalfCube.coord_le_norm (S.invs_nonneg x.1) y
  have h3 : (1 / 3 : ℝ)⁻¹ = 3 := by norm_num
  linarith

omit [Fintype V] in
variable {S V₁ φ} in
/-- A number `om y` with `‖om y‖ < 1/2` gets smaller if the point is multiplied by `t > 1`. -/
theorem norm_om_lt {x x' : S.kerCone φ} {t : ℝ} (ht : 1 < t) (e : x'.1 = t • x.1)
    (hx : x ∈ S.coneZone V₁ φ) (hx' : x' ∈ S.coneZone V₁ φ) {y : V} (h : ‖S.om y x.1‖ < 1 / 2) :
    ‖S.om y x'.1‖ < ‖S.om y x.1‖ := by
  have h1 : (S.om y x'.1).re = 1 - t * (1 - (S.om y x.1).re) := by rw [e, S.om_smul_re]
  have h2 : (S.om y x'.1).im = t * (S.om y x.1).im := by rw [e, S.om_smul_im]
  exact norm_scale_lt ht h1 h2 ((Complex.re_le_norm _).trans_lt h) (hx.1 y) (hx.2.1 y) (hx'.1 y)
    (hx'.2.1 y)

variable {S V₁ φ} in
/-- The largest of the numbers `1 / ‖om y‖` grows if the point is multiplied by `t > 1`. -/
theorem norm_invs_lt {x x' : S.kerCone φ} {t : ℝ} (ht : 1 < t) (e : x'.1 = t • x.1)
    (hx : x ∈ S.coneZone V₁ φ) (hx' : x' ∈ S.coneZone V₁ φ) : ‖S.invs x.1‖ < ‖S.invs x'.1‖ := by
  have h3 : 3 < ‖S.invs x'.1‖ := three_lt hx'
  have h0 : 0 < ‖S.invs x'.1‖ := (by norm_num : (0 : ℝ) < 3).trans h3
  refine (pi_norm_lt_iff h0).2 fun y ↦ ?_
  have h7 : ‖S.om y x'.1‖⁻¹ ≤ ‖S.invs x'.1‖ := HalfCube.coord_le_norm (S.invs_nonneg x'.1) y
  have h8 : ‖S.invs x.1 y‖ = ‖S.om y x.1‖⁻¹ := Real.norm_of_nonneg (S.invs_nonneg x.1 y)
  rw [h8]
  by_cases h4 : ‖S.om y x.1‖ < 1 / 2
  · exact (inv_strictAnti₀ (om_pos_of_re (hx'.1 y)) (norm_om_lt ht e hx hx' h4)).trans_le h7
  · have h5 : ‖S.om y x.1‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (not_lt.1 h4)
    have h6 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    linarith

theorem grows_invs : Grows (S.scaleT φ) (S.coneZone V₁ φ) 1 fun x ↦ ‖S.invs x.1‖ - 4 := by
  intro x hx s h0 _ hs
  have h := norm_invs_lt (Real.one_lt_exp_iff.2 h0) (S.scaleT_coe s x) hx hs
  exact sub_lt_sub_right h 4

omit [Fintype V] in
theorem grows_core :
    Grows (S.scaleT φ) (S.coneZone V₁ φ) 1 fun x ↦ ‖S.corePart V₁ x.1‖ - 3 / 8 := by
  intro x hx s h0 _ _
  have ht : 1 < Real.exp s := Real.one_lt_exp_iff.2 h0
  have h1 : 0 < ‖S.corePart V₁ x.1‖ := hx.2.2.2.2
  have h2 := mul_lt_mul_of_pos_right ht h1
  change ‖S.corePart V₁ x.1‖ - 3 / 8 < ‖S.corePart V₁ (Real.exp s • x.1)‖ - 3 / 8
  rw [S.corePart_smul V₁ (Real.exp_pos s).le, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
  linarith

/-! ## 3. The copy of the complex -/

variable {V₁ φ}

theorem lam_pair (u : V → ℝ) (y : V) (b : Bool) : S.lam u (S.ι (y, b)) = 3 / 8 * (u y / ‖u‖) :=
  S.ι.injective.extend_apply _ _ (y, b)

theorem lam_else (u : V → ℝ) {v : S.U} (h : ∀ e, S.ι e ≠ v) : S.lam u v = 0 :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ h e he

variable {S} in
theorem ratio_le {u : V → ℝ} (h0 : ∀ y, 0 ≤ u y) (y : V) : u y / ‖u‖ ≤ 1 :=
  div_le_one_of_le₀ (HalfCube.coord_le_norm h0 y) (norm_nonneg u)

variable {S} in
theorem lam_le {u : V → ℝ} (h0 : ∀ y, 0 ≤ u y) (v : S.U) : S.lam u v ≤ 3 / 8 := by
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · rw [S.lam_pair]
    linarith [ratio_le h0 y]
  · rw [S.lam_else u h]
    norm_num

variable {S} in
/-- A point with equal coordinates on the two rays of each pair, and zero elsewhere, is a multiple of
a point of the copy of the complex. -/
theorem smul_eq_lam {x : S.U → ℝ} {u : V → ℝ} {r : ℝ} (hr : 0 < r) (hu : u ≠ 0)
    (h1 : ∀ y b, x (S.ι (y, b)) = r * u y) (h2 : ∀ v, (∀ e, S.ι e ≠ v) → x v = 0) :
    (3 / 8 / ‖x‖) • x = S.lam u := by
  have h3 : ‖x‖ = r * ‖u‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (norm_nonneg u))).2
      fun v ↦ ?_) ?_
    · rcases S.pair_or v with ⟨y, b, rfl⟩ | h
      · rw [h1, norm_mul, Real.norm_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u y) hr.le
      · rw [h2 v h, norm_zero]
        exact mul_nonneg hr.le (norm_nonneg u)
    · rw [← le_div_iff₀' hr]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg x) hr.le)).2 fun y ↦ ?_
      rw [le_div_iff₀' hr]
      have h4 := norm_le_pi_norm x (S.ι (y, true))
      rwa [h1, norm_mul, Real.norm_of_nonneg hr.le] at h4
  have h4 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  funext v
  rw [Pi.smul_apply, smul_eq_mul, h3]
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · rw [h1, S.lam_pair]
    have h5 := hr.ne'
    field_simp
  · rw [h2 v h, S.lam_else u h, mul_zero]

variable {S} in
theorem lam_mem_Theta {u : V → ℝ} (hc : S.lam u ∈ CliqueCone S.H) (h0 : ∀ y, 0 ≤ u y)
    (hu : u ≠ 0) : S.lam u ∈ S.Theta := by
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hu
  have hV : Nonempty V := ⟨y₀⟩
  refine ⟨⟨hc, fun v ↦ (lam_le h0 v).trans (by norm_num)⟩, fun y ↦ ?_, ?_⟩
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [S.om_lam, Complex.ofReal_re]
    linarith [ratio_le h0 y]
  · obtain ⟨y, hy⟩ := HalfCube.exists_norm h0
    exact ⟨y, S.norm_om_lam_top hy (by rw [hy]; exact norm_pos_iff.2 hu)⟩

variable {S} in
theorem corePart_lam {u : V → ℝ} (hV : ∀ y, u y ≠ 0 → y ∈ V₁) :
    S.corePart V₁ (S.lam u) = S.lam u := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · by_cases hy : y ∈ V₁
    · rw [S.corePart_in _ hy]
      unfold pairMin
      rw [S.lam_pair, S.lam_pair, min_self, S.lam_pair]
    · have h1 : u y = 0 := not_not.1 fun h ↦ hy (hV y h)
      rw [S.corePart_out _ hy, S.lam_pair, h1, zero_div, mul_zero]
  · rw [S.corePart_else V₁ _ h, S.lam_else u h]

variable {S} in
theorem norm_lam {u : V → ℝ} (h0 : ∀ y, 0 ≤ u y) (hu : u ≠ 0) : ‖S.lam u‖ = 3 / 8 := by
  have h1 : ∀ v, 0 ≤ S.lam u v := fun v ↦ by
    rcases S.pair_or v with ⟨y, b, rfl⟩ | h
    · rw [S.lam_pair]
      exact mul_nonneg (by norm_num) (div_nonneg (h0 y) (norm_nonneg u))
    · exact (S.lam_else u h).ge
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hu
  have hV : Nonempty V := ⟨y₀⟩
  obtain ⟨y, hy⟩ := HalfCube.exists_norm h0
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun v ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (h1 v)]
    exact lam_le h0 v
  · have h2 := HalfCube.coord_le_norm h1 (S.ι (y, true))
    rwa [S.lam_pair, hy, div_self (norm_ne_zero_iff.2 hu), mul_one] at h2

/-! ## 4. The slide -/

/-- **Near the copy of the complex of `V₁`, `Theta` is a section of the cone.** -/
theorem exists_slide_cone {K : Set (S.kerCone φ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hKl : ∀ x ∈ K, ∃ u : V → ℝ, x.1 = S.lam u ∧ (∀ w, 0 ≤ u w) ∧ u ≠ 0 ∧
      ∀ w, u w ≠ 0 → w ∈ V₁) :
    ∃ e : OpenPartialHomeomorph {x : S.U → ℝ | x ∈ S.Theta ∧ φ (S.toFan x) = 0}
        {x : S.U → ℝ | x ∈ S.kerCone φ ∧ ‖S.corePart V₁ x‖ = 3 / 8},
      ∀ x ∈ K, ∃ (hA : x.1 ∈ S.Theta ∧ φ (S.toFan x.1) = 0)
        (hB : x.1 ∈ S.kerCone φ ∧ ‖S.corePart V₁ x.1‖ = 3 / 8),
        (⟨x.1, hA⟩ : {x : S.U → ℝ | x ∈ S.Theta ∧ φ (S.toFan x) = 0}) ∈ e.source ∧
          e ⟨x.1, hA⟩ = ⟨x.1, hB⟩ := by
  have hB : ∀ x ∈ K, ‖S.corePart V₁ x.1‖ = 3 / 8 := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3, h4⟩ := hKl x hx
    rw [h1, corePart_lam h4, norm_lam h2 h3]
  have hA : ∀ x ∈ K, x.1 ∈ S.Theta := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3, -⟩ := hKl x hx
    have h4 := x.2.1
    rw [h1] at h4 ⊢
    exact lam_mem_Theta h4 h2 h3
  have hKN : K ⊆ S.coneZone V₁ φ := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3, h4⟩ := hKl x hx
    obtain ⟨y, hy⟩ := (hA x hx).2.2
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, ⟨y, ?_⟩, fun v ↦ ?_, ?_⟩
    · rw [h1, S.om_lam, Complex.ofReal_re]
      linarith [ratio_le h2 z]
    · rw [h1, S.om_lam, Complex.ofReal_im, abs_zero]
      norm_num
    · rw [hy]
      norm_num
    · rw [h1]
      exact (lam_le h2 v).trans_lt (by norm_num)
    · rw [hB x hx]
      norm_num
  have c1 : ContinuousOn (fun x : S.kerCone φ ↦ S.invs x.1) (S.coneZone V₁ φ) :=
    continuousOn_pi.2 fun y ↦ ((S.om_continuous y).comp
      continuous_subtypeVal).norm.continuousOn.inv₀ fun x hx ↦ (om_pos_of_re (hx.1 y)).ne'
  have c3 : ContinuousOn (fun x : S.kerCone φ ↦ ‖S.invs x.1‖ - 4) (S.coneZone V₁ φ) :=
    c1.norm.sub continuousOn_const
  have c2 : Continuous fun x : S.kerCone φ ↦ ‖S.corePart V₁ x.1‖ - 3 / 8 :=
    ((S.continuous_corePart V₁).comp continuous_subtypeVal).norm.sub continuous_const
  obtain ⟨e, he⟩ := S.isFlow_scaleT.exists_slide_sub
    (A := {x : S.U → ℝ | x ∈ S.Theta ∧ φ (S.toFan x) = 0})
    (B := {x : S.U → ℝ | x ∈ S.kerCone φ ∧ ‖S.corePart V₁ x‖ = 3 / 8}) hK hne
    (S.isOpen_coneZone V₁ φ) hKN one_pos c3 c2.continuousOn
    (S.grows_invs V₁ φ) (S.grows_core V₁ φ) (fun x hx ↦ ⟨hx.1.1.1, hx.2⟩) (fun x hx ↦ hx.1)
    (fun x hx ↦ ⟨fun h ↦ sub_eq_zero.2 ((mem_Theta_iff x.2.1 (fun u ↦ (hx.2.2.2.1 u).le)
      fun y ↦ om_pos_of_re (hx.1 y)).1 h.1), fun h ↦ ⟨(mem_Theta_iff x.2.1
        (fun u ↦ (hx.2.2.2.1 u).le) fun y ↦ om_pos_of_re (hx.1 y)).2 (sub_eq_zero.1 h), x.2.2⟩⟩)
    (fun x _ ↦ ⟨fun h ↦ sub_eq_zero.2 h.2, fun h ↦ ⟨x.2, sub_eq_zero.1 h⟩⟩)
    (fun x hx ↦ ⟨hA x hx, x.2.2⟩) fun x hx ↦ ⟨x.2, hB x hx⟩
  exact ⟨e, fun x hx ↦ ⟨_, _, he x hx⟩⟩

/-! ## 5. The section is the conical space -/

omit [Fintype V] in
theorem norm_corePart_pos (x : S.CoreNbhd V₁ φ) : 0 < ‖S.corePart V₁ x.1‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have h1 := x.2.2.2.2
  rw [h] at h1
  have h2 : ∑ u : S.U, (0 : S.U → ℝ) u = 0 := Finset.sum_eq_zero fun u _ ↦ rfl
  exact zero_ne_one (h2.symm.trans h1)

omit [Fintype V] in
theorem section_scale_nonneg (x : S.CoreNbhd V₁ φ) : 0 ≤ 3 / 8 / ‖S.corePart V₁ x.1‖ :=
  div_nonneg (by norm_num) (norm_nonneg _)

omit [Fintype V] in
theorem sum_corePart_pos {x : S.U → ℝ} (hx : x ∈ S.kerCone φ) (h : ‖S.corePart V₁ x‖ = 3 / 8) :
    0 < ∑ u, S.corePart V₁ x u := by
  have h0 : ∀ u, 0 ≤ S.corePart V₁ x u := corePart_nonneg V₁ hx.1.1
  refine (Finset.sum_nonneg fun u _ ↦ h0 u).lt_of_ne fun h1 ↦ ?_
  have h2 : S.corePart V₁ x = 0 := funext fun u ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ h0 u).1 h1.symm u (Finset.mem_univ u)
  rw [h2, norm_zero] at h
  norm_num at h

/-- **The conical space is the section `‖corePart x‖ = 3/8` of the cone**, if `φ` has opposite values on
the two rays of each pair in `V₁`. -/
def sectionHomeo (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    S.CoreNbhd V₁ φ ≃ₜ {x : S.U → ℝ | x ∈ S.kerCone φ ∧ ‖S.corePart V₁ x‖ = 3 / 8} where
  toFun x := ⟨(3 / 8 / ‖S.corePart V₁ x.1‖) • x.1,
    smul_mem_kerCone ⟨x.2.1, x.2.2.1⟩ (S.section_scale_nonneg x), by
      rw [S.corePart_smul V₁ (S.section_scale_nonneg x), norm_smul,
        Real.norm_of_nonneg (S.section_scale_nonneg x),
        div_mul_cancel₀ _ (S.norm_corePart_pos x).ne']⟩
  invFun b := ⟨(∑ u, S.corePart V₁ b.1 u)⁻¹ • b.1,
    (smul_mem_kerCone b.2.1 (inv_nonneg.2 (S.sum_corePart_pos b.2.1 b.2.2).le)).1,
    (smul_mem_kerCone b.2.1 (inv_nonneg.2 (S.sum_corePart_pos b.2.1 b.2.2).le)).2,
    S.apply_toFan_corePart hφ _, by
      rw [S.sum_corePart_smul V₁ (inv_nonneg.2 (S.sum_corePart_pos b.2.1 b.2.2).le),
        inv_mul_cancel₀ (S.sum_corePart_pos b.2.1 b.2.2).ne']⟩
  left_inv x := Subtype.ext (by
    have h1 : 0 < 3 / 8 / ‖S.corePart V₁ x.1‖ := div_pos (by norm_num) (S.norm_corePart_pos x)
    have h2 : ∑ u, S.corePart V₁ x.1 u = 1 := x.2.2.2.2
    change (∑ u, S.corePart V₁ ((3 / 8 / ‖S.corePart V₁ x.1‖) • x.1) u)⁻¹ •
      (3 / 8 / ‖S.corePart V₁ x.1‖) • x.1 = x.1
    rw [S.sum_corePart_smul V₁ h1.le, h2, mul_one, smul_smul, inv_mul_cancel₀ h1.ne', one_smul])
  right_inv b := Subtype.ext (by
    have h1 := S.sum_corePart_pos b.2.1 b.2.2
    have h2 : ‖S.corePart V₁ b.1‖ = 3 / 8 := b.2.2
    change (3 / 8 / ‖S.corePart V₁ ((∑ u, S.corePart V₁ b.1 u)⁻¹ • b.1)‖) •
      (∑ u, S.corePart V₁ b.1 u)⁻¹ • b.1 = b.1
    rw [S.corePart_smul V₁ (inv_nonneg.2 h1.le), norm_smul, h2,
      Real.norm_of_nonneg (inv_nonneg.2 h1.le), smul_smul]
    have h3 : 3 / 8 / ((∑ u, S.corePart V₁ b.1 u)⁻¹ * (3 / 8)) *
        (∑ u, S.corePart V₁ b.1 u)⁻¹ = 1 := by
      have h4 := h1.ne'
      field_simp
    rw [h3, one_smul])
  continuous_toFun := Continuous.subtype_mk ((continuous_const.div
    ((S.continuous_corePart V₁).comp continuous_subtypeVal).norm
      fun x ↦ (S.norm_corePart_pos x).ne').smul continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (((continuous_finsetSum _ fun u _ ↦
    (continuous_apply u).comp ((S.continuous_corePart V₁).comp continuous_subtypeVal)).inv₀
      fun b ↦ (S.sum_corePart_pos b.2.1 b.2.2).ne').smul continuous_subtypeVal) _

end Sphere

end

end AsphericalHopfQuestion.Aspherical
