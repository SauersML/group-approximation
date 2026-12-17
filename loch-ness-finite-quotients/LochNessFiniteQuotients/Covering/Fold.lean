/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.HalfTurns

/-!
# The domain above the half circles, folded onto the plane

`Dom` is the part of the upper half-plane on or above all half circles over `[n, n + 1]`. The map
`foldZ` carries it onto the plane: it is injective, except that it folds the `n`-th half circle onto
the vertical half-line below the integer `n`. The function `rootW` is a continuous square root of
`sin (π foldZ)` on `Dom`, and it changes its sign under the folding. All formulas are explicit.

* `foldZ_inj`, `exists_foldZ_eq`, `foldZ_turn`: the folding map.
* `rootW_sq`, `rootW_turn`, `continuous_rootW`, `exists_of_rootW_eq_zero`: the square root.
* `isCompact_foldZ`: the part of `Dom` over a compact set is compact.
-/

@[expose] public section

set_option autoImplicit false

open scoped UpperHalfPlane

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

/-! ### The folding map -/

/-- An auxiliary cubic polynomial that vanishes at `0`, `1/2` and `1`. -/
def cub (t : ℝ) : ℝ := t * (1 - t) * (t - 1 / 2)

/-- The real part of the folding map, shifted by `1/2`. -/
def foldRe (z : ℍ) : ℝ := z.re - cub (Int.fract z.re) / z.im ^ 2

/-- The imaginary part of the folding map. -/
def foldIm (z : ℍ) : ℝ := z.im - 1 / (4 * z.im)

/-- The folding map. -/
def foldZ (z : ℍ) : ℂ := ⟨foldRe z - 1 / 2, foldIm z⟩

theorem continuous_foldRe : Continuous foldRe := by
  have hc : Continuous cub := by
    unfold cub
    fun_prop
  have h1 : Continuous (cub ∘ Int.fract) :=
    hc.continuousOn.comp_fract'' (by norm_num [cub])
  exact UpperHalfPlane.continuous_re.sub ((h1.comp UpperHalfPlane.continuous_re).div
    (UpperHalfPlane.continuous_im.pow 2) fun z => (pow_pos z.im_pos 2).ne')

theorem continuous_foldIm : Continuous foldIm :=
  UpperHalfPlane.continuous_im.sub (continuous_const.div
    (continuous_const.mul UpperHalfPlane.continuous_im) fun z => (mul_pos four_pos z.im_pos).ne')

theorem continuous_foldZ : Continuous foldZ := by
  have h : foldZ = fun z => ((foldRe z - 1 / 2 : ℝ) : ℂ) + (foldIm z : ℂ) * Complex.I :=
    funext fun z => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_foldRe.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_foldIm).mul continuous_const)

/-- The formula for the folding map over the interval `[n, n + 1]`. -/
theorem foldRe_eq {n : ℤ} {z : ℍ} (h1 : (n : ℝ) ≤ z.re) (h2 : z.re ≤ n + 1) :
    foldRe z = n + 1 / 2 + (z.re - (n + 1 / 2)) * ((nsq n z - 1 / 4) / z.im ^ 2) := by
  have hy : z.im ≠ 0 := z.im_ne_zero
  have key : cub (Int.fract z.re) =
      -((z.re - (n + 1 / 2)) * ((z.re - (n + 1 / 2)) ^ 2 - 1 / 4)) := by
    rcases h2.lt_or_eq with h | h
    · have hf : Int.fract z.re = z.re - n :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, n, by ring⟩
      rw [hf, cub]
      ring
    · have hf : Int.fract z.re = 0 :=
        Int.fract_eq_iff.mpr ⟨le_rfl, one_pos, n + 1, by rw [h]; push_cast; ring⟩
      rw [hf, cub, h]
      ring
  rw [foldRe, key, nsq]
  field_simp
  ring

/-- On `Dom` the folding map contracts each interval towards its centre. -/
theorem exists_contraction {n : ℤ} {z : ℍ} (h1 : (n : ℝ) ≤ z.re) (h2 : z.re ≤ n + 1)
    (h : 1 / 4 ≤ nsq n z) : ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
      foldRe z = n + 1 / 2 + (z.re - (n + 1 / 2)) * κ ∧ κ * z.im ^ 2 = nsq n z - 1 / 4 := by
  have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  refine ⟨(nsq n z - 1 / 4) / z.im ^ 2, div_nonneg (sub_nonneg.mpr h) hy.le, ?_, foldRe_eq h1 h2,
    div_mul_cancel₀ _ hy.ne'⟩
  rw [div_le_one hy]
  unfold nsq
  nlinarith

theorem mul_bounds {u κ : ℝ} (h1 : -(1 / 2) ≤ u) (h2 : u < 1 / 2) (h3 : 0 ≤ κ) (h4 : κ ≤ 1) :
    -(1 / 2) ≤ u * κ ∧ u * κ < 1 / 2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) h3]
  · rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]
      norm_num
    · nlinarith [mul_pos (sub_pos.mpr h2) h5]

/-- For a point of `Dom` over `[n, n + 1)` the value of `foldRe` lies in the same interval. This is
the real part of the folded point before the shift by `1/2`. -/
theorem floor_foldRe {n : ℤ} {z : ℍ} (h1 : (n : ℝ) ≤ z.re) (h2 : z.re < n + 1)
    (h : 1 / 4 ≤ nsq n z) : ⌊foldRe z⌋ = n := by
  obtain ⟨κ, k0, k1, k2, -⟩ := exists_contraction h1 h2.le h
  obtain ⟨b1, b2⟩ := mul_bounds (u := z.re - (n + 1 / 2)) (by linarith) (by linarith) k0 k1
  rw [Int.floor_eq_iff, k2]
  constructor <;> linarith

theorem im_eq_of_foldIm_eq {z z' : ℍ} (h : foldIm z = foldIm z') : z.im = z'.im := by
  have h1 := z.im_pos
  have h2 := z'.im_pos
  have e1 : foldIm z * (4 * z.im) = 4 * z.im ^ 2 - 1 := by
    unfold foldIm
    field_simp
  have e2 : foldIm z' * (4 * z'.im) = 4 * z'.im ^ 2 - 1 := by
    unfold foldIm
    field_simp
  rw [h] at e1
  have h3 : (z.im - z'.im) * (4 * z.im * z'.im + 1) = 0 := by
    linear_combination z.im * e2 - z'.im * e1
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · have := mul_pos (mul_pos four_pos h1) h2
    linarith

theorem eq_or_eq_neg_of_cubic {u u' y : ℝ} (hK : 0 ≤ u ^ 2 + y ^ 2 - 1 / 4)
    (hK' : 0 ≤ u' ^ 2 + y ^ 2 - 1 / 4)
    (h : u * (u ^ 2 + y ^ 2 - 1 / 4) = u' * (u' ^ 2 + y ^ 2 - 1 / 4)) :
    u' = u ∨ (u' = -u ∧ u ^ 2 + y ^ 2 = 1 / 4) := by
  have aux : ∀ a b : ℝ, 0 ≤ a ^ 2 + y ^ 2 - 1 / 4 →
      a * (a ^ 2 + y ^ 2 - 1 / 4) = b * (b ^ 2 + y ^ 2 - 1 / 4) → ¬a ^ 2 < b ^ 2 := by
    intro a b ha hab hlt
    have h1 : (a * (a ^ 2 + y ^ 2 - 1 / 4)) ^ 2 = (b * (b ^ 2 + y ^ 2 - 1 / 4)) ^ 2 := by rw [hab]
    rw [mul_pow, mul_pow] at h1
    have h2 : (a ^ 2 + y ^ 2 - 1 / 4) ^ 2 < (b ^ 2 + y ^ 2 - 1 / 4) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) ha two_ne_zero
    have h3 : 0 < b ^ 2 := (sq_nonneg a).trans_lt hlt
    have h4 := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg (a ^ 2 + y ^ 2 - 1 / 4))
    have h5 := mul_lt_mul_of_pos_left h2 h3
    linarith
  have h1 : u ^ 2 = u' ^ 2 :=
    le_antisymm (not_lt.mp (aux u' u hK' h.symm)) (not_lt.mp (aux u u' hK h))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
  · exact Or.inl h2.symm
  · have h3 : u' = -u := by linarith
    rw [h3] at h
    have h4 : u * (u ^ 2 + y ^ 2 - 1 / 4) = 0 := by linear_combination h / 2
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left
      rw [h3, h5, neg_zero]
    · exact Or.inr ⟨h3, by linarith⟩

/-- On `Dom` the folding map is injective, except that it folds each half circle. -/
theorem foldZ_inj {z z' : ℍ} (hz : z ∈ Dom) (hz' : z' ∈ Dom) (h : foldZ z = foldZ z') :
    z' = z ∨ ∃ n : ℤ, nsq n z = 1 / 4 ∧ z' = turn n • z := by
  have hre : foldRe z = foldRe z' := by
    have h1 : foldRe z - 1 / 2 = foldRe z' - 1 / 2 := congrArg Complex.re h
    linarith
  have hy : z.im = z'.im := im_eq_of_foldIm_eq (congrArg Complex.im h)
  have hn : ⌊z.re⌋ = ⌊z'.re⌋ := by
    rw [← floor_foldRe (Int.floor_le z.re) (Int.lt_floor_add_one z.re) (hz _), hre,
      floor_foldRe (Int.floor_le z'.re) (Int.lt_floor_add_one z'.re) (hz' _)]
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, n = ⌊z.re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ z.re := hn' ▸ Int.floor_le z.re
  have a2 : z.re ≤ n + 1 := hn' ▸ (Int.lt_floor_add_one z.re).le
  have a3 : (n : ℝ) ≤ z'.re := (hn'.trans hn) ▸ Int.floor_le z'.re
  have a4 : z'.re ≤ n + 1 := (hn'.trans hn) ▸ (Int.lt_floor_add_one z'.re).le
  obtain ⟨κ, -, -, k2, k3⟩ := exists_contraction a1 a2 (hz n)
  obtain ⟨κ', -, -, k2', k3'⟩ := exists_contraction a3 a4 (hz' n)
  have e1 : (z.re - (n + 1 / 2)) * κ = (z'.re - (n + 1 / 2)) * κ' := by linarith
  have b1 := hz n
  have b2 := hz' n
  unfold nsq at k3 k3' b1 b2
  rw [← hy] at k3' b2
  have e2 : (z.re - (n + 1 / 2)) * ((z.re - (n + 1 / 2)) ^ 2 + z.im ^ 2 - 1 / 4) =
      (z'.re - (n + 1 / 2)) * ((z'.re - (n + 1 / 2)) ^ 2 + z.im ^ 2 - 1 / 4) := by
    rw [← k3, ← k3']
    linear_combination z.im ^ 2 * e1
  rcases eq_or_eq_neg_of_cubic (by linarith) (by linarith) e2 with h1 | ⟨h1, h2⟩
  · exact Or.inl (UpperHalfPlane.ext_re_im (by linarith) hy.symm)
  · right
    have h3 : nsq n z = 1 / 4 := h2
    obtain ⟨h4, h5⟩ := turn_of_nsq_eq h3
    exact ⟨n, h3, UpperHalfPlane.ext_re_im (by linarith) (by rw [h5, hy])⟩

theorem exists_root_nonneg {y v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 4 ≤ u ^ 2 + y ^ 2 ∧
      u * (u ^ 2 + y ^ 2 - 1 / 4) = v * y ^ 2 := by
  have hm : 0 ≤ max 0 (1 / 4 - y ^ 2) := le_max_left _ _
  have h0 := Real.sqrt_nonneg (max 0 (1 / 4 - y ^ 2))
  have h1 : √(max 0 (1 / 4 - y ^ 2)) ^ 2 = max 0 (1 / 4 - y ^ 2) := Real.sq_sqrt hm
  have h2 : √(max 0 (1 / 4 - y ^ 2)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, max_le (by norm_num) (by linarith [sq_nonneg y])⟩
  have h3 : √(max 0 (1 / 4 - y ^ 2)) * (√(max 0 (1 / 4 - y ^ 2)) ^ 2 + y ^ 2 - 1 / 4) = 0 := by
    rcases le_total 0 (1 / 4 - y ^ 2) with h | h
    · rw [h1, max_eq_right h]
      ring
    · rw [max_eq_left h, Real.sqrt_zero, zero_mul]
  have hcont : ContinuousOn (fun a : ℝ => a * (a ^ 2 + y ^ 2 - 1 / 4))
      (Set.Icc √(max 0 (1 / 4 - y ^ 2)) (1 / 2)) := by fun_prop
  have hmem : v * y ^ 2 ∈ Set.Icc
      ((fun a : ℝ => a * (a ^ 2 + y ^ 2 - 1 / 4)) √(max 0 (1 / 4 - y ^ 2)))
      ((fun a : ℝ => a * (a ^ 2 + y ^ 2 - 1 / 4)) (1 / 2)) := by
    constructor
    · change _ * _ ≤ _
      rw [h3]
      exact mul_nonneg hv (sq_nonneg y)
    · change _ ≤ 1 / 2 * ((1 / 2) ^ 2 + y ^ 2 - 1 / 4)
      nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sq_nonneg y)]
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := intermediate_value_Icc h2 hcont hmem
  refine ⟨a, h0.trans ha0, ha1, ?_, ha⟩
  have h4 : √(max 0 (1 / 4 - y ^ 2)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h0 ha0 2
  have h5 : 1 / 4 - y ^ 2 ≤ max 0 (1 / 4 - y ^ 2) := le_max_right _ _
  linarith

theorem exists_root {y v : ℝ} (hv : -(1 / 2) ≤ v) (hv' : v ≤ 1 / 2) :
    ∃ u : ℝ, -(1 / 2) ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 4 ≤ u ^ 2 + y ^ 2 ∧
      u * (u ^ 2 + y ^ 2 - 1 / 4) = v * y ^ 2 := by
  rcases le_total 0 v with h | h
  · obtain ⟨u, h1, h2, h3, h4⟩ := exists_root_nonneg (y := y) h hv'
    exact ⟨u, by linarith, h2, h3, h4⟩
  · obtain ⟨u, h1, h2, h3, h4⟩ := exists_root_nonneg (y := y) (v := -v) (by linarith) (by linarith)
    refine ⟨-u, by linarith, by linarith, by rwa [neg_sq], ?_⟩
    rw [neg_sq]
    linear_combination -h4

/-- The folding map carries `Dom` onto the plane. -/
theorem exists_foldZ_eq (Z : ℂ) : ∃ z ∈ Dom, foldZ z = Z := by
  -- the height
  obtain ⟨y, hy, hyZ⟩ : ∃ y : ℝ, 0 < y ∧ y - 1 / (4 * y) = Z.im := by
    have hs : √(Z.im ^ 2 + 1) ^ 2 = Z.im ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have h1 : -Z.im < √(Z.im ^ 2 + 1) :=
      Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith)
    have hy : 0 < (Z.im + √(Z.im ^ 2 + 1)) / 2 := by linarith
    refine ⟨(Z.im + √(Z.im ^ 2 + 1)) / 2, hy, ?_⟩
    have h2 : 1 / (4 * ((Z.im + √(Z.im ^ 2 + 1)) / 2)) =
        (Z.im + √(Z.im ^ 2 + 1)) / 2 - Z.im := by
      rw [div_eq_iff (mul_pos four_pos hy).ne']
      linear_combination -hs
    rw [h2]
    ring
  -- the position over the interval
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊Z.re + 1 / 2⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ Z.re + 1 / 2 := hn ▸ Int.floor_le (Z.re + 1 / 2)
  have a2 : Z.re + 1 / 2 < n + 1 := hn ▸ Int.lt_floor_add_one (Z.re + 1 / 2)
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_root (y := y) (v := Z.re - n) (by linarith) (by linarith)
  let z : ℍ := ⟨⟨n + 1 / 2 + u, y⟩, hy⟩
  have hzr : z.re = n + 1 / 2 + u := rfl
  have hzi : z.im = y := rfl
  have hu : z.re - (n + 1 / 2) = u := by
    rw [hzr]
    ring
  have hN : nsq n z = u ^ 2 + y ^ 2 := by rw [nsq, hu, hzi]
  have b1 : (n : ℝ) ≤ z.re := by
    rw [hzr]
    linarith
  have b2 : z.re ≤ n + 1 := by
    rw [hzr]
    linarith
  refine ⟨z, mem_dom_of_strip b1 b2 (by rw [hN]; exact h3), Complex.ext ?_ ?_⟩
  · change foldRe z - 1 / 2 = Z.re
    rw [foldRe_eq b1 b2, hu, hN, hzi, ← mul_div_assoc, h4,
      mul_div_cancel_right₀ _ (pow_pos hy 2).ne']
    ring
  · change foldIm z = Z.im
    rw [foldIm, hzi, hyZ]

theorem foldRe_of_nsq_eq {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : foldRe z = n + 1 / 2 := by
  obtain ⟨h1, h2⟩ := strip_of_nsq_le h.le
  rw [foldRe_eq h1 h2, h]
  ring

theorem foldRe_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : foldRe (turn n • z) = foldRe z := by
  rw [foldRe_of_nsq_eq h, foldRe_of_nsq_eq (nsq_turn_of_eq h)]

theorem foldIm_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : foldIm (turn n • z) = foldIm z := by
  rw [foldIm, foldIm, (turn_of_nsq_eq h).2]

/-- The folding map identifies the two halves of each half circle. -/
theorem foldZ_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : foldZ (turn n • z) = foldZ z := by
  rw [foldZ, foldZ, foldRe_turn h, foldIm_turn h]

/-! ### The square root of `1 - exp (2 π i foldZ)` -/

/-- Its sign tells on which half of an interval the point lies. -/
def wave (z : ℍ) : ℝ := Real.sin (2 * Real.pi * z.re)

/-- The real part of `1 - exp (2 π i foldZ)`. -/
def zRe (z : ℍ) : ℝ :=
  1 + Real.exp (-(2 * Real.pi * foldIm z)) * Real.cos (2 * Real.pi * foldRe z)

/-- The imaginary part of `1 - exp (2 π i foldZ)`. -/
def zIm (z : ℍ) : ℝ := Real.exp (-(2 * Real.pi * foldIm z)) * Real.sin (2 * Real.pi * foldRe z)

/-- The absolute value of `1 - exp (2 π i foldZ)`. -/
def zMod (z : ℍ) : ℝ := √(zRe z ^ 2 + zIm z ^ 2)

/-- The real part of the square root. -/
def rootRe (z : ℍ) : ℝ := √((zMod z + zRe z) / 2)

/-- The absolute value of the imaginary part of the square root. -/
def rootAbs (z : ℍ) : ℝ := √((zMod z - zRe z) / 2)

/-- The imaginary part of the square root. -/
def rootIm (z : ℍ) : ℝ := if 0 ≤ wave z then rootAbs z else -rootAbs z

/-- On `Dom` this is a square root of `1 - exp (2 π i foldZ)`, see `root_sq`. -/
def root (z : ℍ) : ℂ := ⟨rootRe z, rootIm z⟩

theorem sin_shift (n : ℤ) (u : ℝ) :
    Real.sin (2 * Real.pi * (n + 1 / 2 + u)) = -Real.sin (2 * Real.pi * u) := by
  have h : 2 * Real.pi * (n + 1 / 2 + u) = 2 * Real.pi * u + Real.pi + n * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]

theorem cos_shift (n : ℤ) (u : ℝ) :
    Real.cos (2 * Real.pi * (n + 1 / 2 + u)) = -Real.cos (2 * Real.pi * u) := by
  have h : 2 * Real.pi * (n + 1 / 2 + u) = 2 * Real.pi * u + Real.pi + n * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

theorem sin_nonneg_of_half {u : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ 1 / 2) :
    0 ≤ Real.sin (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

theorem sin_nonpos_of_half {u : ℝ} (h1 : -(1 / 2) ≤ u) (h2 : u ≤ 0) :
    Real.sin (2 * Real.pi * u) ≤ 0 := by
  have h := sin_nonneg_of_half (u := -u) (by linarith) (by linarith)
  rw [mul_neg, Real.sin_neg] at h
  linarith

theorem sin_pos_of_half {u : ℝ} (h1 : 0 < u) (h2 : u < 1 / 2) : 0 < Real.sin (2 * Real.pi * u) := by
  have hpi := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

/-- On `Dom` the signs of `wave` and of `zIm` agree. -/
theorem wave_cases {z : ℍ} (hz : z ∈ Dom) :
    (0 ≤ wave z ∧ 0 ≤ zIm z) ∨ (wave z ≤ 0 ∧ zIm z ≤ 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊z.re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ z.re := hn ▸ Int.floor_le z.re
  have a2 : z.re < n + 1 := hn ▸ Int.lt_floor_add_one z.re
  obtain ⟨κ, k0, k1, k2, -⟩ := exists_contraction a1 a2.le (hz n)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z.re - (n + 1 / 2) := ⟨_, rfl⟩
  rw [← hu] at k2
  obtain ⟨b1, b2⟩ := mul_bounds (u := u) (by linarith) (by linarith) k0 k1
  have hw : wave z = -Real.sin (2 * Real.pi * u) := by
    rw [← sin_shift n u, wave, hu]
    congr 2
    ring
  have hs : zIm z = -(Real.exp (-(2 * Real.pi * foldIm z)) * Real.sin (2 * Real.pi * (u * κ))) := by
    rw [zIm, k2, sin_shift]
    ring
  have he : 0 ≤ Real.exp (-(2 * Real.pi * foldIm z)) := (Real.exp_pos _).le
  rcases le_total u 0 with h | h
  · left
    have h1 := sin_nonpos_of_half (u := u) (by linarith) h
    have h2 := sin_nonpos_of_half b1 (mul_nonpos_of_nonpos_of_nonneg h k0)
    rw [hw, hs]
    exact ⟨by linarith, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos he h2)⟩
  · right
    have h1 := sin_nonneg_of_half (u := u) h (by linarith)
    have h2 := sin_nonneg_of_half (mul_nonneg h k0) b2.le
    rw [hw, hs]
    exact ⟨by linarith, neg_nonpos.mpr (mul_nonneg he h2)⟩

theorem zMod_sq (z : ℍ) : zMod z ^ 2 = zRe z ^ 2 + zIm z ^ 2 := Real.sq_sqrt (by positivity)

theorem abs_zRe_le (z : ℍ) : |zRe z| ≤ zMod z :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem rootRe_sq (z : ℍ) : rootRe z ^ 2 = (zMod z + zRe z) / 2 := by
  have h := abs_le.mp (abs_zRe_le z)
  exact Real.sq_sqrt (by linarith [h.1])

theorem rootAbs_sq (z : ℍ) : rootAbs z ^ 2 = (zMod z - zRe z) / 2 := by
  have h := abs_le.mp (abs_zRe_le z)
  exact Real.sq_sqrt (by linarith [h.2])

theorem two_mul_rootRe_mul_rootAbs (z : ℍ) : 2 * rootRe z * rootAbs z = |zIm z| := by
  have h1 : 0 ≤ 2 * rootRe z * rootAbs z :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h2 : (2 * rootRe z * rootAbs z) ^ 2 = zIm z ^ 2 := by
    rw [mul_pow, mul_pow, rootRe_sq, rootAbs_sq]
    linear_combination zMod_sq z
  have h3 := (sq_eq_sq_iff_abs_eq_abs _ _).mp h2
  rwa [abs_of_nonneg h1] at h3

theorem rootAbs_eq_zero_of {z : ℍ} (h1 : zIm z = 0) (h2 : 0 ≤ zRe z) : rootAbs z = 0 := by
  have h3 : zMod z = zRe z := by
    rw [zMod, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h2]
  rw [rootAbs, h3, sub_self, zero_div, Real.sqrt_zero]

theorem rootRe_eq_zero_of {z : ℍ} (h1 : zIm z = 0) (h2 : zRe z ≤ 0) : rootRe z = 0 := by
  have h3 : zMod z = -zRe z := by
    rw [zMod, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos h2]
  rw [rootRe, h3, neg_add_cancel, zero_div, Real.sqrt_zero]

theorem foldIm_nonneg {z : ℍ} (h : 1 / 4 ≤ z.im ^ 2) : 0 ≤ foldIm z := by
  have hy := z.im_pos
  rw [foldIm, sub_nonneg, div_le_iff₀ (mul_pos four_pos hy)]
  nlinarith

theorem foldIm_nonpos {z : ℍ} (h : z.im ^ 2 ≤ 1 / 4) : foldIm z ≤ 0 := by
  have hy := z.im_pos
  rw [foldIm, sub_nonpos, le_div_iff₀ (mul_pos four_pos hy)]
  nlinarith

/-- On `Dom` the imaginary part of the root vanishes where `wave` vanishes. So it is continuous. -/
theorem rootAbs_eq_zero {z : ℍ} (hz : z ∈ Dom) (h : wave z = 0) : rootAbs z = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊z.re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ z.re := hn ▸ Int.floor_le z.re
  have a2 : z.re < n + 1 := hn ▸ Int.lt_floor_add_one z.re
  obtain ⟨κ, k0, k1, k2, k3⟩ := exists_contraction a1 a2.le (hz n)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z.re - (n + 1 / 2) := ⟨_, rfl⟩
  have hN : nsq n z = u ^ 2 + z.im ^ 2 := by rw [nsq, hu]
  rw [← hu] at k2
  rw [hN] at k3
  have hy : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  have hw : Real.sin (2 * Real.pi * u) = 0 := by
    have h1 : wave z = -Real.sin (2 * Real.pi * u) := by
      rw [← sin_shift n u, wave, hu]
      congr 2
      ring
    linarith
  have he := Real.exp_pos (-(2 * Real.pi * foldIm z))
  have hcases : u = 0 ∨ u = -(1 / 2) := by
    rcases lt_trichotomy u 0 with h1 | h1 | h1
    · right
      by_contra h2
      have h3 : -(1 / 2) < u := lt_of_le_of_ne (by linarith) (Ne.symm h2)
      have h4 := sin_pos_of_half (u := -u) (by linarith) (by linarith)
      rw [mul_neg, Real.sin_neg, hw] at h4
      linarith
    · exact Or.inl h1
    · have h4 := sin_pos_of_half (u := u) h1 (by linarith)
      linarith
  rcases hcases with h1 | h1
  · -- the middle of the interval
    rw [h1, zero_mul] at k2
    have hs := sin_shift n 0
    have hc := cos_shift n 0
    rw [mul_zero, Real.sin_zero, neg_zero] at hs
    rw [mul_zero, Real.cos_zero] at hc
    have hY : 0 ≤ foldIm z := by
      refine foldIm_nonneg ?_
      rw [h1] at k3
      nlinarith [mul_nonneg k0 hy.le]
    refine rootAbs_eq_zero_of ?_ ?_
    · rw [zIm, k2, hs, mul_zero]
    · rw [zRe, k2, hc]
      have h2 : Real.exp (-(2 * Real.pi * foldIm z)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg (mul_pos two_pos Real.pi_pos).le hY
        linarith
      linarith
  · -- the end of the interval
    have h2 : κ = 1 := by
      rw [h1] at k3
      have h3 : (κ - 1) * z.im ^ 2 = 0 := by linear_combination k3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · exact absurd h4 hy.ne'
    rw [h1, h2, mul_one] at k2
    have e : 2 * Real.pi * -(1 / 2) = -Real.pi := by ring
    have hs := sin_shift n (-(1 / 2))
    have hc := cos_shift n (-(1 / 2))
    rw [e, Real.sin_neg, Real.sin_pi, neg_zero, neg_zero] at hs
    rw [e, Real.cos_neg, Real.cos_pi, neg_neg] at hc
    refine rootAbs_eq_zero_of ?_ ?_
    · rw [zIm, k2, hs, mul_zero]
    · rw [zRe, k2, hc]
      linarith

theorem rootIm_sq (z : ℍ) : rootIm z ^ 2 = rootAbs z ^ 2 := by
  unfold rootIm
  split_ifs
  · rfl
  · exact neg_sq _

theorem two_mul_rootRe_mul_rootIm {z : ℍ} (hz : z ∈ Dom) :
    2 * rootRe z * rootIm z = zIm z := by
  have h := two_mul_rootRe_mul_rootAbs z
  rcases wave_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [rootIm, ite_eq_left h1, h, abs_of_nonneg h2]
  · rw [abs_of_nonpos h2] at h
    rcases h1.eq_or_lt with h3 | h3
    · have h4 := rootAbs_eq_zero hz h3
      rw [h4, mul_zero] at h
      rw [rootIm, ite_eq_left h3.ge, h4, mul_zero]
      linarith
    · rw [rootIm, ite_eq_right (not_le.mpr h3)]
      linarith

theorem root_sq {z : ℍ} (hz : z ∈ Dom) :
    root z ^ 2 = 1 - Complex.exp (2 * Real.pi * Complex.I * foldZ z) := by
  have e : 2 * Real.pi * Complex.I * foldZ z =
      ⟨-(2 * Real.pi * foldIm z), 2 * Real.pi * foldRe z - Real.pi⟩ := by
    apply Complex.ext
    · simp [foldZ]
    · simp [foldZ]
      ring
  have h1 : (Complex.exp (2 * Real.pi * Complex.I * foldZ z)).re = 1 - zRe z := by
    rw [e, Complex.exp_re, Real.cos_sub_pi, zRe]
    ring
  have h2 : (Complex.exp (2 * Real.pi * Complex.I * foldZ z)).im = -zIm z := by
    rw [e, Complex.exp_im, Real.sin_sub_pi, zIm]
    ring
  rw [sq]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.sub_re, Complex.one_re, h1]
    change rootRe z * rootRe z - rootIm z * rootIm z = 1 - (1 - zRe z)
    linear_combination rootRe_sq z - rootIm_sq z - rootAbs_sq z
  · rw [Complex.mul_im, Complex.sub_im, Complex.one_im, h2]
    change rootRe z * rootIm z + rootIm z * rootRe z = 0 - -zIm z
    linear_combination two_mul_rootRe_mul_rootIm hz

theorem wave_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : wave (turn n • z) = -wave z := by
  rw [wave, wave, (turn_of_nsq_eq h).1]
  have e : 2 * Real.pi * (2 * n + 1 - z.re) =
      -(2 * Real.pi * z.re) + ((2 * n + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Under the folding of a half circle the root changes its sign. -/
theorem root_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : root (turn n • z) = -root z := by
  obtain ⟨s1, s2⟩ := strip_of_nsq_le h.le
  have hz : z ∈ Dom := mem_dom_of_strip s1 s2 h.ge
  have e1 : zRe (turn n • z) = zRe z := by rw [zRe, zRe, foldRe_turn h, foldIm_turn h]
  have e2 : zIm (turn n • z) = zIm z := by rw [zIm, zIm, foldRe_turn h, foldIm_turn h]
  have e3 : zMod (turn n • z) = zMod z := by rw [zMod, zMod, e1, e2]
  have e4 : rootRe (turn n • z) = rootRe z := by rw [rootRe, rootRe, e1, e3]
  have e5 : rootAbs (turn n • z) = rootAbs z := by rw [rootAbs, rootAbs, e1, e3]
  have hR : foldRe z = n + 1 / 2 + 0 := by rw [foldRe_of_nsq_eq h, add_zero]
  have h0 : rootRe z = 0 := by
    refine rootRe_eq_zero_of ?_ ?_
    · rw [zIm, hR, sin_shift, mul_zero, Real.sin_zero, neg_zero, mul_zero]
    · rw [zRe, hR, cos_shift, mul_zero, Real.cos_zero]
      have h1 : foldIm z ≤ 0 := by
        refine foldIm_nonpos ?_
        rw [nsq] at h
        linarith [sq_nonneg (z.re - (n + 1 / 2))]
      have h2 : 1 ≤ Real.exp (-(2 * Real.pi * foldIm z)) := by
        rw [Real.one_le_exp_iff]
        have := mul_nonneg (mul_pos two_pos Real.pi_pos).le (neg_nonneg.mpr h1)
        linarith
      linarith
  apply Complex.ext
  · change rootRe (turn n • z) = -rootRe z
    rw [e4, h0, neg_zero]
  · change rootIm (turn n • z) = -rootIm z
    rw [rootIm, rootIm, wave_turn h, e5]
    rcases lt_trichotomy (wave z) 0 with h1 | h1 | h1
    · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr h1), neg_neg]
    · rw [rootAbs_eq_zero hz h1, neg_zero, ite_self, ite_self, neg_zero]
    · rw [ite_eq_right (by linarith), ite_eq_left h1.le]

theorem continuous_wave : Continuous wave :=
  Real.continuous_sin.comp (continuous_const.mul UpperHalfPlane.continuous_re)

theorem continuous_zRe : Continuous zRe :=
  continuous_const.add ((Real.continuous_exp.comp (continuous_const.mul continuous_foldIm).neg).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_foldRe)))

theorem continuous_zIm : Continuous zIm :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_foldIm).neg).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_foldRe))

theorem continuous_zMod : Continuous zMod :=
  ((continuous_zRe.pow 2).add (continuous_zIm.pow 2)).sqrt

theorem continuous_rootRe : Continuous rootRe :=
  ((continuous_zMod.add continuous_zRe).div_const 2).sqrt

theorem continuous_rootAbs : Continuous rootAbs :=
  ((continuous_zMod.sub continuous_zRe).div_const 2).sqrt

theorem continuous_rootIm : Continuous fun z : Dom => rootIm z.1 := by
  unfold rootIm
  refine Continuous.if_le (continuous_rootAbs.comp continuous_subtypeVal)
    (continuous_rootAbs.comp continuous_subtypeVal).neg continuous_const
    (continuous_wave.comp continuous_subtypeVal) fun z hz => ?_
  rw [rootAbs_eq_zero z.2 hz.symm, neg_zero]

theorem continuous_root : Continuous fun z : Dom => root z.1 := by
  have h : (fun z : Dom => root z.1) =
      fun z : Dom => (rootRe z.1 : ℂ) + (rootIm z.1 : ℂ) * Complex.I :=
    funext fun z => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_rootRe.comp continuous_subtypeVal)).add
    ((Complex.continuous_ofReal.comp continuous_rootIm).mul continuous_const)

/-! ### The square root of `sin (π foldZ)` -/

/-- A square root of `sin (π foldZ)` on `Dom`. -/
def rootW (z : ℍ) : ℂ :=
  (1 + Complex.I) / 2 * Complex.exp (-(Complex.I * Real.pi * foldZ z) / 2) * root z

theorem rootW_sq {z : ℍ} (hz : z ∈ Dom) : rootW z ^ 2 = Complex.sin (Real.pi * foldZ z) := by
  have hA : Complex.exp (-(Complex.I * Real.pi * foldZ z) / 2) ^ 2 =
      Complex.exp (-(Real.pi * foldZ z) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hB : Complex.exp (2 * Real.pi * Complex.I * foldZ z) =
      Complex.exp (Real.pi * foldZ z * Complex.I) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hAB : Complex.exp (-(Real.pi * foldZ z) * Complex.I) *
      Complex.exp (Real.pi * foldZ z * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [rootW, mul_pow, mul_pow, hA, root_sq hz, hB, Complex.sin]
  generalize Complex.exp (-(Real.pi * foldZ z) * Complex.I) = A at hAB ⊢
  generalize Complex.exp (Real.pi * foldZ z * Complex.I) = B at hAB ⊢
  linear_combination A * (1 - B ^ 2) / 4 * hI - Complex.I / 2 * B * hAB

theorem rootW_turn {n : ℤ} {z : ℍ} (h : nsq n z = 1 / 4) : rootW (turn n • z) = -rootW z := by
  rw [rootW, rootW, foldZ_turn h, root_turn h, mul_neg]

theorem continuous_rootW : Continuous fun z : Dom => rootW z.1 := by
  have h1 : Continuous fun z : Dom => foldZ z.1 := continuous_foldZ.comp continuous_subtypeVal
  unfold rootW
  exact (continuous_const.mul (Complex.continuous_exp.comp
    ((continuous_const.mul h1).neg.div_const 2))).mul continuous_root

/-- The root vanishes on `Dom` only at the tops of the half circles. -/
theorem exists_of_rootW_eq_zero {z : ℍ} (hz : z ∈ Dom) (h : rootW z = 0) :
    ∃ n : ℤ, nsq n z = 1 / 4 ∧ turn n • z = z := by
  have h1 : Complex.sin (Real.pi * foldZ z) = 0 := by rw [← rootW_sq hz, h, zero_pow two_ne_zero]
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h1
  have h2 : foldZ z = m := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
    rw [hm, mul_comm]
  have h3 : foldRe z - 1 / 2 = m := by
    have := congrArg Complex.re h2
    rwa [Complex.intCast_re] at this
  have h4 : foldIm z = 0 := by
    have := congrArg Complex.im h2
    rwa [Complex.intCast_im] at this
  have hy := z.im_pos
  have h5 : z.im ^ 2 = 1 / 4 := by
    rw [foldIm, sub_eq_zero, eq_div_iff (mul_pos four_pos hy).ne'] at h4
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊z.re⌋ := ⟨_, rfl⟩
  have a1 : (n : ℝ) ≤ z.re := hn ▸ Int.floor_le z.re
  have a2 : z.re < n + 1 := hn ▸ Int.lt_floor_add_one z.re
  have h6 : m = n := by
    rw [← floor_foldRe a1 a2 (hz n), eq_comm, Int.floor_eq_iff]
    constructor <;> linarith
  subst h6
  obtain ⟨κ, -, -, k2, k3⟩ := exists_contraction a1 a2.le (hz m)
  have h7 : (z.re - (m + 1 / 2)) * κ = 0 := by linarith
  have h8 : z.re - (m + 1 / 2) = 0 := by
    rcases mul_eq_zero.mp h7 with h9 | h9
    · exact h9
    · rw [h9, zero_mul, nsq, h5] at k3
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have h9 : nsq m z = 1 / 4 := by
    rw [nsq, h8, h5]
    norm_num
  obtain ⟨t1, t2⟩ := turn_of_nsq_eq h9
  exact ⟨m, h9, UpperHalfPlane.ext_re_im (by linarith) t2⟩

/-! ### Properness -/

theorem isCompact_box {a b c d : ℝ} (hc : 0 < c) :
    IsCompact {z : ℍ | (a ≤ z.re ∧ z.re ≤ b) ∧ c ≤ z.im ∧ z.im ≤ d} := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  have h : UpperHalfPlane.coe '' {z : ℍ | (a ≤ z.re ∧ z.re ≤ b) ∧ c ≤ z.im ∧ z.im ≤ d} =
      Set.Icc a b ×ℂ Set.Icc c d := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hc.trans_le hw.2.1⟩, hw, rfl⟩
  rw [h]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- The part of `Dom` over a compact set of the plane is compact. -/
theorem isCompact_foldZ {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {z : ℍ | z ∈ Dom ∧ foldZ z ∈ K} := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine (isCompact_box (a := -(R + 2)) (b := R + 2) (c := 1 / (4 * (2 * R + 1))) (d := R + 1)
    (by positivity)).of_isClosed_subset
    (isClosed_dom.inter (hK.isClosed.preimage continuous_foldZ)) ?_
  rintro z ⟨hz, hzK⟩
  have h1 : |foldRe z - 1 / 2| ≤ R := (Complex.abs_re_le_norm (foldZ z)).trans (hKR _ hzK)
  have h2 : |foldIm z| ≤ R := (Complex.abs_im_le_norm (foldZ z)).trans (hKR _ hzK)
  rw [abs_le] at h1 h2
  have hy := z.im_pos
  have e1 : foldIm z * (4 * z.im) = 4 * z.im ^ 2 - 1 := by
    unfold foldIm
    field_simp
  have h3 : z.im ≤ R + 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_right h2.2 (mul_pos four_pos hy).le]
  have h4 : 1 / (4 * (2 * R + 1)) ≤ z.im := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2.1 (mul_pos four_pos hy).le]
  obtain ⟨κ, k0, k1, k2, -⟩ :=
    exists_contraction (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le (hz _)
  have a1 := Int.floor_le z.re
  have a2 := Int.lt_floor_add_one z.re
  obtain ⟨b1, b2⟩ := mul_bounds (u := z.re - (⌊z.re⌋ + 1 / 2)) (by linarith) (by linarith) k0 k1
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h4, h3⟩

end LochNessFiniteQuotients.HalfPlane

end
