/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Isometries of `L ^ r` keep disjoint supports

The functions here have real or complex values. Two functions `u` and `v` in `L ^ r`, `0 < r`,
`r ≠ 2`, have disjoint supports if and only if

  `‖u + v‖ ^ r + ‖u - v‖ ^ r = 2 (‖u‖ ^ r + ‖v‖ ^ r)`   (`isApart_iff`).

So a real linear isometry of `L ^ r` keeps disjoint supports (`IsApart.map`). This is the first step
in the theorem of S. Banach and J. Lamperti on the form of these isometries (J. Lamperti, *On the
isometries of certain function-spaces*, Pacific J. Math. 8 (1958)). The rest of that theorem is not
used here.

The file also has the restriction `cut` of a function in `L ^ r` to a measurable set.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### Two numbers -/

theorem rpow_eq_mul {t : ℝ} (ht : 0 < t) (s : ℝ) : t ^ s = t ^ (s - 1) * t := by
  rw [← Real.rpow_add_one ht.ne', sub_add_cancel]

theorem rpow_add_lt {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 < s) :
    a ^ s + b ^ s < (a + b) ^ s := by
  have h0 : 0 < s - 1 := sub_pos.2 hs
  rw [rpow_eq_mul ha, rpow_eq_mul hb, rpow_eq_mul (add_pos ha hb), mul_add]
  exact add_lt_add
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ha.le (lt_add_of_pos_right a hb) h0) ha)
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hb.le (lt_add_of_pos_left b ha) h0) hb)

theorem lt_rpow_add {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s < 1) :
    (a + b) ^ s < a ^ s + b ^ s := by
  have h0 : s - 1 < 0 := sub_neg.2 hs
  rw [rpow_eq_mul ha, rpow_eq_mul hb, rpow_eq_mul (add_pos ha hb), mul_add]
  exact add_lt_add
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg ha (lt_add_of_pos_right a hb) h0) ha)
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hb (lt_add_of_pos_left b ha) h0) hb)

section Numbers

variable {𝕜 : Type*} [RCLike 𝕜]

theorem norm_rpow_eq_sq (a : 𝕜) (r : ℝ) : ‖a‖ ^ r = (‖a‖ ^ 2) ^ (r / 2) := by
  have h : ‖a‖ ^ 2 = ‖a‖ ^ (2 : ℝ) := (Real.rpow_two ‖a‖).symm
  rw [h, ← Real.rpow_mul (norm_nonneg a)]
  congr 1
  ring

/-- The square of the length of `a` is the mean of the squares for `a + b` and `a - b`, up to the
square of the length of `b`. -/
theorem sq_add_sq_eq (a b : 𝕜) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 / 2 * ‖a + b‖ ^ 2 + 1 / 2 * ‖a - b‖ ^ 2 := by
  have h : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    parallelogram_law_with_norm 𝕜 a b
  linarith

/-- The difference of the two sides for two numbers. -/
noncomputable def gap (r : ℝ) (a b : 𝕜) : ℝ :=
  ‖a + b‖ ^ r + ‖a - b‖ ^ r - 2 * (‖a‖ ^ r + ‖b‖ ^ r)

theorem gap_eq_zero {r : ℝ} {a b : 𝕜} (hr : 0 < r) (h : a = 0 ∨ b = 0) : gap r a b = 0 := by
  rcases h with rfl | rfl
  · rw [gap, zero_add, zero_sub, norm_neg, norm_zero, Real.zero_rpow hr.ne']
    ring
  · rw [gap, add_zero, sub_zero, norm_zero, Real.zero_rpow hr.ne']
    ring

theorem gap_pos {r : ℝ} {a b : 𝕜} (hr : 2 < r) (ha : a ≠ 0) (hb : b ≠ 0) : 0 < gap r a b := by
  have hs : 1 < r / 2 := by linarith
  have h1 := (convexOn_rpow hs.le).2 (Set.mem_Ici.2 (sq_nonneg ‖a + b‖))
    (Set.mem_Ici.2 (sq_nonneg ‖a - b‖)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h2 : (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (r / 2) ≤
      1 / 2 * (‖a + b‖ ^ 2) ^ (r / 2) + 1 / 2 * (‖a - b‖ ^ 2) ^ (r / 2) := by
    rw [sq_add_sq_eq]
    exact h1
  have h3 := rpow_add_lt (pow_pos (norm_pos_iff.2 ha) 2) (pow_pos (norm_pos_iff.2 hb) 2) hs
  rw [gap, norm_rpow_eq_sq (a + b), norm_rpow_eq_sq (a - b), norm_rpow_eq_sq a, norm_rpow_eq_sq b]
  linarith

theorem gap_neg {r : ℝ} {a b : 𝕜} (hr : 0 < r) (h2 : r < 2) (ha : a ≠ 0) (hb : b ≠ 0) :
    gap r a b < 0 := by
  have hs : r / 2 < 1 := by linarith
  have h1 := (Real.concaveOn_rpow (by linarith : 0 ≤ r / 2) hs.le).2
    (Set.mem_Ici.2 (sq_nonneg ‖a + b‖)) (Set.mem_Ici.2 (sq_nonneg ‖a - b‖))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h3 : 1 / 2 * (‖a + b‖ ^ 2) ^ (r / 2) + 1 / 2 * (‖a - b‖ ^ 2) ^ (r / 2) ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (r / 2) := by
    rw [sq_add_sq_eq]
    exact h1
  have h4 := lt_rpow_add (pow_pos (norm_pos_iff.2 ha) 2) (pow_pos (norm_pos_iff.2 hb) 2) hs
  rw [gap, norm_rpow_eq_sq (a + b), norm_rpow_eq_sq (a - b), norm_rpow_eq_sq a, norm_rpow_eq_sq b]
  linarith

variable (𝕜) in
theorem exists_sign {r : ℝ} (hr : 0 < r) (h2 : r ≠ 2) :
    ∃ σ : ℝ, ∀ a b : 𝕜, 0 ≤ σ * gap r a b ∧ (σ * gap r a b = 0 → a = 0 ∨ b = 0) := by
  rcases lt_or_gt_of_ne h2 with h | h
  · refine ⟨-1, fun a b => ?_⟩
    by_cases hab : a = 0 ∨ b = 0
    · rw [gap_eq_zero hr hab, mul_zero]
      exact ⟨le_rfl, fun _ => hab⟩
    · have g := gap_neg hr h (fun e => hab (Or.inl e)) (fun e => hab (Or.inr e))
      exact ⟨by linarith, fun e => absurd e (by linarith : 0 < -1 * gap r a b).ne'⟩
  · refine ⟨1, fun a b => ?_⟩
    by_cases hab : a = 0 ∨ b = 0
    · rw [gap_eq_zero hr hab, mul_zero]
      exact ⟨le_rfl, fun _ => hab⟩
    · have g := gap_pos h (fun e => hab (Or.inl e)) (fun e => hab (Or.inr e))
      exact ⟨by linarith, fun e => absurd e (by linarith : 0 < 1 * gap r a b).ne'⟩

end Numbers

/-! ### Norms in `L ^ r` -/

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {m : Measure X} {r : ℝ}

theorem ofReal_ne_zero' (hr : 0 < r) : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'

theorem integrable_norm_rpow (hr : 0 < r) (u : Lp 𝕜 (ENNReal.ofReal r) m) :
    Integrable (fun x => ‖u x‖ ^ r) m := by
  have h := (Lp.memLp u).integrable_norm_rpow (ofReal_ne_zero' hr) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hr.le] at h

theorem norm_rpow_eq_integral (hr : 0 < r) (u : Lp 𝕜 (ENNReal.ofReal r) m) :
    ‖u‖ ^ r = ∫ x, ‖u x‖ ^ r ∂m := by
  have h1 : 0 ≤ ∫ x, ‖u x‖ ^ r ∂m := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) r
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (ofReal_ne_zero' hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h1 _), Real.rpow_inv_rpow h1 hr.ne']

theorem enorm_rpow_eq_lintegral (hr : 0 < r) (u : Lp 𝕜 (ENNReal.ofReal r) m) :
    ‖u‖ₑ ^ r = ∫⁻ x, ‖u x‖ₑ ^ r ∂m := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_ne_zero' hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le, one_div, ENNReal.rpow_inv_rpow hr.ne']
  exact (Lp.aestronglyMeasurable u)

/-! ### Disjoint supports -/

/-- The supports of `u` and `v` are disjoint, up to a null set. -/
def IsApart (m : Measure X) (u v : X → 𝕜) : Prop := ∀ᵐ x ∂m, u x = 0 ∨ v x = 0

theorem IsApart.symm {u v : X → 𝕜} (h : IsApart m u v) : IsApart m v u := h.mono fun _ => Or.symm

/-! ### Restriction to a set -/

/-- The function `f` on `A`, and `0` outside of `A`. -/
noncomputable def cut {A : Set X} (hA : MeasurableSet A) (f : Lp 𝕜 (ENNReal.ofReal r) m) :
    Lp 𝕜 (ENNReal.ofReal r) m :=
  ((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f)

theorem ae_cut {A : Set X} (hA : MeasurableSet A) (f : Lp 𝕜 (ENNReal.ofReal r) m) :
    ∀ᵐ x ∂m, (x ∈ A → cut hA f x = f x) ∧ (x ∉ A → cut hA f x = 0) := by
  have h : ⇑(cut hA f) =ᵐ[m] A.indicator f := MemLp.coeFn_toLp _
  filter_upwards [h] with x hx
  rw [hx]
  exact ⟨fun h => Set.indicator_of_mem h _, fun h => Set.indicator_of_notMem h _⟩

theorem cut_add_cut_compl {A : Set X} (hA : MeasurableSet A) (f : Lp 𝕜 (ENNReal.ofReal r) m) :
    cut hA f + cut hA.compl f = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (cut hA f) (cut hA.compl f), ae_cut hA f, ae_cut hA.compl f]
    with x h1 h2 h3
  rw [h1, Pi.add_apply]
  by_cases hx : x ∈ A
  · rw [h2.1 hx, h3.2 (Set.notMem_compl_iff.2 hx), add_zero]
  · rw [h2.2 hx, h3.1 hx, zero_add]

theorem isApart_cut_compl {A : Set X} (hA : MeasurableSet A) (f g : Lp 𝕜 (ENNReal.ofReal r) m) :
    IsApart m (cut hA f) (cut hA.compl g) := by
  filter_upwards [ae_cut hA f, ae_cut hA.compl g] with x h1 h2
  by_cases hx : x ∈ A
  · exact Or.inr (h2.2 (Set.notMem_compl_iff.2 hx))
  · exact Or.inl (h1.2 hx)

theorem enorm_cut_rpow (hr : 0 < r) {A : Set X} (hA : MeasurableSet A)
    (f : Lp 𝕜 (ENNReal.ofReal r) m) : ‖cut hA f‖ₑ ^ r = ∫⁻ x in A, ‖f x‖ₑ ^ r ∂m := by
  rw [enorm_rpow_eq_lintegral hr, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_cut hA f] with x h
  by_cases hx : x ∈ A
  · rw [h.1 hx, Set.indicator_of_mem hx]
  · rw [h.2 hx, Set.indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos hr]

/-! ### Disjoint supports and norms -/

theorem integral_gap (hr : 0 < r) (u v : Lp 𝕜 (ENNReal.ofReal r) m) :
    Integrable (fun x => gap r (u x) (v x)) m ∧
      ∫ x, gap r (u x) (v x) ∂m = ‖u + v‖ ^ r + ‖u - v‖ ^ r - 2 * (‖u‖ ^ r + ‖v‖ ^ r) := by
  have e1 : (fun x => ‖(u + v : Lp 𝕜 (ENNReal.ofReal r) m) x‖ ^ r) =ᵐ[m]
      fun x => ‖u x + v x‖ ^ r := by
    filter_upwards [Lp.coeFn_add u v] with x h
    rw [h, Pi.add_apply]
  have e2 : (fun x => ‖(u - v : Lp 𝕜 (ENNReal.ofReal r) m) x‖ ^ r) =ᵐ[m]
      fun x => ‖u x - v x‖ ^ r := by
    filter_upwards [Lp.coeFn_sub u v] with x h
    rw [h, Pi.sub_apply]
  have i1 : Integrable (fun x => ‖u x + v x‖ ^ r) m := (integrable_norm_rpow hr (u + v)).congr e1
  have i2 : Integrable (fun x => ‖u x - v x‖ ^ r) m := (integrable_norm_rpow hr (u - v)).congr e2
  have i3 := integrable_norm_rpow hr u
  have i4 := integrable_norm_rpow hr v
  have k1 : ∫ x, (‖u x + v x‖ ^ r + ‖u x - v x‖ ^ r) ∂m =
      ∫ x, ‖u x + v x‖ ^ r ∂m + ∫ x, ‖u x - v x‖ ^ r ∂m := integral_add i1 i2
  have k2 : ∫ x, 2 * (‖u x‖ ^ r + ‖v x‖ ^ r) ∂m =
      2 * (∫ x, ‖u x‖ ^ r ∂m + ∫ x, ‖v x‖ ^ r ∂m) := by
    rw [integral_const_mul, integral_add i3 i4]
  have k3 : ∫ x, gap r (u x) (v x) ∂m = ∫ x, (‖u x + v x‖ ^ r + ‖u x - v x‖ ^ r) ∂m -
      ∫ x, 2 * (‖u x‖ ^ r + ‖v x‖ ^ r) ∂m := integral_sub (i1.add i2) ((i3.add i4).const_mul 2)
  refine ⟨(i1.add i2).sub ((i3.add i4).const_mul 2), ?_⟩
  rw [k3, k1, k2, norm_rpow_eq_integral hr (u + v), norm_rpow_eq_integral hr (u - v),
    norm_rpow_eq_integral hr u, norm_rpow_eq_integral hr v, integral_congr_ae e1,
    integral_congr_ae e2]

/-- **Disjoint supports are a matter of norms** if the exponent is not 2. -/
theorem isApart_iff (hr : 0 < r) (h2 : r ≠ 2) (u v : Lp 𝕜 (ENNReal.ofReal r) m) :
    IsApart m u v ↔ ‖u + v‖ ^ r + ‖u - v‖ ^ r = 2 * (‖u‖ ^ r + ‖v‖ ^ r) := by
  obtain ⟨i, hi⟩ := integral_gap hr u v
  constructor
  · intro h
    have h0 : ∫ x, gap r (u x) (v x) ∂m = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero X ℝ)
      filter_upwards [h] with x hx
      exact gap_eq_zero hr hx
    rw [h0] at hi
    exact (sub_eq_zero.1 hi.symm)
  · intro h
    obtain ⟨σ, hσ⟩ := exists_sign 𝕜 hr h2
    have h1 : ∫ x, σ * gap r (u x) (v x) ∂m = 0 := by
      rw [integral_const_mul, hi, h, sub_self, mul_zero]
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x => (hσ (u x) (v x)).1) (i.const_mul σ)).1 h1
    filter_upwards [h3] with x hx
    exact (hσ _ _).2 hx

variable [Fact (1 ≤ ENNReal.ofReal r)]

/-- **Linear isometries of `L ^ r` keep disjoint supports** if `r ≠ 2`. For complex functions it is
enough that the isometry is real linear. -/
theorem IsApart.map {u v : Lp 𝕜 (ENNReal.ofReal r) m} (h : IsApart m u v) (hr : 0 < r)
    (h2 : r ≠ 2) (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m) :
    IsApart m (π u) (π v) := by
  rw [isApart_iff hr h2] at h ⊢
  rw [← map_add π, ← map_sub π, π.norm_map, π.norm_map, π.norm_map, π.norm_map]
  exact h

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
