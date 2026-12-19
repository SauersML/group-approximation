/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Pack
public import HyperbolicLatticeCouplings.Taut.Lr.Power
public import Mathlib.Analysis.Normed.Affine.MazurUlam

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The maps of S. Mazur between `L ^ r` and `L ^ 2`

For functions with values in a Hilbert space the map `f ↦ ‖f‖ ^ (r / 2 - 1) f` from `L ^ r` to
`L ^ 2` is a bijection (`toTwo`, with the inverse `ofTwo`). It is uniformly continuous on balls, and
so is its inverse (`norm_toTwo_sub_sq_le`, `norm_ofTwo_sub_rpow_le`). S. Mazur used these maps in
1929.

Let a group act on `L ^ r` by linear isometries that move the norms of the values by an action on
the space that preserves the measure. Then the maps carry it to an action on `L ^ 2` by linear
isometries (`onTwo`). This is the way of U. Bader, A. Furman, T. Gelander and N. Monod (2007) to use
property (T) for actions on `L ^ r`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### The map at one point -/

section Point

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α θ : ℝ}

/-- The vector with the direction of `x` and with the norm `‖x‖ ^ α`. -/
def pw (α : ℝ) (x : F) : F := ‖x‖ ^ (α - 1) • x

theorem norm_pw (hα : 0 < α) (x : F) : ‖pw α x‖ = ‖x‖ ^ α := by
  rw [pw, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    rpow_sub_one_mul_self (norm_nonneg _) hα]

theorem pw_zero : pw α (0 : F) = 0 := smul_zero _

theorem pw_pw (hα : 0 < α) (hθ : α * θ = 1) (x : F) : pw θ (pw α x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [pw_zero, pw_zero]
  have h1 : pw θ (pw α x) = ‖pw α x‖ ^ (θ - 1) • ‖x‖ ^ (α - 1) • x := rfl
  have h2 : α * (θ - 1) + (α - 1) = 0 := by linarith
  rw [h1, norm_pw hα, ← Real.rpow_mul (norm_nonneg _), smul_smul,
    ← Real.rpow_add (norm_pos_iff.2 hx), h2, Real.rpow_zero, one_smul]

theorem pw_sub_pw (x y : F) : pw α x - pw α y =
    ‖x‖ ^ (α - 1) • (x - y) + (‖x‖ ^ (α - 1) - ‖y‖ ^ (α - 1)) • y := by
  rw [pw, pw, smul_sub, sub_smul]
  abel

theorem norm_pw_sub_le_add (x y : F) : ‖pw α x - pw α y‖ ≤
    ‖x‖ ^ (α - 1) * ‖x - y‖ + |‖x‖ ^ (α - 1) - ‖y‖ ^ (α - 1)| * ‖y‖ := by
  rw [pw_sub_pw]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs]

theorem abs_sub_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 1 ≤ α) :
    |a ^ (α - 1) - b ^ (α - 1)| * b ≤ |a ^ α - b ^ α| := by
  have h0 : 0 < α := one_pos.trans_le hα
  have e1 := rpow_sub_one_mul_self ha h0
  have e2 := rpow_sub_one_mul_self hb h0
  rcases le_total b a with h | h
  · have h1 : b ^ (α - 1) ≤ a ^ (α - 1) := Real.rpow_le_rpow hb h (sub_nonneg.2 hα)
    have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha (α - 1))
    rw [abs_of_nonneg (sub_nonneg.2 h1), sub_mul, e2]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have h1 : a ^ (α - 1) ≤ b ^ (α - 1) := Real.rpow_le_rpow ha h (sub_nonneg.2 hα)
    have h2 := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha (α - 1))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), sub_mul, e2, abs_sub_comm (a ^ α)]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- The map is Lipschitz on balls if `1 ≤ α`. -/
theorem norm_pw_sub_le (hα : 1 ≤ α) (x y : F) :
    ‖pw α x - pw α y‖ ≤ (1 + α) * ((‖x‖ + ‖y‖) ^ (α - 1) * ‖x - y‖) := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have h1 : ‖x‖ ^ (α - 1) * ‖x - y‖ ≤ (‖x‖ + ‖y‖) ^ (α - 1) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (le_add_of_nonneg_right hy)
      (sub_nonneg.2 hα)) (norm_nonneg _)
  have h2 := (abs_sub_mul_le hx hy hα).trans (abs_rpow_sub_le hx hy hα)
  have h3 : α * ((‖x‖ + ‖y‖) ^ (α - 1) * |‖x‖ - ‖y‖|) ≤
      α * ((‖x‖ + ‖y‖) ^ (α - 1) * ‖x - y‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
      (Real.rpow_nonneg (add_nonneg hx hy) _)) (zero_le_one.trans hα)
  have h4 := norm_pw_sub_le_add (α := α) x y
  linarith

theorem norm_pw_sub_le_aux (hθ : 0 < θ) (hθ1 : θ ≤ 1) {x y : F} (h : ‖y‖ ≤ ‖x‖) :
    ‖pw θ x - pw θ y‖ ≤ 2 * ‖x - y‖ ^ θ := by
  have hd := norm_nonneg (x - y)
  rcases le_or_gt ‖x‖ ‖x - y‖ with h1 | h1
  · have h2 := norm_sub_le (pw θ x) (pw θ y)
    rw [norm_pw hθ, norm_pw hθ] at h2
    have h3 := Real.rpow_le_rpow (norm_nonneg x) h1 hθ.le
    have h4 := Real.rpow_le_rpow (norm_nonneg y) (h.trans h1) hθ.le
    linarith
  have hx : 0 < ‖x‖ := hd.trans_lt h1
  have h2 : ‖x‖ ^ (θ - 1) * ‖x - y‖ ≤ ‖x - y‖ ^ θ := by
    rcases hd.eq_or_lt with h3 | h3
    · rw [← h3, mul_zero]
      exact Real.rpow_nonneg le_rfl θ
    · rw [← rpow_sub_one_mul_self hd hθ]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos h3 h1.le (sub_nonpos.2 hθ1)) hd
  have h3 : |‖x‖ ^ (θ - 1) - ‖y‖ ^ (θ - 1)| * ‖y‖ ≤ ‖x‖ ^ (θ - 1) * ‖x - y‖ := by
    have hX : 0 ≤ ‖x‖ ^ (θ - 1) := Real.rpow_nonneg (norm_nonneg x) _
    rcases (norm_nonneg y).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
      exact mul_nonneg hX hd
    · have h5 : ‖x‖ ^ (θ - 1) ≤ ‖y‖ ^ (θ - 1) :=
        Real.rpow_le_rpow_of_nonpos h4 h (sub_nonpos.2 hθ1)
      have h6 := Real.rpow_le_rpow (norm_nonneg y) h hθ.le
      have h7 := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hX
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5), sub_mul,
        rpow_sub_one_mul_self (norm_nonneg y) hθ]
      rw [mul_sub, rpow_sub_one_mul_self (norm_nonneg x) hθ] at h7
      linarith
  have h4 := norm_pw_sub_le_add (α := θ) x y
  linarith

/-- The map is Hölder continuous if `θ ≤ 1`. -/
theorem norm_pw_sub_le_rpow (hθ : 0 < θ) (hθ1 : θ ≤ 1) (x y : F) :
    ‖pw θ x - pw θ y‖ ≤ 2 * ‖x - y‖ ^ θ := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact norm_pw_sub_le_aux hθ hθ1 h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact norm_pw_sub_le_aux hθ hθ1 h

theorem aestronglyMeasurable_pw {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → F}
    (hf : AEStronglyMeasurable f m) : AEStronglyMeasurable (fun x => pw α (f x)) m :=
  ((hf.norm.aemeasurable.pow_const (α - 1)).aestronglyMeasurable).smul hf

end Point

/-- The distance of the images depends only on inner products. -/
theorem norm_pw_sub_sq_congr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {α : ℝ}
    {x y x' y' : F} (hx : ‖x‖ = ‖x'‖) (hy : ‖y‖ = ‖y'‖) (h : ⟪x, y⟫ = ⟪x', y'⟫) :
    ‖pw α x - pw α y‖ ^ 2 = ‖pw α x' - pw α y'‖ ^ 2 := by
  have e : ∀ a b : F, ‖pw α a - pw α b‖ ^ 2 = (‖a‖ ^ (α - 1) * ‖a‖) ^ 2 -
      2 * (‖a‖ ^ (α - 1) * (‖b‖ ^ (α - 1) * ⟪a, b⟫)) + (‖b‖ ^ (α - 1) * ‖b‖) ^ 2 := fun a b => by
    change ‖‖a‖ ^ (α - 1) • a - ‖b‖ ^ (α - 1) • b‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg a) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg b) _)]
  rw [e, e, hx, hy, h]

/-! ### The maps between the spaces -/

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {r : ℝ}

theorem norm_two_sq_eq (F : Lp H 2 m) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq F, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq (F x))

theorem integrable_two_sq (F : Lp H 2 m) : Integrable (fun x => ‖F x‖ ^ 2) m :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem memLp_toTwo (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    MemLp (fun x => pw (r / 2) (u x)) 2 m := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_pw (Lp.aestronglyMeasurable u))]
  simp only [norm_pw (half_pos hr), rpow_half_sq (norm_nonneg _)]
  exact integrable_norm_rpow hr u

/-- The function `‖u‖ ^ (r / 2 - 1) u`. -/
def toTwo (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) : Lp H 2 m := (memLp_toTwo hr u).toLp _

theorem coeFn_toTwo (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    ∀ᵐ x ∂m, toTwo hr u x = pw (r / 2) (u x) := MemLp.coeFn_toLp _

theorem rpow_two_div (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) : (a ^ (2 / r)) ^ r = a ^ 2 := by
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hr.ne', Real.rpow_two]

theorem memLp_ofTwo (hr : 0 < r) (F : Lp H 2 m) :
    MemLp (fun x => pw (2 / r) (F x)) (ENNReal.ofReal r) m := by
  rw [← integrable_norm_rpow_iff (aestronglyMeasurable_pw (Lp.aestronglyMeasurable F))
    (ofReal_ne_zero hr) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  simp only [norm_pw (div_pos two_pos hr), rpow_two_div hr (norm_nonneg _)]
  exact integrable_two_sq F

/-- The function `‖F‖ ^ (2 / r - 1) F`. -/
def ofTwo (hr : 0 < r) (F : Lp H 2 m) : Lp H (ENNReal.ofReal r) m := (memLp_ofTwo hr F).toLp _

theorem coeFn_ofTwo (hr : 0 < r) (F : Lp H 2 m) :
    ∀ᵐ x ∂m, ofTwo hr F x = pw (2 / r) (F x) := MemLp.coeFn_toLp _

theorem ofTwo_toTwo (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) : ofTwo hr (toTwo hr u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofTwo hr (toTwo hr u), coeFn_toTwo hr u] with x h1 h2
  have e : r / 2 * (2 / r) = 1 := by
    rw [div_mul_div_comm, mul_comm r 2]
    exact div_self (mul_ne_zero two_ne_zero hr.ne')
  rw [h1, h2]
  exact pw_pw (half_pos hr) e _

theorem toTwo_ofTwo (hr : 0 < r) (F : Lp H 2 m) : toTwo hr (ofTwo hr F) = F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toTwo hr (ofTwo hr F), coeFn_ofTwo hr F] with x h1 h2
  have e : 2 / r * (r / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 r]
    exact div_self (mul_ne_zero hr.ne' two_ne_zero)
  rw [h1, h2]
  exact pw_pw (div_pos two_pos hr) e _

theorem norm_toTwo_sq (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    ‖toTwo hr u‖ ^ 2 = ‖u‖ ^ r := by
  rw [norm_two_sq_eq, norm_rpow_eq hr]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toTwo hr u] with x hx
  rw [hx, norm_pw (half_pos hr), rpow_half_sq (norm_nonneg _)]

theorem toTwo_zero (hr : 0 < r) : toTwo hr (0 : Lp H (ENNReal.ofReal r) m) = 0 := by
  have h := norm_toTwo_sq hr (0 : Lp H (ENNReal.ofReal r) m)
  rw [Lp.norm_zero, Real.zero_rpow hr.ne'] at h
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)

theorem ofTwo_zero (hr : 0 < r) : ofTwo hr (0 : Lp H 2 m) = 0 := by
  rw [← toTwo_zero hr, ofTwo_toTwo]

theorem norm_two_sub_sq_eq (F F' : Lp H 2 m) : ‖F - F'‖ ^ 2 = ∫ x, ‖F x - F' x‖ ^ 2 ∂m := by
  rw [norm_two_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F F'] with x hx
  rw [hx, Pi.sub_apply]

theorem norm_toTwo_sub_sq_eq (hr : 0 < r) (u v : Lp H (ENNReal.ofReal r) m) :
    ‖toTwo hr u - toTwo hr v‖ ^ 2 = ∫ x, ‖pw (r / 2) (u x) - pw (r / 2) (v x)‖ ^ 2 ∂m := by
  rw [norm_two_sub_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toTwo hr u, coeFn_toTwo hr v] with x h1 h2
  rw [h1, h2]

/-- The map to `L ^ 2` is uniformly continuous on balls. -/
theorem norm_toTwo_sub_sq_le [Fact (1 ≤ ENNReal.ofReal r)] (h0 : 0 < r) (hr : 2 ≤ r) {R : ℝ}
    {u v : Lp H (ENNReal.ofReal r) m} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖toTwo h0 u - toTwo h0 v‖ ^ 2 ≤
      (1 + r / 2) ^ 2 * (2 ^ r * (R ^ r + R ^ r) + 1) * ‖u - v‖ := by
  have hα : 1 ≤ r / 2 := by linarith
  rw [norm_toTwo_sub_sq_eq]
  refine (le_abs_self _).trans (abs_integral_le_of_growth (one_le_two.trans hr) (sq_nonneg _) u v
    hu hv (ae_of_all _ fun x => ?_))
  obtain ⟨S, hS⟩ : ∃ S, S = ‖u x‖ + ‖v x‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : ‖u x - v x‖ ≤ S := by
    rw [hS]
    exact norm_sub_le _ _
  have h1 : (S ^ (r / 2 - 1)) ^ 2 * S = S ^ (r - 1) := by
    have e : (S ^ (r / 2 - 1)) ^ 2 = S ^ (r - 1 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
      congr 1
      push_cast
      ring
    rw [e, rpow_sub_one_mul_self hS0 (by linarith)]
  have h2 := norm_pw_sub_le hα (u x) (v x)
  rw [← hS] at h2 ⊢
  have h3 : 0 ≤ (1 + r / 2) ^ 2 * (S ^ (r / 2 - 1)) ^ 2 * ‖u x - v x‖ := by positivity
  rw [abs_of_nonneg (sq_nonneg _), ← h1]
  calc ‖pw (r / 2) (u x) - pw (r / 2) (v x)‖ ^ 2
      ≤ ((1 + r / 2) * (S ^ (r / 2 - 1) * ‖u x - v x‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 + r / 2) ^ 2 * (S ^ (r / 2 - 1)) ^ 2 * ‖u x - v x‖ * ‖u x - v x‖ := by ring
    _ ≤ (1 + r / 2) ^ 2 * (S ^ (r / 2 - 1)) ^ 2 * ‖u x - v x‖ * S :=
        mul_le_mul_of_nonneg_left hd h3
    _ = (1 + r / 2) ^ 2 * ((S ^ (r / 2 - 1)) ^ 2 * S * ‖u x - v x‖) := by ring

/-- The map from `L ^ 2` is uniformly continuous. -/
theorem norm_ofTwo_sub_rpow_le (h0 : 0 < r) (hr : 2 ≤ r) (F F' : Lp H 2 m) :
    ‖ofTwo h0 F - ofTwo h0 F'‖ ^ r ≤ 2 ^ r * ‖F - F'‖ ^ 2 := by
  have hθ : 2 / r ≤ 1 := (div_le_one h0).2 hr
  rw [norm_rpow_eq h0, norm_two_sq_eq, ← integral_const_mul]
  refine integral_mono_ae (integrable_norm_rpow h0 _) ((integrable_two_sq _).const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (ofTwo h0 F) (ofTwo h0 F'), Lp.coeFn_sub F F', coeFn_ofTwo h0 F,
    coeFn_ofTwo h0 F'] with x h1 h2 h3 h4
  change ‖(ofTwo h0 F - ofTwo h0 F' : Lp H (ENNReal.ofReal r) m) x‖ ^ r ≤
    2 ^ r * ‖(F - F' : Lp H 2 m) x‖ ^ 2
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← rpow_two_div h0 (norm_nonneg (F x - F' x)),
    ← Real.mul_rpow two_pos.le (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (norm_pw_sub_le_rpow (div_pos two_pos h0) hθ (F x) (F' x)) h0.le

/-! ### The action on `L ^ 2` -/

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [MeasurableConstSMul Γ X]
  [SMulInvariantMeasure Γ X m]

theorem norm_toTwo_sub_smul (hr : 0 < r) {γ : Γ}
    {L : Lp H (ENNReal.ofReal r) m →ₗ[ℝ] Lp H (ENNReal.ofReal r) m}
    (hL : ∀ f, ∀ᵐ x ∂m, ‖L f x‖ = ‖f (γ⁻¹ • x)‖) (u v : Lp H (ENNReal.ofReal r) m) :
    ‖toTwo hr (L u) - toTwo hr (L v)‖ = ‖toTwo hr u - toTwo hr v‖ := by
  have h : ‖toTwo hr (L u) - toTwo hr (L v)‖ ^ 2 = ‖toTwo hr u - toTwo hr v‖ ^ 2 := by
    rw [norm_toTwo_sub_sq_eq, norm_toTwo_sub_sq_eq, ← integral_smul_eq_self (μ := m)
      (fun x => ‖pw (r / 2) (u x) - pw (r / 2) (v x)‖ ^ 2) (g := γ⁻¹)]
    refine integral_congr_ae ?_
    filter_upwards [hL u, hL v, ae_inner_smul hL u v] with x h1 h2 h3
    exact norm_pw_sub_sq_congr h1 h2 h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

variable [Fact (1 ≤ ENNReal.ofReal r)]
  (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))

theorem inv_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) (γ : Γ) (x : E) : ρ γ⁻¹ (ρ γ x) = x := by
  have h : ρ γ⁻¹ * ρ γ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact DFunLike.congr_fun h x

/-- The isometry of `L ^ 2` that belongs to `π γ`. -/
def isoTwo (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ) :
    Lp H 2 m ≃ᵢ Lp H 2 m where
  toFun F := toTwo hr (π γ (ofTwo hr F))
  invFun F := toTwo hr (π γ⁻¹ (ofTwo hr F))
  left_inv F := by
    change toTwo hr (π γ⁻¹ (ofTwo hr (toTwo hr (π γ (ofTwo hr F))))) = F
    rw [ofTwo_toTwo, inv_apply_apply, toTwo_ofTwo]
  right_inv F := by
    change toTwo hr (π γ (ofTwo hr (toTwo hr (π γ⁻¹ (ofTwo hr F))))) = F
    have h := inv_apply_apply π γ⁻¹ (ofTwo hr F)
    rw [inv_inv] at h
    rw [ofTwo_toTwo, h, toTwo_ofTwo]
  isometry_toFun := Isometry.of_dist_eq fun F F' => by
    change dist (toTwo hr (π γ (ofTwo hr F))) (toTwo hr (π γ (ofTwo hr F'))) = dist F F'
    have h := norm_toTwo_sub_smul hr (L := (π γ).toLinearEquiv.toLinearMap) (hπ γ) (ofTwo hr F)
      (ofTwo hr F')
    rw [toTwo_ofTwo, toTwo_ofTwo] at h
    rw [dist_eq_norm, dist_eq_norm]
    exact h

theorem isoTwo_zero (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ) :
    isoTwo π hr hπ γ 0 = 0 := by
  change toTwo hr (π γ (ofTwo hr 0)) = 0
  rw [ofTwo_zero, map_zero, toTwo_zero]

/-- The action on `L ^ 2` that belongs to `π`. -/
def onTwo (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) :
    Γ →* (Lp H 2 m ≃ₗᵢ[ℝ] Lp H 2 m) where
  toFun γ := (isoTwo π hr hπ γ).toRealLinearIsometryEquivOfMapZero (isoTwo_zero π hr hπ γ)
  map_one' := LinearIsometryEquiv.ext fun F => by
    change toTwo hr (π 1 (ofTwo hr F)) = F
    exact (congrArg (toTwo hr) (DFunLike.congr_fun (map_one π) _)).trans (toTwo_ofTwo hr F)
  map_mul' γ δ := LinearIsometryEquiv.ext fun F => by
    change toTwo hr (π (γ * δ) (ofTwo hr F)) =
      toTwo hr (π γ (ofTwo hr (toTwo hr (π δ (ofTwo hr F)))))
    rw [ofTwo_toTwo]
    exact congrArg (toTwo hr) (DFunLike.congr_fun (map_mul π γ δ) _)

theorem onTwo_apply (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ)
    (F : Lp H 2 m) : onTwo π hr hπ γ F = toTwo hr (π γ (ofTwo hr F)) := rfl

theorem onTwo_toTwo (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ)
    (u : Lp H (ENNReal.ofReal r) m) : onTwo π hr hπ γ (toTwo hr u) = toTwo hr (π γ u) := by
  rw [onTwo_apply, ofTwo_toTwo]

theorem smul_ofTwo (hr : 0 < r) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (γ : Γ)
    (F : Lp H 2 m) : π γ (ofTwo hr F) = ofTwo hr (onTwo π hr hπ γ F) := by
  rw [onTwo_apply, ofTwo_toTwo]

end HyperbolicLatticeCouplings.Lib.Taut.Lr
