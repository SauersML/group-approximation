/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Paths
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From complex `L ^ r` to families of real numbers

A complex function `f` on `X` gives the real function `(x, u) ↦ Re (u f(x))` on `X × T`, where `T`
is the circle of the complex numbers of modulus 1 (`lift`). Its norm in `L ^ r` is a constant times
the norm of `f` (`enorm_lift`).

Let a countable group `Γ` act on the complex space `L ^ r` of a sigma-finite space by isometries
`f ↦ π γ f + a γ`, `r ≠ 2`, where `π γ` is real linear. Then the measure `paths` that belongs to the
lifts of the functions `a γ` is invariant under `Γ` (`smulInvariantMeasure_paths_lift`), although
`Γ` need not act on the real space `L ^ r` of `X × T`. The reason is that the mean over `T` of an
average over all places and scales is a homogeneous function of a family of complex numbers.

A. Marrakchi and M. de la Salle (*Isometric actions on `L ^ p`-spaces: dependence on the value of
`p`*, arXiv:2001.02490, theorem 4.3) take the skew product with the complex plane for this. Here one
real coordinate of it is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### The circle -/

/-- The circle, with the sigma-algebra of the Borel sets. -/
def Turn : Type := Circle

noncomputable instance : CommGroup Turn := inferInstanceAs (CommGroup Circle)

instance : TopologicalSpace Turn := inferInstanceAs (TopologicalSpace Circle)

instance : IsTopologicalGroup Turn := inferInstanceAs (IsTopologicalGroup Circle)

instance : CompactSpace Turn := inferInstanceAs (CompactSpace Circle)

instance : T2Space Turn := inferInstanceAs (T2Space Circle)

instance : MeasurableSpace Turn := borel Turn

instance : BorelSpace Turn := ⟨rfl⟩

/-- A point of the circle as a complex number. -/
def point : Turn → ℂ := fun u : Circle => (u : ℂ)

theorem point_mul (u v : Turn) : point (u * v) = point u * point v := Circle.coe_mul u v

theorem point_one : point 1 = 1 := Circle.coe_one

theorem point_inv (u : Turn) : point u⁻¹ = conj (point u) := Circle.coe_inv_eq_conj u

theorem norm_point (u : Turn) : ‖point u‖ = 1 := Circle.norm_coe u

theorem continuous_point : Continuous point := continuous_subtype_val

/-- Every complex number is a point of the circle times its absolute value. -/
theorem exists_turn (w : ℂ) : ∃ e : Turn, point e * (‖w‖ : ℂ) = w :=
  ⟨Circle.exp (Complex.arg w), by
    have h : point (Circle.exp (Complex.arg w)) = Complex.exp (Complex.arg w * Complex.I) :=
      Circle.coe_exp _
    rw [h, mul_comm, Complex.norm_mul_exp_arg_mul_I]⟩

/-- The invariant measure on the circle. -/
noncomputable abbrev turn : Measure Turn := Measure.haar

theorem re_turn (u e : Turn) (t : ℝ) (v : ℂ) :
    (point u * (point e * (t : ℂ) * v)).re = t * (point (e * u) * v).re := by
  rw [point_mul, ← Complex.re_ofReal_mul]
  congr 1
  ring

/-- The integral of `|Re u| ^ r` over the circle. -/
noncomputable def turnConst (r : ℝ) : ℝ≥0∞ := ∫⁻ u, ‖(point u).re‖ₑ ^ r ∂turn

theorem turnConst_ne_top {r : ℝ} (hr : 0 < r) : turnConst r ≠ ∞ := by
  have h1 : ∀ u : Turn, ‖(point u).re‖ₑ ^ r ≤ 1 := fun u => by
    have h2 : ‖(point u).re‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.2 ((Complex.abs_re_le_norm _).trans_eq (norm_point u))
    exact (ENNReal.rpow_le_rpow h2 hr.le).trans_eq (ENNReal.one_rpow r)
  have h3 : turnConst r ≤ ∫⁻ _, 1 ∂turn := lintegral_mono h1
  rw [lintegral_one] at h3
  exact (h3.trans_lt (measure_lt_top turn _)).ne

theorem turnConst_ne_zero (r : ℝ) : turnConst r ≠ 0 := fun h => by
  have hc : Continuous fun u : Turn => ‖(point u).re‖ₑ ^ r :=
    ENNReal.continuous_rpow_const.comp
      (continuous_enorm.comp (Complex.continuous_re.comp continuous_point))
  have h1 := (lintegral_eq_zero_of_isMulLeftInvariant hc).1 h
  have h2 : ‖(point 1).re‖ₑ ^ r = 0 := congrFun h1 1
  rw [point_one, Complex.one_re, enorm_one, ENNReal.one_rpow] at h2
  exact one_ne_zero h2

theorem lintegral_re_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ∫⁻ u, ‖(point u * w).re‖ₑ ^ r ∂turn = ‖w‖ₑ ^ r * turnConst r := by
  obtain ⟨e, he⟩ := exists_turn w
  have h1 : ∀ u : Turn, ‖(point u * w).re‖ₑ ^ r = ‖w‖ₑ ^ r * ‖(point (e * u)).re‖ₑ ^ r :=
    fun u => by
      have h2 := re_turn u e ‖w‖ 1
      rw [mul_one, mul_one, he] at h2
      rw [h2, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le, enorm_norm]
  refine (lintegral_congr h1).trans ?_
  refine (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le enorm_ne_top)).trans ?_
  exact congrArg (fun c => ‖w‖ₑ ^ r * c)
    (lintegral_mul_left_eq_self (fun u : Turn => ‖(point u).re‖ₑ ^ r) e)

/-! ### Real functions on the product with the circle -/

section Lift

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

/-- The function `(x, u) ↦ Re (u f(x))`. -/
noncomputable def spread (f : Lp ℂ (ENNReal.ofReal r) m) (p : X × Turn) : ℝ :=
  (point p.2 * f p.1).re

theorem measurable_spread (f : Lp ℂ (ENNReal.ofReal r) m) : Measurable (spread f) :=
  Complex.continuous_re.measurable.comp ((continuous_point.measurable.comp measurable_snd).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst))

theorem lintegral_spread (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal r) m) :
    ∫⁻ p, ‖spread f p‖ₑ ^ r ∂m.prod turn = turnConst r * ‖f‖ₑ ^ r := by
  rw [lintegral_prod _ ((measurable_spread f).enorm.pow_const r).aemeasurable,
    enorm_rpow_eq_lintegral hr, ← lintegral_const_mul' _ _ (turnConst_ne_top hr)]
  exact lintegral_congr fun x => (lintegral_re_mul hr (f x)).trans (mul_comm _ _)

theorem memLp_spread (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal r) m) :
    MemLp (spread f) (ENNReal.ofReal r) (m.prod turn) := by
  refine ⟨(measurable_spread f).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ofReal_ne_zero' hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, lintegral_spread hr]
  exact ENNReal.mul_lt_top (turnConst_ne_top hr).lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le enorm_ne_top)

/-- The function `(x, u) ↦ Re (u f(x))` in the real space `L ^ r` of the product. -/
noncomputable def lift (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal r) m) :
    Lp ℝ (ENNReal.ofReal r) (m.prod turn) := (memLp_spread hr f).toLp _

theorem ae_lift (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal r) m) :
    ∀ᵐ p ∂m.prod turn, lift hr f p = spread f p := MemLp.coeFn_toLp _

/-- **The norm of the real function is a constant times the norm of the complex one.** -/
theorem enorm_lift (hr : 0 < r) (f : Lp ℂ (ENNReal.ofReal r) m) :
    ‖lift hr f‖ₑ ^ r = turnConst r * ‖f‖ₑ ^ r := by
  rw [enorm_rpow_eq_lintegral hr, ← lintegral_spread hr f]
  exact lintegral_congr_ae ((ae_lift hr f).mono fun p hp =>
    congrArg (fun y : ℝ => ‖y‖ₑ ^ r) hp)

theorem lift_zero (hr : 0 < r) : lift hr (0 : Lp ℂ (ENNReal.ofReal r) m) = 0 := by
  have h := enorm_lift hr (0 : Lp ℂ (ENNReal.ofReal r) m)
  rw [enorm_zero, ENNReal.zero_rpow_of_pos hr, mul_zero] at h
  exact enorm_eq_zero.1 ((ENNReal.rpow_eq_zero_iff_of_pos hr).1 h)

end Lift

/-! ### The mean over the circle of the averages over places and scales -/

section Mean

variable {Γ : Type*} [Group Γ]

/-- The average of `G` over all shifts and scales of the real families `Re (u v)`, and over all
points `u` of the circle. -/
noncomputable def mean (r : ℝ) (G : Path Γ → ℝ≥0∞) (v : Γ → ℂ) : ℝ≥0∞ :=
  ∫⁻ u, theta r G (fun k => (point u * v k).re) ∂turn

theorem measurable_mean (r : ℝ) {G : Path Γ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (mean r G) := by
  have h : Measurable fun p : (Γ → ℂ) × Turn => theta r G fun k => (point p.2 * p.1 k).re :=
    (measurable_theta r hG).comp (measurable_pi_iff.2 fun k =>
      Complex.continuous_re.measurable.comp ((continuous_point.measurable.comp measurable_snd).mul
        ((measurable_pi_apply k).comp measurable_fst)))
  exact h.lintegral_prod_right'

theorem mean_mul {r : ℝ} (hr : 0 < r) {G : Path Γ → ℝ≥0∞} (hG : Measurable G) {s : ℂ}
    (hs : s ≠ 0) (v : Γ → ℂ) : mean r G (fun k => s * v k) = ‖s‖ₑ ^ r * mean r G v := by
  obtain ⟨e, he⟩ := exists_turn s
  have h1 : ∀ u : Turn, theta r G (fun k => (point u * (s * v k)).re) =
      ‖s‖ₑ ^ r * theta r G (fun k => (point (e * u) * v k).re) := fun u => by
    rw [← enorm_norm s, ← theta_mul hr hG (norm_ne_zero_iff.2 hs)]
    refine congrArg (theta r G) (funext fun k => ?_)
    have h2 := re_turn u e ‖s‖ (v k)
    rw [he] at h2
    exact h2
  refine (lintegral_congr h1).trans ?_
  refine (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le enorm_ne_top)).trans ?_
  exact congrArg (fun c => ‖s‖ₑ ^ r * c)
    (lintegral_mul_left_eq_self (fun u : Turn => theta r G fun k => (point u * v k).re) e)

theorem mean_conj (r : ℝ) (G : Path Γ → ℝ≥0∞) (v : Γ → ℂ) :
    mean r G (fun k => conj (v k)) = mean r G v := by
  have h1 : ∀ u : Turn, theta r G (fun k => (point u * conj (v k)).re) =
      theta r G (fun k => (point u⁻¹ * v k).re) := fun u =>
    congrArg (theta r G) (funext fun k => by
      rw [point_inv]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring)
  exact (lintegral_congr h1).trans
    (lintegral_inv_eq_self (fun u : Turn => theta r G fun k => (point u * v k).re))

theorem mean_add (r : ℝ) (G : Path Γ → ℝ≥0∞) (v : Γ → ℂ) (c : ℂ) :
    mean r G (fun k => v k + c) = mean r G v :=
  lintegral_congr fun u => (congrArg (theta r G) (funext fun k => by
    rw [mul_add, Complex.add_re])).trans (theta_add r G _ (point u * c).re)

end Mean

/-! ### The invariant measure -/

variable {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] {m : Measure X}
  {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

theorem lintegral_paths_lift (hr : 0 < r) (a : Γ → Lp ℂ (ENNReal.ofReal r) m)
    {G : Path Γ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ F, G F ∂paths (fun k => lift hr (a k)) = ∫⁻ x, mean r G (fun k => a k x) ∂m := by
  have h1 : ∀ᵐ p ∂m.prod turn, ∀ k, lift hr (a k) p = spread (a k) p :=
    ae_all_iff.2 fun k => ae_lift hr (a k)
  have h2 : ∫⁻ p, theta r G (fun k => lift hr (a k) p) ∂m.prod turn =
      ∫⁻ p, theta r G (fun k => spread (a k) p) ∂m.prod turn :=
    lintegral_congr_ae (h1.mono fun p hp => congrArg (theta r G) (funext hp))
  have h3 : Measurable fun p : X × Turn => theta r G fun k => spread (a k) p :=
    (measurable_theta r hG).comp (measurable_pi_iff.2 fun k => measurable_spread (a k))
  exact (lintegral_paths (fun k => lift hr (a k)) hG).trans
    (h2.trans (lintegral_prod _ h3.aemeasurable))

variable [SigmaFinite m]

/-- **For an action on complex `L ^ r`, the measure on the families of the real numbers
`z + t Re (u a(k)(x))` is invariant.** The isometries `π γ` need only be real linear. -/
theorem smulInvariantMeasure_paths_lift (hr : 0 < r) (h2 : r ≠ 2)
    (π : Γ →* (Lp ℂ (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp ℂ (ENNReal.ofReal r) m))
    {a : Γ → Lp ℂ (ENNReal.ofReal r) m} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    SMulInvariantMeasure Γ (Path Γ) (paths fun k => lift hr (a k)) := by
  refine smulInvariantMeasure_of_lintegral fun G hG g => ?_
  have h3 : ∀ᵐ x ∂m, ∀ k, a (g⁻¹ * k) x = π g⁻¹ (a k) x + a g⁻¹ x := ae_all_iff.2 fun k => by
    rw [ha]
    exact Lp.coeFn_add _ _
  have h4 : ∫⁻ x, mean r (fun F => G (g • F)) (fun k => a k x) ∂m =
      ∫⁻ x, mean r G (fun k => π g⁻¹ (a k) x) ∂m := by
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with x hx
    have h5 : mean r (fun F => G (g • F)) (fun k => a k x) =
        mean r G (fun k => a (g⁻¹ * k) x) := rfl
    rw [h5, funext hx]
    exact mean_add r G _ _
  refine (lintegral_paths_lift hr a (hG.comp (measurable_const_smul g))).trans ?_
  refine h4.trans (Eq.trans ?_ (lintegral_paths_lift hr a hG).symm)
  exact lintegral_homogeneous_map hr h2 (π g⁻¹) (measurable_mean r hG)
    (fun s hs v => mean_mul hr hG hs v) (mean_conj r G) a

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
