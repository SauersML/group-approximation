/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import KExclusionFlux.Growth.Rings.Moving
public import KExclusionFlux.Growth.Variance.Mix

/-!
# The covariance as an integral over the influences of single rings

When clock `i` rings in the state `y`, a function `f` changes by `f (move i y) - f y`.
`influence f g y` is the sum over the clocks of the rate times the product of the changes of `f` and
of `g`.  If all clocks ring independently up to the time `T`, then the covariance of `f` and `g` at
the time `T` is

`∫ s in 0..T, mean at the time s of influence (semi (T - s) f) (semi (T - s) g)`

(`integral_influence`).  Here `semi (T - s) f y` is the mean of `f` after the remaining time, so its
change is the mean influence that a ring at the time `s` has on `f` at the time `T`.  The proof
differentiates the mean at the time `s` of the product of `semi (T - s) f` and `semi (T - s) g`.
The set of states is arbitrary, and `f` and `g` can be unbounded.  The rates can be any real
numbers; if they are nonnegative, then the means are true means, and the right side of
`integral_influence` is a covariance.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KExclusionFlux.Growth.Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

/-- The sum over the clocks of the rate times the product of the changes of `f` and of `g` when the
clock rings in the state `y`. -/
def influence (R : Rings Ω I) (f g : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ i, R.rate i * ((f (R.move i y) - f y) * (g (R.move i y) - g y))

/-- The generator of a product. -/
theorem gen_mul (R : Rings Ω I) (f g : Ω → ℝ) (y : Ω) :
    R.gen (fun z ↦ f z * g z) y = f y * R.gen g y + g y * R.gen f y + R.influence f g y := by
  simp only [gen_apply, influence, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem eventually_abs_sub_le (T s : ℝ) : ∀ᶠ r in 𝓝 s, |T - r| ≤ |T - s| + 1 := by
  have h : Continuous fun r : ℝ ↦ |T - r| := by fun_prop
  exact ((h.tendsto s).eventually_lt_const (lt_add_one _)).mono fun _ ↦ le_of_lt

/-- The mean after the remaining time `T - s`, as a function of `s`. -/
theorem hasDerivAt_semi_sub {f : Ω → ℝ} (hf : R.Tame f) (T s : ℝ) (y : Ω) :
    HasDerivAt (fun r ↦ R.semi (T - r) f y) (-R.gen (R.semi (T - s) f) y) s := by
  have h := (hasDerivAt_semi hf (T - s) y).comp_const_sub T s
  rwa [← gen_semi hf (T - s)] at h

theorem continuous_semi_sub {f : Ω → ℝ} (hf : R.Tame f) (T : ℝ) (y : Ω) :
    Continuous fun r ↦ R.semi (T - r) f y :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_semi_sub hf T s y).continuousAt

variable {f g : Ω → ℝ}

theorem evenlyTame_influence (hf : R.Tame f) (hg : R.Tame g) (T s : ℝ) (x : Ω) :
    R.EvenlyTame (𝓝 s) (fun r ↦ R.influence (R.semi (T - r) f) (R.semi (T - r) g)) x := by
  have h1 := hf.evenly_semi (eventually_abs_sub_le T s) x
  have h2 := hg.evenly_semi (eventually_abs_sub_le T s) x
  have h3 : R.EvenlyTame (𝓝 s) (fun r y ↦ ∑ i, R.rate i *
      ((R.semi (T - r) f (R.move i y) - R.semi (T - r) f y) *
        (R.semi (T - r) g (R.move i y) - R.semi (T - r) g y))) x :=
    EvenlyTame.sum fun i _ ↦ (((h1.move i).sub h1).mul ((h2.move i).sub h2)).const_mul (R.rate i)
  exact h3

/-- The derivative in `s` of the mean at the time `s` of the product of the two means after the
remaining time. -/
theorem hasDerivAt_semi_product (hf : R.Tame f) (hg : R.Tame g) (T s : ℝ) (x : Ω) :
    HasDerivAt (fun r ↦ R.semi r (fun y ↦ R.semi (T - r) f y * R.semi (T - r) g y) x)
      (R.semi s (R.influence (R.semi (T - s) f) (R.semi (T - s) g)) x) s := by
  have h1 := fun x ↦ hf.evenly_semi (eventually_abs_sub_le T s) x
  have h2 := fun x ↦ hg.evenly_semi (eventually_abs_sub_le T s) x
  have h3 : ∀ x, R.EvenlyTame (𝓝 s) (fun r y ↦ R.semi (T - r) f y * R.semi (T - r) g y) x :=
    fun x ↦ (h1 x).mul (h2 x)
  have h4 : ∀ x, R.EvenlyTame (𝓝 s) (fun r y ↦
      -1 * (R.gen (R.semi (T - r) f) y * R.semi (T - r) g y +
        R.semi (T - r) f y * R.gen (R.semi (T - r) g) y)) x :=
    fun x ↦ (((h1 x).gen.mul (h2 x)).add ((h1 x).mul (h2 x).gen)).const_mul (-1)
  have t3 : R.Tame fun y ↦ R.semi (T - s) f y * R.semi (T - s) g y :=
    EvenlyTame.tame h3 (pure_le_nhds s)
  have t4 : R.Tame fun y ↦ -1 * (R.gen (R.semi (T - s) f) y * R.semi (T - s) g y +
      R.semi (T - s) f y * R.gen (R.semi (T - s) g) y) := EvenlyTame.tame h4 (pure_le_nhds s)
  have h5 : ∀ r y, HasDerivAt (fun r ↦ R.semi (T - r) f y * R.semi (T - r) g y)
      (-1 * (R.gen (R.semi (T - r) f) y * R.semi (T - r) g y +
        R.semi (T - r) f y * R.gen (R.semi (T - r) g) y)) r := fun r y ↦
    ((hasDerivAt_semi_sub hf T r y).mul (hasDerivAt_semi_sub hg T r y)).congr_deriv (by ring)
  have h6 : ∀ y, R.gen (fun z ↦ R.semi (T - s) f z * R.semi (T - s) g z) y +
      -1 * (R.gen (R.semi (T - s) f) y * R.semi (T - s) g y +
        R.semi (T - s) f y * R.gen (R.semi (T - s) g) y) =
      R.influence (R.semi (T - s) f) (R.semi (T - s) g) y := fun y ↦ by
    rw [gen_mul]
    ring
  have h7 := hasDerivAt_semi_moving
    (v := fun r y ↦ R.semi (T - r) f y * R.semi (T - r) g y) (t := s) t3 (h4 x)
    (Eventually.of_forall h5)
  refine h7.congr_deriv ((Variance.semi_add_fun t3.gen t4 s x).symm.trans ?_)
  exact congrFun (congrArg (R.semi s) (funext h6)) x

theorem continuous_semi_influence (hf : R.Tame f) (hg : R.Tame g) (T : ℝ) (x : Ω) :
    Continuous fun s ↦ R.semi s (R.influence (R.semi (T - s) f) (R.semi (T - s) g)) x := by
  refine continuous_iff_continuousAt.2 fun s ↦
    tendsto_semi tendsto_id (evenlyTame_influence hf hg T s x) fun y ↦ ?_
  have h : Continuous fun r ↦ R.influence (R.semi (T - r) f) (R.semi (T - r) g) y :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((continuous_semi_sub hf T _).sub (continuous_semi_sub hf T _)).mul
        ((continuous_semi_sub hg T _).sub (continuous_semi_sub hg T _)))
  exact h.tendsto s

/-- **The covariance is the integral of the mean influences.** -/
theorem integral_influence (hf : R.Tame f) (hg : R.Tame g) (T : ℝ) (x : Ω) :
    ∫ s in (0 : ℝ)..T, R.semi s (R.influence (R.semi (T - s) f) (R.semi (T - s) g)) x =
      R.semi T (fun y ↦ f y * g y) x - R.semi T f x * R.semi T g x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_semi_product hf hg T s x)
    ((continuous_semi_influence hf hg T x).intervalIntegrable 0 T)]
  rw [semi_zero ((hf.semi (T - 0)).mul (hg.semi (T - 0))), sub_zero, sub_self,
    semi_zero hf, semi_zero hg]

end KExclusionFlux.Growth.Rings
