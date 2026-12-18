/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import KExclusionFlux.Growth.Rings.Order

/-!
# Means of functions that change with the time

`semi t f x` is the mean at the time `t` of a function `f` of the state.  Here the function depends
on the time as well.

* `EvenlyTame`: along the rings from one start the functions of a family grow at most exponentially
  with the number of rings, with the same constants for all members that are far enough in the
  filter.  Sums, products and the generator keep this.
* `tendsto_semi`: for such families limits can be taken inside the mean.
* `hasDerivAt_semi_moving`: the derivative of `semi t (v t) x` in `t` is the mean of
  `gen (v t) + v' t`, where `v'` is the derivative of `v`.
* `Tame.evenly_semi`: the means of one tame function at the times of a bounded set are such a
  family.

The rates can be any real numbers here.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped Nat Topology

namespace KExclusionFlux.Growth.Rings

variable {Ω I ι : Type*} {R : Rings Ω I}

/-! ### Families with the same bounds -/

/-- Along the rings from `x` the functions `w a` grow at most exponentially in the number of rings,
with the same constants for all `a` that are far enough in the filter. -/
def EvenlyTame (R : Rings Ω I) (𝓕 : Filter ι) (w : ι → Ω → ℝ) (x : Ω) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ a in 𝓕, ∀ l : List I, |w a (R.run x l)| ≤ C * B ^ l.length

variable {𝓕 𝓖 : Filter ι} {v w : ι → Ω → ℝ} {x : Ω}

theorem Tame.evenly {f : Ω → ℝ} (hf : R.Tame f) (𝓕 : Filter ι) (x : Ω) :
    R.EvenlyTame 𝓕 (fun _ ↦ f) x := by
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  exact ⟨C, B, hC, hB, Eventually.of_forall fun _ ↦ h⟩

theorem EvenlyTame.mono (h : R.EvenlyTame 𝓕 w x) (hle : 𝓖 ≤ 𝓕) : R.EvenlyTame 𝓖 w x := by
  obtain ⟨C, B, hC, hB, h⟩ := h
  exact ⟨C, B, hC, hB, h.filter_mono hle⟩

/-- If this holds from every start, then each member `a` with `pure a ≤ 𝓕` is tame, for example the
member at the point `t` if the filter is `𝓝 t`. -/
theorem EvenlyTame.tame {a : ι} (h : ∀ x, R.EvenlyTame 𝓕 w x) (ha : pure a ≤ 𝓕) :
    R.Tame (w a) := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := h x
  exact ⟨C, B, hC, hB, eventually_pure.1 (h.filter_mono ha)⟩

theorem EvenlyTame.add (h : R.EvenlyTame 𝓕 v x) (h' : R.EvenlyTame 𝓕 w x) :
    R.EvenlyTame 𝓕 (fun a y ↦ v a y + w a y) x := by
  obtain ⟨C, B, hC, hB, h⟩ := h
  obtain ⟨C', B', hC', hB', h'⟩ := h'
  refine ⟨C + C', max B B', add_nonneg hC hC', le_max_of_le_left hB, ?_⟩
  filter_upwards [h, h'] with a h1 h2 l
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add
    ((h1 l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le_max_left _ _) _) hC))
    ((h2 l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB' (le_max_right _ _) _) hC'))

theorem EvenlyTame.mul (h : R.EvenlyTame 𝓕 v x) (h' : R.EvenlyTame 𝓕 w x) :
    R.EvenlyTame 𝓕 (fun a y ↦ v a y * w a y) x := by
  obtain ⟨C, B, hC, hB, h⟩ := h
  obtain ⟨C', B', hC', hB', h'⟩ := h'
  refine ⟨C * C', B * B', mul_nonneg hC hC', mul_nonneg hB hB', ?_⟩
  filter_upwards [h, h'] with a h1 h2 l
  rw [abs_mul, mul_pow, mul_mul_mul_comm]
  exact mul_le_mul (h1 l) (h2 l) (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB _))

/-- Products of tame functions are tame. -/
theorem Tame.mul {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) : R.Tame fun y ↦ f y * g y :=
  EvenlyTame.tame (𝓕 := pure ()) (a := ()) (w := fun _ y ↦ f y * g y)
    (fun x ↦ (hf.evenly _ x).mul (hg.evenly _ x)) le_rfl

theorem EvenlyTame.const_mul (h : R.EvenlyTame 𝓕 w x) (c : ℝ) :
    R.EvenlyTame 𝓕 (fun a y ↦ c * w a y) x :=
  EvenlyTame.mul (v := fun _ _ ↦ c) ((tame_const c).evenly 𝓕 x) h

theorem EvenlyTame.sub (h : R.EvenlyTame 𝓕 v x) (h' : R.EvenlyTame 𝓕 w x) :
    R.EvenlyTame 𝓕 (fun a y ↦ v a y - w a y) x := by
  have h1 : R.EvenlyTame 𝓕 (fun a y ↦ v a y + -1 * w a y) x := h.add (h'.const_mul (-1))
  have e : (fun a y ↦ v a y + -1 * w a y) = fun a y ↦ v a y - w a y := by
    funext a y
    ring
  rwa [e] at h1

theorem EvenlyTame.sum {κ : Type*} {s : Finset κ} {w : κ → ι → Ω → ℝ}
    (h : ∀ i ∈ s, R.EvenlyTame 𝓕 (w i) x) :
    R.EvenlyTame 𝓕 (fun a y ↦ ∑ i ∈ s, w i a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (tame_const 0).evenly 𝓕 x
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- The values after one more ring. -/
theorem EvenlyTame.move (h : R.EvenlyTame 𝓕 w x) (i : I) :
    R.EvenlyTame 𝓕 (fun a y ↦ w a (R.move i y)) x := by
  obtain ⟨C, B, hC, hB, h⟩ := h
  refine ⟨C * B, B, mul_nonneg hC hB, hB, ?_⟩
  filter_upwards [h] with a h1 l
  have h2 := h1 (l ++ [i])
  rwa [run_concat, List.length_append, List.length_singleton, pow_succ', ← mul_assoc] at h2

variable [Fintype I]

theorem EvenlyTame.gen (h : R.EvenlyTame 𝓕 w x) : R.EvenlyTame 𝓕 (fun a ↦ R.gen (w a)) x := by
  have h1 : R.EvenlyTame 𝓕 (fun a y ↦ ∑ i, R.rate i * (w a (R.move i y) - w a y)) x :=
    EvenlyTame.sum fun i _ ↦ ((h.move i).sub h).const_mul (R.rate i)
  exact h1

/-- The means of a tame function at bounded times. -/
theorem Tame.evenly_semi {f : Ω → ℝ} (hf : R.Tame f) {τ : ι → ℝ} {T : ℝ}
    (hτ : ∀ᶠ a in 𝓕, |τ a| ≤ T) (x : Ω) : R.EvenlyTame 𝓕 (fun a ↦ R.semi (τ a) f) x := by
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  obtain ⟨D, hD⟩ : ∃ D, D = R.absTotal * (B + 1) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg R.absTotal_nonneg (by positivity)
  refine ⟨C * Real.exp (T * D), B, by positivity, hB, ?_⟩
  filter_upwards [hτ] with a ha l
  have h1 : ∀ n, |(R.gen ^ n) f (R.run x l)| ≤ C * B ^ l.length * D ^ n := fun n ↦ by
    refine (abs_gen_pow_le h n l).trans (le_of_eq ?_)
    rw [hD]
    ring
  have h2 := tsum_of_norm_bounded ((hasSum_exp (|τ a| * D)).mul_left (C * B ^ l.length))
    fun n ↦ (Real.norm_eq_abs _).trans_le (abs_expTerm_le h1 (τ a) n)
  rw [(hasSum_semi hf (τ a) (R.run x l)).tsum_eq, Real.norm_eq_abs] at h2
  have h3 : Real.exp (|τ a| * D) ≤ Real.exp (T * D) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha hD0)
  calc |R.semi (τ a) f (R.run x l)| ≤ C * B ^ l.length * Real.exp (|τ a| * D) := h2
    _ ≤ C * B ^ l.length * Real.exp (T * D) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * Real.exp (T * D) * B ^ l.length := by ring

/-! ### Limits inside the mean -/

theorem continuous_weight (R : Rings Ω I) (l : List I) : Continuous fun s ↦ R.weight s l := by
  unfold weight
  fun_prop

/-- A bound for the probability of a list that holds for all times up to `T`. -/
theorem abs_weight_le (R : Rings Ω I) {s T : ℝ} (hs : |s| ≤ T) (l : List I) :
    |R.weight s l| ≤ Real.exp (T * |R.total|) * (T ^ l.length / (l.length ! : ℝ)) *
      (l.map fun i ↦ |R.rate i|).prod := by
  have h1 : -(s * R.total) ≤ T * |R.total| :=
    calc -(s * R.total) ≤ |s * R.total| := neg_le_abs _
      _ = |s| * |R.total| := abs_mul _ _
      _ ≤ T * |R.total| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have h2 : 0 ≤ (l.map fun i ↦ |R.rate i|).prod := by
    rw [← abs_prod_map]
    exact abs_nonneg _
  have h3 : |s| ^ l.length / (l.length ! : ℝ) ≤ T ^ l.length / (l.length ! : ℝ) := by
    gcongr
  rw [weight, abs_mul, abs_mul, Real.abs_exp, abs_div, abs_pow, Nat.abs_cast, abs_prod_map]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.2 h1) h3 (by positivity) (Real.exp_pos _).le) h2

theorem summable_bound (R : Rings Ω I) {T C B : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    Summable fun l : List I ↦ Real.exp (T * |R.total|) * (T ^ l.length / (l.length ! : ℝ)) *
      (l.map fun i ↦ |R.rate i|).prod * (C * B ^ l.length) := by
  refine summable_of_sumLen (b := fun n ↦ Real.exp (T * |R.total|) * C *
    ((T * (R.absTotal * B)) ^ n / (n ! : ℝ))) ((hasSum_exp _).summable.mul_left _)
    fun n ↦ le_of_eq ?_
  have h1 : sumLen n (fun l : List I ↦
      |Real.exp (T * |R.total|) * (T ^ l.length / (l.length ! : ℝ)) *
        (l.map fun i ↦ |R.rate i|).prod * (C * B ^ l.length)|) =
      Real.exp (T * |R.total|) * (T ^ n / (n ! : ℝ)) * (C * B ^ n) *
        sumLen n fun l ↦ (l.map fun i ↦ |R.rate i|).prod := by
    rw [← sumLen_mul_left]
    refine sumLen_congr fun l hl ↦ ?_
    have h2 : 0 ≤ (l.map fun i ↦ |R.rate i|).prod := by
      rw [← abs_prod_map]
      exact abs_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) h2) (by positivity)), hl]
    ring
  rw [h1, sumLen_prod, absTotal, mul_pow, mul_pow]
  ring

theorem summable_of_bound {f : Ω → ℝ} {x : Ω} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length) (t : ℝ) :
    Summable fun l : List I ↦ R.weight t l * f (R.run x l) := by
  refine Summable.of_norm_bounded (R.summable_bound (abs_nonneg t) hC hB) fun l ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := R.abs_weight_le (le_refl |t|) l
  exact mul_le_mul h1 (h l) (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- **Limits can be taken inside the mean**, in the time and in the function together. -/
theorem tendsto_semi {τ : ι → ℝ} {t : ℝ} (hτ : Tendsto τ 𝓕 (𝓝 t)) {g : Ω → ℝ}
    (hb : R.EvenlyTame 𝓕 w x) (hw : ∀ y, Tendsto (fun a ↦ w a y) 𝓕 (𝓝 (g y))) :
    Tendsto (fun a ↦ R.semi (τ a) (w a) x) 𝓕 (𝓝 (R.semi t g x)) := by
  obtain ⟨C, B, hC, hB, h⟩ := hb
  have hT : ∀ᶠ a in 𝓕, |τ a| ≤ |t| + 1 :=
    (hτ.abs.eventually_lt_const (lt_add_one |t|)).mono fun _ ↦ le_of_lt
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓕)
    (f := fun a (l : List I) ↦ R.weight (τ a) l * w a (R.run x l))
    (g := fun l ↦ R.weight t l * g (R.run x l))
    (R.summable_bound (T := |t| + 1) (by positivity) hC hB)
    (fun l ↦ (((R.continuous_weight l).tendsto t).comp hτ).mul (hw (R.run x l))) (by
      filter_upwards [h, hT] with a h1 h2 l
      rw [Real.norm_eq_abs, abs_mul]
      have h3 := R.abs_weight_le h2 l
      exact mul_le_mul h3 (h1 l) (abs_nonneg _) ((abs_nonneg _).trans h3))
  exact key

/-! ### The derivative -/

/-- **The derivative of the mean of a function that changes with the time.** -/
theorem hasDerivAt_semi_moving {v v' : ℝ → Ω → ℝ} {t : ℝ} {x : Ω} (h0 : R.Tame (v t))
    (hv' : R.EvenlyTame (𝓝 t) v' x)
    (hd : ∀ᶠ s in 𝓝 t, ∀ y, HasDerivAt (fun r ↦ v r y) (v' s y) s) :
    HasDerivAt (fun s ↦ R.semi s (v s) x) (R.semi t (R.gen (v t)) x + R.semi t (v' t) x) t := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Ω → ℝ, q = fun s y ↦ (s - t)⁻¹ * (v s y - v t y) := ⟨_, rfl⟩
  have hqs : ∀ s y, q s y = (s - t)⁻¹ * (v s y - v t y) := fun s y ↦ by rw [hq]
  -- the quotients of differences have the bound of the derivatives
  have hqb : R.EvenlyTame (𝓝[≠] t) q x := by
    obtain ⟨C, B, hC, hB, h⟩ := hv'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hd)
    refine ⟨C, B, hC, hB, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
      with s hs hs' l
    have h1 := (convex_ball t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ v r (R.run x l)) (f' := fun r ↦ v' r (R.run x l))
      (fun r hr ↦ ((hball r hr).2 _).hasDerivWithinAt) (fun r hr ↦ (hball r hr).1 l)
      (Metric.mem_ball_self hε) hs'
    have h2 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hs)
    rw [hqs, abs_mul, abs_inv, inv_mul_le_iff₀ h2]
    exact h1.trans_eq (mul_comm _ _)
  have h3 : Tendsto (fun s ↦ R.semi s (q s) x) (𝓝[≠] t) (𝓝 (R.semi t (v' t) x)) := by
    refine tendsto_semi (tendsto_id.mono_left nhdsWithin_le_nhds) hqb fun y ↦ ?_
    refine (hasDerivAt_iff_tendsto_slope.1 (hd.self_of_nhds y)).congr fun s ↦ ?_
    rw [hqs, slope_def_field, div_eq_inv_mul]
  have h4 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_semi h0 t x)).add h3
  rw [hasDerivAt_iff_tendsto_slope]
  refine h4.congr' ?_
  obtain ⟨C, B, hC, hB, h⟩ := hqb
  filter_upwards [h, self_mem_nhdsWithin] with s hs hne
  have hne' : s - t ≠ 0 := sub_ne_zero.2 hne
  have h5 := ((summable_of_bound hC hB hs s).hasSum.mul_left (s - t)).add (h0.summable s x).hasSum
  have e1 : (fun l : List I ↦ (s - t) * (R.weight s l * q s (R.run x l)) +
      R.weight s l * v t (R.run x l)) = fun l ↦ R.weight s l * v s (R.run x l) := by
    funext l
    rw [hqs, mul_left_comm, mul_inv_cancel_left₀ hne']
    ring
  rw [e1] at h5
  have e2 : R.semi s (v s) x = (s - t) * R.semi s (q s) x + R.semi s (v t) x := h5.tsum_eq
  rw [slope_def_field, slope_def_field, e2, eq_div_iff hne', add_mul, div_mul_cancel₀ _ hne']
  ring

end KExclusionFlux.Growth.Rings
