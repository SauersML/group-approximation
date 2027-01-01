/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# The adjoint rule, and how a measure grows

Let `R'` be the adjoint of `R` for the weights `μ`, up to the growth constant `c` (`IsAdjoint`).

* `IsAdjoint.kernel`: the flow from `x` to `y` in time `t` is `exp (c * t)` times the flow of `R'`
  from `y` to `x`.
* `IsAdjoint.pairing`: `∑ μ * g * semi t f = exp (c * t) * ∑ μ * semi' t g * f` for bounded `g` and
  summable `f`, both sides converging absolutely.
* `IsAdjoint.sum_semi`: `∑ μ * semi t f = exp (c * t) * ∑ μ * f`.  For `c = 0` the measure is
  invariant.
* `IsAdjoint.hasSum_inflow`: what flows into a state when a clock rings.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Rings

variable {Ω I I' : Type*} [Fintype I] [Fintype I']

/-! ### Functions that are one in a single state -/

open Classical in
/-- The function that is `1` in the state `y` and `0` elsewhere. -/
noncomputable def ind (y z : Ω) : ℝ :=
  if z = y then 1 else 0

theorem ind_self (y : Ω) : ind y y = 1 :=
  if_pos rfl

theorem ind_of_ne {y z : Ω} (h : z ≠ y) : ind y z = 0 :=
  if_neg h

theorem ind_nonneg (y z : Ω) : 0 ≤ ind y z := by
  by_cases h : z = y
  · rw [h, ind_self]
    exact zero_le_one
  · rw [ind_of_ne h]

theorem abs_ind_le (y z : Ω) : |ind y z| ≤ 1 := by
  by_cases h : z = y
  · rw [h, ind_self, abs_one]
  · rw [ind_of_ne h, abs_zero]
    exact zero_le_one

omit [Fintype I] in
theorem tame_ind (R : Rings Ω I) (y : Ω) : R.Tame (ind y) :=
  tame_of_bounded (abs_ind_le y)

theorem hasSum_ind (ψ : Ω → ℝ) (z : Ω) : HasSum (fun y ↦ ind y z * ψ y) (ψ z) := by
  have h : HasSum (fun y ↦ ind y z * ψ y) (ind z z * ψ z) :=
    hasSum_single z fun y hy ↦ by rw [ind_of_ne hy.symm, zero_mul]
  rwa [ind_self, one_mul] at h

theorem jump_eq_once (R : Rings Ω I) (x y : Ω) : R.jump x y = R.once (ind y) x := by
  rw [once_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : R.move i x = y
  · rw [if_pos h, h, ind_self, mul_one]
  · rw [if_neg h, ind_of_ne h, mul_zero]

/-- After `n` rings, a function is the sum of its values with the numbers of ways as weights. -/
theorem hasSum_once_pow (R : Rings Ω I) (ψ : Ω → ℝ) (n : ℕ) (x : Ω) :
    HasSum (fun y ↦ (R.once ^ n) (ind y) x * ψ y) ((R.once ^ n) ψ x) := by
  have h : HasSum (fun y ↦ ∑ v : Fin n → I, ((List.ofFn v).map R.rate).prod *
      (ind y (R.run x (List.ofFn v)) * ψ y))
      (∑ v : Fin n → I, ((List.ofFn v).map R.rate).prod * ψ (R.run x (List.ofFn v))) :=
    hasSum_sum fun v _ ↦ (hasSum_ind ψ _).mul_left _
  have e : (R.once ^ n) ψ x =
      ∑ v : Fin n → I, ((List.ofFn v).map R.rate).prod * ψ (R.run x (List.ofFn v)) :=
    (sumLen_run R ψ n x).symm
  have e' : (fun y ↦ (R.once ^ n) (ind y) x * ψ y) = fun y ↦ ∑ v : Fin n → I,
      ((List.ofFn v).map R.rate).prod * (ind y (R.run x (List.ofFn v)) * ψ y) := funext fun y ↦ by
    rw [← sumLen_run, sumLen, sum_mul]
    exact sum_congr rfl fun v _ ↦ mul_assoc _ _ _
  rw [e, e']
  exact h

/-! ### A clock without effect -/

/-- One more clock, which rings at rate `α` and does nothing. -/
def withIdle (R : Rings Ω I) (α : ℝ) : Rings Ω (Option I) where
  rate o := o.elim α R.rate
  move o := o.elim id R.move

theorem gen_withIdle (R : Rings Ω I) (α : ℝ) : (R.withIdle α).gen = R.gen := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [gen_apply, gen_apply, Fintype.sum_option]
  change α * (f x - f x) + _ = _
  rw [sub_self, mul_zero, zero_add]
  rfl

theorem semi_withIdle (R : Rings Ω I) (α t : ℝ) {f : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    (R.withIdle α).semi t f = R.semi t f := by
  funext x
  have h := hasSum_semi (R := R.withIdle α) (tame_of_bounded hf) t x
  rw [gen_withIdle] at h
  exact h.unique (hasSum_semi (tame_of_bounded hf) t x)

theorem total_withIdle (R : Rings Ω I) (α : ℝ) : (R.withIdle α).total = α + R.total := by
  rw [total, Fintype.sum_option]
  rfl

theorem jump_withIdle (R : Rings Ω I) (α : ℝ) (x y : Ω) :
    (R.withIdle α).jump x y = α * ind y x + R.jump x y := by
  rw [jump_eq_once, jump_eq_once, once_apply, Fintype.sum_option]
  rfl

theorem jump_self (R : Rings Ω I) (x : Ω) : R.jump x x = R.total - R.leave x := by
  rw [eq_sub_iff_add_eq, jump, leave, total, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : R.move i x = x
  · rw [if_pos h, if_pos h, add_zero]
  · rw [if_neg h, if_neg h, zero_add]

/-! ### The flow between two states -/

variable {μ : Ω → ℝ} {R : Rings Ω I} {R' : Rings Ω I'} {c : ℝ}

/-- `n` rings of two rules whose jumps are exchanged by `μ`, rings without effect included. -/
theorem once_pow_kernel (h : ∀ x y, μ x * R.jump x y = μ y * R'.jump y x) (n : ℕ) :
    ∀ x y, μ x * (R.once ^ n) (ind y) x = μ y * (R'.once ^ n) (ind x) y := by
  induction n with
  | zero =>
    intro x y
    rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    by_cases hxy : x = y
    · rw [hxy]
    · rw [ind_of_ne hxy, ind_of_ne (Ne.symm hxy), mul_zero, mul_zero]
  | succ n ih =>
    intro x y
    have h1 := (hasSum_once_pow R ((R.once ^ n) (ind y)) 1 x).mul_left (μ x)
    have h2 := (hasSum_once_pow R' (R'.once (ind x)) n y).mul_left (μ y)
    rw [pow_one, ← Module.End.mul_apply, ← pow_succ'] at h1
    rw [← Module.End.mul_apply, ← pow_succ] at h2
    refine h1.unique (h2.congr_fun fun z ↦ ?_)
    have h3 := h x z
    have h4 := ih z y
    rw [jump_eq_once, jump_eq_once] at h3
    calc μ x * (R.once (ind z) x * (R.once ^ n) (ind y) z)
        = μ x * R.once (ind z) x * (R.once ^ n) (ind y) z := by ring
      _ = R'.once (ind x) z * (μ z * (R.once ^ n) (ind y) z) := by
          rw [h3]
          ring
      _ = μ y * ((R'.once ^ n) (ind z) y * R'.once (ind x) z) := by
          rw [h4]
          ring

/-- With one more clock of the right rate the adjoint rule also has the right number of rings
without effect. -/
theorem IsAdjoint.jump_withIdle (h : IsAdjoint μ R R' c) (x y : Ω) :
    μ x * R.jump x y = μ y * (R'.withIdle (R.total + c - R'.total)).jump y x := by
  rw [Rings.jump_withIdle]
  by_cases hxy : x = y
  · subst hxy
    rw [ind_self, jump_self, jump_self]
    linear_combination h.leave_eq x
  · rw [ind_of_ne (Ne.symm hxy), mul_zero, zero_add]
    exact h.jump_eq x y hxy

/-- What flows into the state `y` when a clock rings, rings without effect included. -/
theorem IsAdjoint.hasSum_inflow (h : IsAdjoint μ R R' c) (y : Ω) :
    HasSum (fun x ↦ μ x * R.jump x y) ((c + R.total) * μ y) := by
  have h1 := (hasSum_once_pow (R'.withIdle (R.total + c - R'.total)) (fun _ ↦ 1) 1 y).mul_left (μ y)
  have h2 : ((R'.withIdle (R.total + c - R'.total)).once ^ 1) (fun _ ↦ 1) y = c + R.total := by
    rw [pow_one, once_apply]
    simp only [mul_one]
    change (R'.withIdle (R.total + c - R'.total)).total = _
    rw [total_withIdle]
    ring
  rw [h2, mul_comm (μ y)] at h1
  refine h1.congr_fun fun x ↦ ?_
  rw [h.jump_withIdle, pow_one, mul_one, jump_eq_once]

/-- **The flow from `x` to `y` is `exp (c * t)` times the flow of the adjoint rule from `y` to
`x`.** -/
theorem IsAdjoint.kernel (h : IsAdjoint μ R R' c) (t : ℝ) (x y : Ω) :
    μ x * R.semi t (ind y) x = Real.exp (c * t) * (μ y * R'.semi t (ind x) y) := by
  obtain ⟨S, hS⟩ : ∃ S, S = R'.withIdle (R.total + c - R'.total) := ⟨_, rfl⟩
  have h1 : ∀ x y, μ x * R.jump x y = μ y * S.jump y x := by
    rw [hS]
    exact h.jump_withIdle
  have h2 := (hasSum_semi_once (tame_ind R y) t x).mul_left (μ x)
  have h3 := (hasSum_semi_once (tame_ind S x) t y).mul_left (Real.exp (c * t) * μ y)
  have h4 : S.total = R.total + c := by
    rw [hS, total_withIdle]
    ring
  have h5 : S.semi t (ind x) y = R'.semi t (ind x) y := by
    rw [hS, semi_withIdle R' _ t (abs_ind_le x)]
  rw [← h5, ← mul_assoc]
  refine h2.unique (h3.congr_fun fun n ↦ ?_)
  have h6 := once_pow_kernel h1 n x y
  have h7 : Real.exp (c * t) * Real.exp (-(t * S.total)) = Real.exp (-(t * R.total)) := by
    rw [← Real.exp_add, h4]
    congr 1
    ring
  calc μ x * (Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ) * (R.once ^ n) (ind y) x))
      = Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * (μ x * (R.once ^ n) (ind y) x) := by ring
    _ = Real.exp (c * t) * μ y *
          (Real.exp (-(t * S.total)) * (t ^ n / (n ! : ℝ) * (S.once ^ n) (ind x) y)) := by
        rw [h6, ← h7]
        ring

/-! ### Means as sums over the end -/

theorem semi_ind_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (x y : Ω) : 0 ≤ R.semi t (ind y) x :=
  tsum_nonneg fun l ↦ mul_nonneg (weight_nonneg hR ht l) (ind_nonneg _ _)

/-- If the sum over the end converges absolutely, it is the mean over the rings. -/
theorem semi_eq_tsum (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {x : Ω}
    (hf : Summable fun y ↦ R.semi t (ind y) x * |f y|) :
    R.semi t f x = ∑' y, R.semi t (ind y) x * f y := by
  have h1 : ∀ y, HasSum (fun l : List I ↦ R.weight t l * ind y (R.run x l)) (R.semi t (ind y) x) :=
    fun y ↦ ((tame_ind R y).summable t x).hasSum
  have h2 : Summable (Function.uncurry fun (y : Ω) (l : List I) ↦
      R.weight t l * ind y (R.run x l) * f y) := by
    refine Summable.of_abs ?_
    have e : ∀ (y : Ω) (l : List I), |R.weight t l * ind y (R.run x l) * f y| =
        R.weight t l * ind y (R.run x l) * |f y| := fun y l ↦ by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_nonneg hR ht l) (ind_nonneg _ _))]
    refine (summable_prod_of_nonneg fun p ↦ abs_nonneg _).2 ⟨fun y ↦ ?_, ?_⟩
    · exact (((h1 y).mul_right |f y|).summable).congr fun l ↦ (e y l).symm
    · refine hf.congr fun y ↦ ?_
      rw [← ((h1 y).mul_right |f y|).tsum_eq]
      exact tsum_congr fun l ↦ (e y l).symm
  have h3 := h2.tsum_comm
  have h4 : ∀ l : List I, ∑' y, R.weight t l * ind y (R.run x l) * f y =
      R.weight t l * f (R.run x l) := fun l ↦ by
    have h5 := (hasSum_ind f (R.run x l)).mul_left (R.weight t l)
    rw [← h5.tsum_eq]
    exact tsum_congr fun y ↦ mul_assoc _ _ _
  calc R.semi t f x = ∑' l : List I, ∑' y, R.weight t l * ind y (R.run x l) * f y :=
        tsum_congr fun l ↦ (h4 l).symm
    _ = ∑' y, ∑' l : List I, R.weight t l * ind y (R.run x l) * f y := h3
    _ = ∑' y, R.semi t (ind y) x * f y := tsum_congr fun y ↦ ((h1 y).mul_right (f y)).tsum_eq

theorem hasSum_semi_ind (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (x : Ω) :
    HasSum (fun y ↦ R.semi t (ind y) x) 1 := by
  have h1 : Summable (Function.uncurry fun (l : List I) (y : Ω) ↦
      R.weight t l * ind y (R.run x l)) := by
    refine (summable_prod_of_nonneg fun p ↦
      mul_nonneg (weight_nonneg hR ht p.1) (ind_nonneg _ _)).2 ⟨fun l ↦ ?_, ?_⟩
    · have h2 := ((hasSum_ind (fun _ ↦ 1) (R.run x l)).mul_left (R.weight t l)).summable
      exact h2.congr fun y ↦ by rw [mul_one]
    · refine (R.hasSum_weight t).summable.congr fun l ↦ ?_
      have h2 := (hasSum_ind (fun _ ↦ 1) (R.run x l)).mul_left (R.weight t l)
      rw [mul_one] at h2
      rw [← h2.tsum_eq]
      exact tsum_congr fun y ↦ by
        change _ = R.weight t l * ind y (R.run x l)
        rw [mul_one]
  have h2 : Summable fun y ↦ R.semi t (ind y) x := h1.prod_symm.prod
  have h3 : Summable fun y ↦ R.semi t (ind y) x * |(fun _ : Ω ↦ (1 : ℝ)) y| :=
    h2.congr fun y ↦ by rw [abs_one, mul_one]
  have h4 := semi_eq_tsum hR ht h3
  rw [semi_const] at h4
  have h5 : ∑' y, R.semi t (ind y) x = 1 := by
    rw [h4]
    exact tsum_congr fun y ↦ (mul_one _).symm
  rw [← h5]
  exact h2.hasSum

/-- For bounded functions the mean over the rings is the sum over the end. -/
theorem semi_eq_tsum_of_bounded (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : Ω) : R.semi t f x = ∑' y, R.semi t (ind y) x * f y :=
  semi_eq_tsum hR ht (Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg (semi_ind_nonneg hR ht x y) (abs_nonneg _))
    (fun y ↦ mul_le_mul_of_nonneg_left (hf y) (semi_ind_nonneg hR ht x y))
    ((hasSum_semi_ind hR ht x).summable.mul_right M))

/-! ### The pairing -/

/-- **The adjoint semigroup.**  For bounded `g` and summable `f` both sums converge absolutely. -/
theorem IsAdjoint.pairing (h : IsAdjoint μ R R' c) (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg)
    (hR' : R'.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f g : Ω → ℝ} {M : ℝ}
    (hf : Summable fun x ↦ μ x * |f x|) (hg : ∀ x, |g x| ≤ M) :
    (Summable fun x ↦ μ x * |R.semi t f x|) ∧
      ∑' x, μ x * (g x * R.semi t f x) =
        Real.exp (c * t) * ∑' x, μ x * (R'.semi t g x * f x) := by
  have hk : ∀ x y, 0 ≤ μ x * R.semi t (ind y) x := fun x y ↦
    mul_nonneg (hμ x) (semi_ind_nonneg hR ht x y)
  -- the joint sum over the start `x` and the end `y`
  have h1 : Summable (Function.uncurry fun (y x : Ω) ↦ μ x * R.semi t (ind y) x * |f y|) := by
    have e : ∀ y : Ω, HasSum (fun x ↦ μ x * R.semi t (ind y) x * |f y|)
        (Real.exp (c * t) * (μ y * |f y|)) := fun y ↦ by
      have h2 := (hasSum_semi_ind hR' ht y).mul_left (Real.exp (c * t) * (μ y * |f y|))
      rw [mul_one] at h2
      refine h2.congr_fun fun x ↦ ?_
      rw [h.kernel t x y]
      ring
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hk p.2 p.1) (abs_nonneg _)).2
      ⟨fun y ↦ (e y).summable, ?_⟩
    exact (hf.mul_left (Real.exp (c * t))).congr fun y ↦ (e y).tsum_eq.symm
  have h2 : Summable (Function.uncurry fun (x y : Ω) ↦ μ x * R.semi t (ind y) x * |f y|) :=
    h1.prod_symm
  have hM : ∀ x : Ω, 0 ≤ M := fun x ↦ (abs_nonneg _).trans (hg x)
  have h3 : Summable (Function.uncurry fun (x y : Ω) ↦
      g x * (μ x * R.semi t (ind y) x * f y)) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
      (h2.mul_left M))
    change |g p.1 * (μ p.1 * R.semi t (ind p.2) p.1 * f p.2)| ≤
      M * (μ p.1 * R.semi t (ind p.2) p.1 * |f p.2|)
    rw [abs_mul, abs_mul (μ p.1 * _), abs_of_nonneg (hk p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (hg p.1) (mul_nonneg (hk p.1 p.2) (abs_nonneg _))
  -- the mean over the rings as a sum over the end
  have h4 : ∀ x, HasSum (fun y ↦ μ x * R.semi t (ind y) x * f y) (μ x * R.semi t f x) := fun x ↦ by
    have h5 : Summable fun y ↦ μ x * R.semi t (ind y) x * |f y| := h2.prod_factor x
    rcases (hμ x).eq_or_lt with h6 | h6
    · rw [← h6, zero_mul]
      exact hasSum_zero.congr_fun fun y ↦ by rw [zero_mul, zero_mul]
    · have h7 : Summable fun y ↦ R.semi t (ind y) x * |f y| := by
        refine (h5.mul_left (μ x)⁻¹).congr fun y ↦ ?_
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h6.ne', one_mul]
      have h8 : Summable fun y ↦ R.semi t (ind y) x * f y := by
        refine Summable.of_abs (h7.congr fun y ↦ ?_)
        rw [abs_mul, abs_of_nonneg (semi_ind_nonneg hR ht x y)]
      rw [semi_eq_tsum hR ht h7]
      exact (h8.hasSum.mul_left (μ x)).congr_fun fun y ↦ mul_assoc _ _ _
  constructor
  · have h5 : Summable fun x ↦ ∑' y, μ x * R.semi t (ind y) x * |f y| := h2.prod
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hμ x) (abs_nonneg _)) (fun x ↦ ?_) h5
    have h6 : Summable fun y ↦ μ x * R.semi t (ind y) x * |f y| := h2.prod_factor x
    have h7 := tsum_of_norm_bounded (f := fun y ↦ μ x * R.semi t (ind y) x * f y) h6.hasSum
      fun y ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk x y)]
    rwa [(h4 x).tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ x)] at h7
  · calc ∑' x, μ x * (g x * R.semi t f x)
        = ∑' x, ∑' y, g x * (μ x * R.semi t (ind y) x * f y) := by
          refine tsum_congr fun x ↦ ?_
          rw [((h4 x).mul_left (g x)).tsum_eq]
          ring
      _ = ∑' y, ∑' x, g x * (μ x * R.semi t (ind y) x * f y) := h3.tsum_comm.symm
      _ = ∑' y, Real.exp (c * t) * (μ y * (R'.semi t g y * f y)) := by
          refine tsum_congr fun y ↦ ?_
          rw [semi_eq_tsum_of_bounded hR' ht hg y, ← tsum_mul_right, ← tsum_mul_left,
            ← tsum_mul_left]
          refine tsum_congr fun x ↦ ?_
          rw [h.kernel t x y]
          ring
      _ = Real.exp (c * t) * ∑' x, μ x * (R'.semi t g x * f x) := tsum_mul_left

/-- **The measure grows by the factor `exp (c * t)`.**  For `c = 0` it is invariant. -/
theorem IsAdjoint.sum_semi (h : IsAdjoint μ R R' c) (hμ : ∀ x, 0 ≤ μ x) (hR : R.Nonneg)
    (hR' : R'.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : Summable fun x ↦ μ x * |f x|) :
    ∑' x, μ x * R.semi t f x = Real.exp (c * t) * ∑' x, μ x * f x := by
  have h1 := (h.pairing hμ hR hR' ht hf (g := fun _ ↦ 1) (M := 1) fun _ ↦ abs_one.le).2
  simpa only [semi_const, one_mul] using h1

/-- The adjoint of the adjoint is the rule itself, with the opposite growth constant. -/
theorem IsAdjoint.symm (h : IsAdjoint μ R R' c) : IsAdjoint μ R' R (-c) where
  jump_eq x y hxy := (h.jump_eq y x (Ne.symm hxy)).symm
  leave_eq x := by linear_combination -(h.leave_eq x)

end FiniteRangeExclusion.Growth.Rings
