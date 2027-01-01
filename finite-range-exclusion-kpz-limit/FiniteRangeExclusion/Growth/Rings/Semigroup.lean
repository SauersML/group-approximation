/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Defs
public import FiniteRangeExclusion.Growth.Rings.Lists

/-!
# The mean over the rings is a semigroup with generator `gen`

For a tame function `f` (every bounded function is tame, and so is the height at a site):

* `hasSum_semi`: `semi t f x = ∑ t ^ n / n ! * (gen ^ n f) x`.
* `semi_zero`, `semi_add`: `semi (s + t) f = semi s (semi t f)`.
* `hasDerivAt_semi`, `gen_semi`: the two equations of Kolmogorov.
* `Tame.gen_pow`, `Tame.semi`: the class of tame functions is kept.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Rings

variable {Ω I : Type*} (R : Rings Ω I)

theorem run_append (x : Ω) (l l' : List I) : R.run x (l ++ l') = R.run (R.run x l) l' :=
  List.foldl_append

theorem run_concat (x : Ω) (l : List I) (i : I) : R.run x (l ++ [i]) = R.move i (R.run x l) :=
  R.run_append x l [i]

variable {R} in
/-- Bounded functions are tame. -/
theorem tame_of_bounded {f : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) : R.Tame f := fun x ↦
  ⟨M, 1, (abs_nonneg _).trans (hf x), zero_le_one, fun l ↦ by
    rw [one_pow, mul_one]
    exact hf _⟩

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := norm_sub_le a b
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h

variable [Fintype I]

/-- The sum of the absolute values of the rates. -/
def absTotal : ℝ :=
  ∑ i, |R.rate i|

theorem absTotal_nonneg : 0 ≤ R.absTotal :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-! ### One ring of any clock -/

/-- The sum of the values of `f` after one ring, with the rates as weights. -/
def once : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f x := ∑ i, R.rate i * f (R.move i x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

theorem once_apply (f : Ω → ℝ) (x : Ω) : R.once f x = ∑ i, R.rate i * f (R.move i x) :=
  rfl

theorem gen_apply (f : Ω → ℝ) (x : Ω) :
    R.gen f x = ∑ i, R.rate i * (f (R.move i x) - f x) :=
  rfl

theorem gen_eq : R.gen = (-R.total) • (1 : Module.End ℝ (Ω → ℝ)) + R.once := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change ∑ i, R.rate i * (f (R.move i x) - f x) = -R.total * f x + ∑ i, R.rate i * f (R.move i x)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, total]
  ring

/-- `n` rings: the sum over all lists of length `n`. -/
theorem sumLen_run (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    sumLen n (fun l ↦ (l.map R.rate).prod * f (R.run x l)) = (R.once ^ n) f x := by
  induction n generalizing x with
  | zero =>
    rw [sumLen_zero, List.map_nil, List.prod_nil, one_mul, pow_zero, Module.End.one_apply]
    rfl
  | succ n ih =>
    rw [sumLen_succ, pow_succ', Module.End.mul_apply, once_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← ih, ← sumLen_mul_left]
    refine sumLen_congr fun l _ ↦ ?_
    rw [List.map_cons, List.prod_cons, mul_assoc]
    rfl

variable {R}

theorem sumLen_abs_le {f : Ω → ℝ} {x : Ω} {C B : ℝ}
    (h : ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length) (n : ℕ) :
    sumLen n (fun l ↦ |(l.map R.rate).prod * f (R.run x l)|) ≤ C * (R.absTotal * B) ^ n := by
  calc sumLen n (fun l ↦ |(l.map R.rate).prod * f (R.run x l)|)
      ≤ sumLen n fun l ↦ C * B ^ n * (l.map fun i ↦ |R.rate i|).prod := by
        refine sumLen_le fun l hl ↦ ?_
        have h1 := h l
        rw [hl] at h1
        rw [abs_mul, ← abs_prod_map, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = C * (R.absTotal * B) ^ n := by
        rw [sumLen_mul_left, sumLen_prod, mul_pow, absTotal]
        ring

theorem abs_once_pow_le {f : Ω → ℝ} {x : Ω} {C B : ℝ}
    (h : ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length) (n : ℕ) :
    |(R.once ^ n) f x| ≤ C * (R.absTotal * B) ^ n := by
  rw [← sumLen_run]
  exact (abs_sumLen_le n _).trans (sumLen_abs_le h n)

/-- The sum over all rings converges. -/
theorem Tame.summable {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) (x : Ω) :
    Summable fun l : List I ↦ R.weight t l * f (R.run x l) := by
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  refine summable_of_sumLen (b := fun n ↦ Real.exp (-(t * R.total)) *
    (C * ((|t| * (R.absTotal * B)) ^ n / (n ! : ℝ))))
    (((hasSum_exp _).summable.mul_left C).mul_left _) fun n ↦ ?_
  have h1 : sumLen n (fun l ↦ |R.weight t l * f (R.run x l)|) =
      Real.exp (-(t * R.total)) * (|t| ^ n / (n ! : ℝ)) *
        sumLen n fun l ↦ |(l.map R.rate).prod * f (R.run x l)| := by
    rw [← sumLen_mul_left]
    refine sumLen_congr fun l hl ↦ ?_
    rw [weight, hl, mul_assoc, abs_mul, abs_mul (Real.exp _), abs_div, abs_pow, Nat.abs_cast,
      Real.abs_exp]
  rw [h1]
  calc Real.exp (-(t * R.total)) * (|t| ^ n / (n ! : ℝ)) *
        sumLen n (fun l ↦ |(l.map R.rate).prod * f (R.run x l)|)
      ≤ Real.exp (-(t * R.total)) * (|t| ^ n / (n ! : ℝ)) * (C * (R.absTotal * B) ^ n) :=
        mul_le_mul_of_nonneg_left (sumLen_abs_le h n) (by positivity)
    _ = Real.exp (-(t * R.total)) * (C * ((|t| * (R.absTotal * B)) ^ n / (n ! : ℝ))) := by
        rw [mul_pow]
        ring

/-- The semigroup as a series in the powers of `once`. -/
theorem hasSum_semi_once {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) (x : Ω) :
    HasSum (fun n : ℕ ↦ Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ) * (R.once ^ n) f x))
      (R.semi t f x) := by
  have h := hasSum_sumLen (hf.summable t x)
  have e : (fun n ↦ sumLen n fun l : List I ↦ R.weight t l * f (R.run x l)) =
      fun n : ℕ ↦ Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ) * (R.once ^ n) f x) := by
    funext n
    rw [← sumLen_run, ← sumLen_mul_left, ← sumLen_mul_left]
    refine sumLen_congr fun l hl ↦ ?_
    rw [weight, hl]
    ring
  rw [e] at h
  exact h

/-! ### Adding a constant to the exponent -/

/-- If `∑ t ^ n / n ! * (A ^ n f) x = S`, then with `c + A` in place of `A` the sum is
`exp (c * t) * S`. -/
theorem hasSum_exp_add {A : Module.End ℝ (Ω → ℝ)} {f : Ω → ℝ} {x : Ω} {C D t S : ℝ}
    (h : ∀ n, |(A ^ n) f x| ≤ C * D ^ n)
    (hS : HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (A ^ n) f x) S) (c : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * ((c • (1 : Module.End ℝ (Ω → ℝ)) + A) ^ n) f x)
      (Real.exp (c * t) * S) := by
  have hF : Summable fun p : ℕ × ℕ ↦
      (c * t) ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ) * (A ^ p.2) f x) := by
    exact summable_mul_of_summable_norm (f := fun n : ℕ ↦ (c * t) ^ n / (n ! : ℝ))
      (g := fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (A ^ n) f x)
      (summable_norm_iff.2 (hasSum_exp (c * t)).summable)
      (summable_norm_iff.2 (summable_expSeries h t))
  have hP : HasSum (fun p : ℕ × ℕ ↦
      (c * t) ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ) * (A ^ p.2) f x))
      (Real.exp (c * t) * S) := (hasSum_exp (c * t)).mul hS hF
  have h1 := hasSum_antidiagonal hF
  rw [hP.tsum_eq] at h1
  have e : (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * ((c • (1 : Module.End ℝ (Ω → ℝ)) + A) ^ n) f x) =
      fun n : ℕ ↦ ∑ p ∈ antidiagonal n,
        (c * t) ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ) * (A ^ p.2) f x) := by
    funext n
    have e1 : ((c • (1 : Module.End ℝ (Ω → ℝ)) + A) ^ n) f x =
        ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * (c ^ p.1 * (A ^ p.2) f x) := by
      let ev : Module.End ℝ (Ω → ℝ) →+ ℝ :=
        { toFun := fun ψ ↦ ψ f x
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      change ev ((c • (1 : Module.End ℝ (Ω → ℝ)) + A) ^ n) = _
      rw [((Commute.one_left A).smul_left c).add_pow', map_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [map_nsmul, nsmul_eq_mul, smul_pow, one_pow, smul_mul_assoc, one_mul]
      rfl
    rw [e1, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain rfl := mem_antidiagonal.1 hp
    have h2 := choose_div_factorial p.1 p.2
    calc t ^ (p.1 + p.2) / ((p.1 + p.2)! : ℝ) *
          (((p.1 + p.2).choose p.1 : ℝ) * (c ^ p.1 * (A ^ p.2) f x))
        = ((p.1 + p.2).choose p.1 : ℝ) / ((p.1 + p.2)! : ℝ) *
          (t ^ (p.1 + p.2) * c ^ p.1 * (A ^ p.2) f x) := by ring
      _ = (c * t) ^ p.1 / (p.1 ! : ℝ) * (t ^ p.2 / (p.2 ! : ℝ) * (A ^ p.2) f x) := by
          rw [h2, mul_pow, pow_add]
          ring
  rw [e]
  exact h1

/-- **The semigroup is the exponential series of the generator.** -/
theorem hasSum_semi {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) (x : Ω) :
    HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R.gen ^ n) f x) (R.semi t f x) := by
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  have h1 := (summable_expSeries (abs_once_pow_le h) t).hasSum
  have h2 := hasSum_exp_add (abs_once_pow_le h) h1 (-R.total)
  have h3 := (hasSum_semi_once hf t x).unique (h1.mul_left _)
  rw [← gen_eq] at h2
  rw [h3]
  have e : -(t * R.total) = -R.total * t := by ring
  rw [e]
  exact h2

/-! ### Tame functions stay tame -/

theorem abs_gen_pow_le {f : Ω → ℝ} {x : Ω} {C B : ℝ}
    (h : ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length) (n : ℕ) :
    ∀ l : List I, |(R.gen ^ n) f (R.run x l)| ≤ C * (R.absTotal * (B + 1)) ^ n * B ^ l.length := by
  induction n with
  | zero =>
    intro l
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply]
    exact h l
  | succ n ih =>
    intro l
    rw [pow_succ', Module.End.mul_apply, gen_apply]
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (R.gen ^ n) f := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = C * (R.absTotal * (B + 1)) ^ n := ⟨_, rfl⟩
    rw [← hψ, ← hK] at ih
    rw [← hψ]
    calc |∑ i, R.rate i * (ψ (R.move i (R.run x l)) - ψ (R.run x l))|
        ≤ ∑ i, |R.rate i| * (K * B ^ (l.length + 1) + K * B ^ l.length) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_sub_le_add _ _).trans (add_le_add ?_ (ih l)))
            (abs_nonneg _)
          have h1 := ih (l ++ [i])
          rwa [run_concat, List.length_append, List.length_singleton] at h1
      _ = C * (R.absTotal * (B + 1)) ^ (n + 1) * B ^ l.length := by
          rw [← sum_mul]
          change R.absTotal * _ = _
          rw [hK]
          ring

theorem Tame.gen_pow {f : Ω → ℝ} (hf : R.Tame f) (n : ℕ) : R.Tame ((R.gen ^ n) f) := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  have h0 := R.absTotal_nonneg
  exact ⟨C * (R.absTotal * (B + 1)) ^ n, B, by positivity, hB, abs_gen_pow_le h n⟩

theorem Tame.gen {f : Ω → ℝ} (hf : R.Tame f) : R.Tame (R.gen f) := by
  have h := hf.gen_pow 1
  rwa [pow_one] at h

theorem abs_gen_pow_le_nil {f : Ω → ℝ} {x : Ω} {C B : ℝ}
    (h : ∀ l : List I, |f (R.run x l)| ≤ C * B ^ l.length) (n : ℕ) :
    |(R.gen ^ n) f x| ≤ C * (R.absTotal * (B + 1)) ^ n := by
  have h1 := abs_gen_pow_le h n []
  rwa [List.length_nil, pow_zero, mul_one] at h1

theorem Tame.semi {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) : R.Tame (R.semi t f) := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  obtain ⟨D, hD⟩ : ∃ D, D = R.absTotal * (B + 1) := ⟨_, rfl⟩
  refine ⟨C * Real.exp (|t| * D), B, by positivity, hB, fun l ↦ ?_⟩
  have h1 : ∀ n, |(R.gen ^ n) f (R.run x l)| ≤ C * B ^ l.length * D ^ n := fun n ↦ by
    refine (abs_gen_pow_le h n l).trans (le_of_eq ?_)
    rw [hD]
    ring
  have h2 := tsum_of_norm_bounded ((hasSum_exp (|t| * D)).mul_left (C * B ^ l.length))
    fun n ↦ (Real.norm_eq_abs _).trans_le (abs_expTerm_le h1 t n)
  rw [(hasSum_semi hf t (R.run x l)).tsum_eq, Real.norm_eq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-! ### The semigroup and its generator -/

theorem semi_zero {f : Ω → ℝ} (hf : R.Tame f) : R.semi 0 f = f := by
  funext x
  refine (hasSum_semi hf 0 x).unique ?_
  have h : HasSum (fun n : ℕ ↦ (0 : ℝ) ^ n / (n ! : ℝ) * (R.gen ^ n) f x)
      ((0 : ℝ) ^ 0 / (0 ! : ℝ) * (R.gen ^ 0) f x) :=
    hasSum_single 0 fun n hn ↦ by rw [zero_pow hn, zero_div, zero_mul]
  rwa [pow_zero, pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at h

/-- **The generator commutes with the semigroup.** -/
theorem gen_semi {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) : R.gen (R.semi t f) = R.semi t (R.gen f) := by
  funext x
  have h1 : HasSum (fun n : ℕ ↦ ∑ i, R.rate i * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f (R.move i x) -
      t ^ n / (n ! : ℝ) * (R.gen ^ n) f x))
      (∑ i, R.rate i * (R.semi t f (R.move i x) - R.semi t f x)) :=
    hasSum_sum fun i _ ↦
      ((hasSum_semi hf t (R.move i x)).sub (hasSum_semi hf t x)).mul_left (R.rate i)
  rw [gen_apply]
  refine h1.unique ?_
  have e : (fun n : ℕ ↦ ∑ i, R.rate i * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f (R.move i x) -
      t ^ n / (n ! : ℝ) * (R.gen ^ n) f x)) =
      fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R.gen ^ n) (R.gen f) x := by
    funext n
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, gen_apply, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [e]
  exact hasSum_semi hf.gen t x

theorem gen_pow_semi (t : ℝ) (n : ℕ) : ∀ {f : Ω → ℝ}, R.Tame f →
    (R.gen ^ n) (R.semi t f) = R.semi t ((R.gen ^ n) f) := by
  induction n with
  | zero =>
    intro f _
    rw [pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ n ih =>
    intro f hf
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, gen_semi hf, ih hf.gen]

/-- **The semigroup property.** -/
theorem semi_add {f : Ω → ℝ} (hf : R.Tame f) (s t : ℝ) :
    R.semi (s + t) f = R.semi s (R.semi t f) := by
  funext x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  have hD : 0 ≤ R.absTotal * (B + 1) := mul_nonneg R.absTotal_nonneg (by positivity)
  have h1 := hasSum_double hD (abs_gen_pow_le_nil h) s t
  rw [(hasSum_semi hf (s + t) x).tsum_eq] at h1
  have h2 := h1.prod_fiberwise (g := fun n : ℕ ↦ s ^ n / (n ! : ℝ) * R.semi t ((R.gen ^ n) f) x)
    fun n ↦ by
      have h3 := (hasSum_semi (hf.gen_pow n) t x).mul_left (s ^ n / (n ! : ℝ))
      refine h3.congr_fun fun k ↦ ?_
      rw [← Module.End.mul_apply, ← pow_add, add_comm k n]
      ring
  refine h2.unique ?_
  have h4 := hasSum_semi (hf.semi t) s x
  refine h4.congr_fun fun n ↦ ?_
  rw [gen_pow_semi t n hf]

/-- **The derivative in the time.** -/
theorem hasDerivAt_semi {f : Ω → ℝ} (hf : R.Tame f) (t : ℝ) (x : Ω) :
    HasDerivAt (fun s ↦ R.semi s f x) (R.semi t (R.gen f) x) t := by
  obtain ⟨C, B, _, _, h⟩ := hf x
  have h1 := hasDerivAt_expSeries (abs_gen_pow_le_nil h) t
  have e1 : (fun s : ℝ ↦ ∑' n : ℕ, s ^ n / (n ! : ℝ) * (R.gen ^ n) f x) = fun s ↦ R.semi s f x :=
    funext fun s ↦ (hasSum_semi hf s x).tsum_eq
  have e2 : ∑' n : ℕ, t ^ n / (n ! : ℝ) * (R.gen ^ (n + 1)) f x = R.semi t (R.gen f) x := by
    rw [← (hasSum_semi hf.gen t x).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ, Module.End.mul_apply]
  rw [e1, e2] at h1
  exact h1

end FiniteRangeExclusion.Growth.Rings
