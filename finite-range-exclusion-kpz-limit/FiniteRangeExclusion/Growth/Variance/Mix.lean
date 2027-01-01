/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# Four tools for means over the rings of Poisson clocks

* `semi_comp`: if a map of the states turns the generator of one rule into that of another, for the
  functions that matter, then it turns the means into each other.  In particular clocks that do
  nothing can be left out.
* `sum_semi`: if the generator multiplies a weighted sum over finitely many starts by `c`, then the
  mean at time `t` multiplies it by `exp (c * t)`.
* `semi_le_exp`: if `gen f ≤ c * f` along the rings from `x`, then `semi t f x ≤ exp (c * t) * f x`.
* `couple`: two rules that listen to the same clocks.

`tame_of_size` is a convenient way to see that a function is tame.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Variance

open Rings

variable {Ω Ω' I I' : Type*} [Fintype I] [Fintype I']

theorem gen_pow_succ (R : Rings Ω I) (n : ℕ) (f : Ω → ℝ) :
    (R.gen ^ (n + 1)) f = R.gen ((R.gen ^ n) f) := by
  rw [pow_succ', Module.End.mul_apply]

/-- **Change of states.** -/
theorem semi_comp {R : Rings Ω I} {R' : Rings Ω' I'} {e : Ω → Ω'} {P : (Ω' → ℝ) → Prop}
    (hP : ∀ g, P g → P (R'.gen g))
    (h : ∀ g, P g → ∀ x, R.gen (fun y ↦ g (e y)) x = R'.gen g (e x)) {g : Ω' → ℝ} (hg : P g)
    (hT : R.Tame fun y ↦ g (e y)) (hT' : R'.Tame g) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ g (e y)) x = R'.semi t g (e x) := by
  have h1 : ∀ n : ℕ, P ((R'.gen ^ n) g) ∧
      ∀ x, (R.gen ^ n) (fun y ↦ g (e y)) x = (R'.gen ^ n) g (e x) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ⟨hg, fun x ↦ rfl⟩
    | succ n ih =>
      have e3 : (R.gen ^ n) (fun y ↦ g (e y)) = fun y ↦ (R'.gen ^ n) g (e y) := funext ih.2
      rw [gen_pow_succ, gen_pow_succ, e3]
      exact ⟨hP _ ih.1, h _ ih.1⟩
  have h2 := hasSum_semi hT' t (e x)
  have h3 : (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R'.gen ^ n) g (e x)) =
      fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R.gen ^ n) (fun y ↦ g (e y)) x :=
    funext fun n ↦ by rw [(h1 n).2 x]
  rw [h3] at h2
  exact (hasSum_semi hT t x).unique h2

/-- **Eigenvalues for sums over starts.** -/
theorem sum_semi {κ : Type*} {R : Rings Ω I} {s : Finset κ} {w : κ → ℝ} {x : κ → Ω}
    {P : (Ω → ℝ) → Prop} {c : ℝ} (hP : ∀ f, P f → P (R.gen f))
    (h : ∀ f, P f → ∑ a ∈ s, w a * R.gen f (x a) = c * ∑ a ∈ s, w a * f (x a)) {f : Ω → ℝ}
    (hf : P f) (hT : R.Tame f) (t : ℝ) :
    ∑ a ∈ s, w a * R.semi t f (x a) = Real.exp (c * t) * ∑ a ∈ s, w a * f (x a) := by
  have h1 : ∀ n : ℕ, P ((R.gen ^ n) f) ∧
      ∑ a ∈ s, w a * (R.gen ^ n) f (x a) = c ^ n * ∑ a ∈ s, w a * f (x a) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      exact ⟨hf, rfl⟩
    | succ n ih =>
      rw [gen_pow_succ, h _ ih.1, ih.2, pow_succ']
      exact ⟨hP _ ih.1, (mul_assoc _ _ _).symm⟩
  have h2 : HasSum (fun n : ℕ ↦ ∑ a ∈ s, w a * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f (x a)))
      (∑ a ∈ s, w a * R.semi t f (x a)) :=
    hasSum_sum fun a _ ↦ (hasSum_semi hT t (x a)).mul_left (w a)
  have h3 : (fun n : ℕ ↦ ∑ a ∈ s, w a * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f (x a))) =
      fun n : ℕ ↦ (c * t) ^ n / (n ! : ℝ) * ∑ a ∈ s, w a * f (x a) := by
    funext n
    calc ∑ a ∈ s, w a * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f (x a))
        = t ^ n / (n ! : ℝ) * ∑ a ∈ s, w a * (R.gen ^ n) f (x a) := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
      _ = (c * t) ^ n / (n ! : ℝ) * ∑ a ∈ s, w a * f (x a) := by
          rw [(h1 n).2, mul_pow]
          ring
  rw [h3] at h2
  exact h2.unique ((hasSum_exp (c * t)).mul_right _)

theorem hasDerivAt_sq {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := by
  have e : (fun s ↦ f s ^ 2) = f * f := funext fun s ↦ sq (f s)
  rw [e]
  exact (h.mul h).congr_deriv (by ring)

theorem semi_mul_left (R : Rings Ω I) (t c : ℝ) (f : Ω → ℝ) (x : Ω) :
    R.semi t (fun y ↦ c * f y) x = c * R.semi t f x := by
  unfold semi
  rw [← tsum_mul_left]
  exact tsum_congr fun l ↦ mul_left_comm _ _ _

omit [Fintype I] in
theorem tame_add {R : Rings Ω I} {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) :
    R.Tame fun y ↦ f y + g y := by
  intro x
  obtain ⟨C, B, hC, hB, h2⟩ := hf x
  obtain ⟨C', B', hC', hB', h3⟩ := hg x
  refine ⟨C + C', max B B', by positivity, le_max_of_le_left hB, fun k ↦ ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add
    ((h2 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le_max_left _ _) _) hC))
    ((h3 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB' (le_max_right _ _) _) hC'))

theorem semi_add_fun {R : Rings Ω I} {f g : Ω → ℝ} (hf : R.Tame f)
    (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ f y + g y) x = R.semi t f x + R.semi t g x := by
  have h := (hf.summable t x).hasSum.add (hg.summable t x).hasSum
  have e : (fun l ↦ R.weight t l * (f (R.run x l) + g (R.run x l))) =
      fun l ↦ R.weight t l * f (R.run x l) + R.weight t l * g (R.run x l) :=
    funext fun l ↦ mul_add _ _ _
  unfold semi
  rw [e]
  exact h.tsum_eq

omit [Fintype I] in
theorem tame_mul_left {R : Rings Ω I} {f : Ω → ℝ} (hf : R.Tame f) (c : ℝ) :
    R.Tame fun y ↦ c * f y := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  refine ⟨|c| * C, B, by positivity, hB, fun l ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h l) (abs_nonneg c)

/-- **Growth.** -/
theorem semi_le_exp {R : Rings Ω I} (hR : R.Nonneg) {f : Ω → ℝ} (hf : R.Tame f) {c : ℝ} {x : Ω}
    (h : ∀ l, R.gen f (R.run x l) ≤ c * f (R.run x l)) {t : ℝ} (ht : 0 ≤ t) :
    R.semi t f x ≤ Real.exp (c * t) * f x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y ↦ Real.exp (-c * y) * R.semi y f x)
      (Real.exp (-c * s) * (R.semi s (R.gen f) x - c * R.semi s f x)) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) s := by
      simpa using (hasDerivAt_id' s).const_mul (-c)
    refine (h1.exp.mul (hasDerivAt_semi hf s x)).congr_deriv ?_
    ring
  have h2 : AntitoneOn (fun y ↦ Real.exp (-c * y) * R.semi y f x) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := Set.mem_Ici.1 (interior_subset hs)
    rw [(hd s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 ?_)
    rw [← semi_mul_left]
    exact semi_le_semi_of_run hR hs0 hf.gen (tame_mul_left hf c) h
  have h3 : Real.exp (-c * t) * R.semi t f x ≤ Real.exp (-c * 0) * R.semi 0 f x :=
    h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rw [mul_zero, Real.exp_zero, one_mul, semi_zero hf] at h3
  calc R.semi t f x = Real.exp (c * t) * (Real.exp (-c * t) * R.semi t f x) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * t) * f x := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-! ### Two rules with the same clocks -/

/-- The clocks of `R` also move a second state, by the maps `m`. -/
def couple (R : Rings Ω I) (m : I → Ω' → Ω') : Rings (Ω × Ω') I where
  rate := R.rate
  move i p := (R.move i p.1, m i p.2)

/-- The second state alone. -/
def second (R : Rings Ω I) (m : I → Ω' → Ω') : Rings Ω' I where
  rate := R.rate
  move := m

omit [Fintype I] in
theorem run_couple (R : Rings Ω I) (m : I → Ω' → Ω') (l : List I) : ∀ (x : Ω) (y : Ω'),
    (couple R m).run (x, y) l = (R.run x l, (second R m).run y l) := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i l ih => exact fun x y ↦ ih (R.move i x) (m i y)

theorem semi_couple_fst (R : Rings Ω I) (m : I → Ω' → Ω') (t : ℝ) (f : Ω → ℝ) (x : Ω) (y : Ω') :
    (couple R m).semi t (fun p ↦ f p.1) (x, y) = R.semi t f x := by
  unfold semi
  refine tsum_congr fun l ↦ ?_
  rw [run_couple]
  rfl

theorem semi_couple_snd (R : Rings Ω I) (m : I → Ω' → Ω') (t : ℝ) (f : Ω' → ℝ) (x : Ω) (y : Ω') :
    (couple R m).semi t (fun p ↦ f p.2) (x, y) = (second R m).semi t f y := by
  unfold semi
  refine tsum_congr fun l ↦ ?_
  rw [run_couple]
  rfl

/-! ### Tame functions -/

omit [Fintype I] in
/-- If the size of the state grows by at most two at each ring, then every function that is at most
exponential in the size is tame. -/
theorem tame_of_size {R : Rings Ω I} {S : Ω → ℤ → Prop} (h0 : ∀ x, ∃ K, 0 ≤ K ∧ S x K)
    (h1 : ∀ i x K, 0 ≤ K → S x K → S (R.move i x) (K + 2)) {f : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ x K, 0 ≤ K → S x K → |f x| ≤ a * Real.exp (b * K)) : R.Tame f := by
  intro x
  obtain ⟨K, hK, hx⟩ := h0 x
  have h2 : ∀ (l : List I) (y : Ω) (K : ℤ), 0 ≤ K → S y K → S (R.run y l) (K + 2 * l.length) := by
    intro l
    induction l with
    | nil =>
      intro y K _ hy
      have e : K + 2 * ((([] : List I).length : ℕ) : ℤ) = K := by simp
      rw [e]
      exact hy
    | cons i l ih =>
      intro y K hK hy
      have h3 := ih (R.move i y) (K + 2) (by omega) (h1 i y K hK hy)
      have e : K + 2 * (((i :: l).length : ℕ) : ℤ) = K + 2 + 2 * ((l.length : ℕ) : ℤ) := by
        rw [List.length_cons]
        push_cast
        ring
      rw [e]
      exact h3
  refine ⟨a * Real.exp (b * K), Real.exp (b * 2), by positivity, (Real.exp_pos _).le, fun l ↦ ?_⟩
  refine (hf _ _ (by omega) (h2 l x K hK hx)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-! ### Functions of the height at one site -/

/-- `F` grows at most exponentially. -/
def Mild (F : ℤ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ ∀ u K : ℤ, 0 ≤ K → -K ≤ u → u ≤ K → |F u| ≤ a * Real.exp (b * K)

theorem mild_exp (c d : ℝ) : Mild fun u ↦ Real.exp (c * (u - d)) := by
  refine ⟨Real.exp (-(c * d)), |c|, (Real.exp_pos _).le, fun u K _ h1 h2 ↦ ?_⟩
  rw [Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : |(u : ℝ)| ≤ K := by exact_mod_cast abs_le.2 ⟨h1, h2⟩
  have h4 : c * u ≤ |c| * K := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg c))
  linarith

theorem mild_sq (d : ℝ) : Mild fun u ↦ ((u : ℝ) - d) ^ 2 := by
  refine ⟨(1 + |d|) ^ 2, 2, by positivity, fun u K hK h1 h2 ↦ ?_⟩
  have h3 : |(u : ℝ)| ≤ K := by exact_mod_cast abs_le.2 ⟨h1, h2⟩
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  have h4 : |(u : ℝ) - d| ≤ (1 + |d|) * Real.exp K := by
    have h5 := Real.add_one_le_exp (K : ℝ)
    have h6 : |(u : ℝ) - d| ≤ |(u : ℝ)| + |d| := abs_sub_le_add _ _
    have h7 := mul_nonneg (abs_nonneg d) hK'
    have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1 + |d|)
    nlinarith
  have e : |((u : ℝ) - d) ^ 2| = |(u : ℝ) - d| ^ 2 := abs_pow _ 2
  refine (le_of_eq e).trans ?_
  have h9 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [mul_pow, ← Real.exp_nat_mul] at h9
  exact_mod_cast h9

theorem mild_id : Mild fun u ↦ (u : ℝ) := by
  refine ⟨1, 1, zero_le_one, fun u K _ h1 h2 ↦ ?_⟩
  have h3 : |(u : ℝ)| ≤ K := by exact_mod_cast abs_le.2 ⟨h1, h2⟩
  have h5 := Real.add_one_le_exp (K : ℝ)
  rw [one_mul, one_mul]
  linarith

end FiniteRangeExclusion.Growth.Variance
