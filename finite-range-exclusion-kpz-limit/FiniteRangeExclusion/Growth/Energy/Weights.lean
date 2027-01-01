/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Energy.Statement
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# The weights at a later time

If one ring of the clocks multiplies the weights `μ` by `lam + total rate` (`GrowsAt`), then the rule
multiplies them by `exp (lam * t)` in time `t`: this is `tsum_weight`, for every nonnegative function
on the states, bounded or not.  `mass_semi` is the same for the mean of a function.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat ENNReal

namespace FiniteRangeExclusion.Growth.Energy

variable {Ω I : Type*}

/-! ### Sums over the rings -/

theorem sum_fin_cons [Fintype I] {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n + 1) → I) → M) :
    ∑ v, F v = ∑ i, ∑ v : Fin n → I, F (Fin.cons i v) := by
  have h1 : ∑ p : I × (Fin n → I), F (Fin.cons p.1 p.2) = ∑ v, F v :=
    Equiv.sum_comp (Fin.consEquiv fun _ ↦ I : I × (Fin n → I) ≃ (Fin (n + 1) → I)) F
  rw [← h1]
  exact Fintype.sum_prod_type' fun (i : I) (v : Fin n → I) ↦ F (Fin.cons i v)

/-- A sum over all lists, sorted by their length. -/
theorem tsum_list [Fintype I] (F : List I → ℝ≥0∞) :
    ∑' l, F l = ∑' n : ℕ, ∑ v : Fin n → I, F (List.ofFn v) := by
  have h1 : ∑' p : Σ n : ℕ, Fin n → I, F (List.ofFn p.2) = ∑' l, F l :=
    (List.equivSigmaTuple (α := I)).symm.tsum_eq F
  have h2 : ∑' p : Σ n : ℕ, Fin n → I, F (List.ofFn p.2) =
      ∑' (n : ℕ) (v : Fin n → I), F (List.ofFn v) :=
    ENNReal.tsum_sigma fun (n : ℕ) (v : Fin n → I) ↦ F (List.ofFn v)
  rw [← h1, h2]
  exact tsum_congr fun n ↦ tsum_fintype _

theorem sum_tsum_comm {κ α : Type*} (s : Finset κ) (F : κ → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' x, F i x = ∑' x, ∑ i ∈ s, F i x :=
  (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm

variable [Fintype I] {R : Rings Ω I} {μ : Ω → ℝ} {lam : ℝ}

theorem jump_nonneg (hR : R.Nonneg) (x y : Ω) : 0 ≤ R.jump x y := by
  unfold Rings.jump
  exact sum_nonneg fun i _ ↦ by
    split_ifs
    · exact hR i
    · exact le_rfl

/-! ### One ring -/

/-- One ring multiplies the weights by `lam + total rate`. -/
theorem tsum_inflow (h : GrowsAt R μ lam) (ψ : Ω → ℝ≥0∞) :
    ∑' x, ∑ i, ENNReal.ofReal (μ x * R.rate i) * ψ (R.move i x) =
      ENNReal.ofReal (lam + R.total) * ∑' x, ENNReal.ofReal (μ x) * ψ x := by
  classical
  have h1 : ∀ x y, ENNReal.ofReal (μ x * R.jump x y) =
      ∑ i, if R.move i x = y then ENNReal.ofReal (μ x * R.rate i) else 0 := by
    intro x y
    have e : μ x * R.jump x y = ∑ i, if R.move i x = y then μ x * R.rate i else 0 := by
      rw [Rings.jump, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hxy : R.move i x = y
      · rw [if_pos hxy, if_pos hxy]
      · rw [if_neg hxy, if_neg hxy, mul_zero]
    have e0 : ∀ i ∈ (univ : Finset I), 0 ≤ if R.move i x = y then μ x * R.rate i else 0 := by
      intro i _
      split_ifs
      · exact mul_nonneg (h.nonneg x) (h.rates i)
      · exact le_rfl
    rw [e, ENNReal.ofReal_sum_of_nonneg e0]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hxy : R.move i x = y
    · rw [if_pos hxy, if_pos hxy]
    · rw [if_neg hxy, if_neg hxy, ENNReal.ofReal_zero]
  have h2 : ∀ x, ∑ i, ENNReal.ofReal (μ x * R.rate i) * ψ (R.move i x) =
      ∑' y, ENNReal.ofReal (μ x * R.jump x y) * ψ y := by
    intro x
    have e1 : ∀ i, ENNReal.ofReal (μ x * R.rate i) * ψ (R.move i x) =
        ∑' y, (if R.move i x = y then ENNReal.ofReal (μ x * R.rate i) else 0) * ψ y := by
      intro i
      rw [tsum_eq_single (R.move i x), if_pos rfl]
      intro y hy
      rw [if_neg (Ne.symm hy), zero_mul]
    have e2 : ∀ y, ENNReal.ofReal (μ x * R.jump x y) * ψ y =
        ∑ i, (if R.move i x = y then ENNReal.ofReal (μ x * R.rate i) else 0) * ψ y := by
      intro y
      rw [h1, sum_mul]
    rw [sum_congr rfl fun i _ ↦ e1 i, tsum_congr e2]
    exact sum_tsum_comm _ _
  have h3 : ∀ y, ∑' x, ENNReal.ofReal (μ x * R.jump x y) =
      ENNReal.ofReal ((lam + R.total) * μ y) := by
    intro y
    rw [← (h.inflow y).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (h.nonneg x) (jump_nonneg h.rates x y)) (h.inflow y).summable]
  rw [tsum_congr h2, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [ENNReal.tsum_mul_right, h3, ENNReal.ofReal_mul h.add_nonneg, mul_assoc]

/-! ### Any number of rings -/

theorem weight_ofFn (t : ℝ) {n : ℕ} (v : Fin n → I) : R.weight t (List.ofFn v) =
    Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) * ∏ j, R.rate (v j) := by
  simp only [Rings.weight, List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

omit [Fintype I] in
theorem prod_rate_nonneg (hR : R.Nonneg) {n : ℕ} (v : Fin n → I) : 0 ≤ ∏ j, R.rate (v j) :=
  prod_nonneg fun j _ ↦ hR (v j)

/-- `n` rings multiply the weights by the `n`th power. -/
theorem sum_tuples (h : GrowsAt R μ lam) (ψ : Ω → ℝ≥0∞) (n : ℕ) :
    ∑ v : Fin n → I, ∑' x,
        ENNReal.ofReal (μ x * ∏ j, R.rate (v j)) * ψ (R.run x (List.ofFn v)) =
      ENNReal.ofReal (lam + R.total) ^ n * ∑' x, ENNReal.ofReal (μ x) * ψ x := by
  induction n with
  | zero => simp [Rings.run]
  | succ n ih =>
    have e1 : ∀ (i : I) (v : Fin n → I) (x : Ω),
        ENNReal.ofReal (μ x * ∏ j, R.rate ((Fin.cons i v : Fin (n + 1) → I) j)) *
            ψ (R.run x (List.ofFn (Fin.cons i v : Fin (n + 1) → I))) =
          ENNReal.ofReal (μ x * R.rate i) * (ENNReal.ofReal (∏ j, R.rate (v j)) *
            ψ (R.run (R.move i x) (List.ofFn v))) := by
      intro i v x
      have e2 : R.run x (List.ofFn (Fin.cons i v : Fin (n + 1) → I)) =
          R.run (R.move i x) (List.ofFn v) := by
        rw [List.ofFn_cons]
        rfl
      have e3 : ∏ j, R.rate ((Fin.cons i v : Fin (n + 1) → I) j) =
          R.rate i * ∏ j, R.rate (v j) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e2, e3, ← mul_assoc (μ x), ENNReal.ofReal_mul (mul_nonneg (h.nonneg x) (h.rates i)), mul_assoc]
    have e4 : ∀ v : Fin n → I, ∑ i, ∑' x, ENNReal.ofReal (μ x * R.rate i) *
          (ENNReal.ofReal (∏ j, R.rate (v j)) * ψ (R.run (R.move i x) (List.ofFn v))) =
        ENNReal.ofReal (lam + R.total) * ∑' x,
          ENNReal.ofReal (μ x * ∏ j, R.rate (v j)) * ψ (R.run x (List.ofFn v)) := by
      intro v
      rw [sum_tsum_comm]
      rw [tsum_inflow h fun z ↦
        ENNReal.ofReal (∏ j, R.rate (v j)) * ψ (R.run z (List.ofFn v))]
      refine congrArg₂ (· * ·) rfl (tsum_congr fun x ↦ ?_)
      rw [ENNReal.ofReal_mul (h.nonneg x), mul_assoc]
    rw [sum_fin_cons]
    rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ tsum_congr (e1 i v), sum_comm,
      sum_congr rfl fun v _ ↦ e4 v, ← mul_sum, ih, pow_succ', mul_assoc]

/-- **In time `t` the rule multiplies the weights by `exp (lam * t)`.** -/
theorem tsum_weight (h : GrowsAt R μ lam) {t : ℝ} (ht : 0 ≤ t) (ψ : Ω → ℝ≥0∞) :
    ∑' l : List I, ∑' x, ENNReal.ofReal (μ x * R.weight t l) * ψ (R.run x l) =
      ENNReal.ofReal (Real.exp (lam * t)) * ∑' x, ENNReal.ofReal (μ x) * ψ x := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ n, c n = Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hc0 : ∀ n, 0 ≤ c n := fun n ↦ by
    rw [hc]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
  have h1 : ∀ n : ℕ, ∑ v : Fin n → I, ∑' x,
      ENNReal.ofReal (μ x * R.weight t (List.ofFn v)) * ψ (R.run x (List.ofFn v)) =
      ENNReal.ofReal (c n * (lam + R.total) ^ n) * ∑' x, ENNReal.ofReal (μ x) * ψ x := by
    intro n
    rw [ENNReal.ofReal_mul (hc0 n), ENNReal.ofReal_pow h.add_nonneg, mul_assoc,
      ← sum_tuples h ψ n, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    have e : μ x * R.weight t (List.ofFn v) = c n * (μ x * ∏ j, R.rate (v j)) := by
      rw [weight_ofFn, hc]
      ring
    rw [e, ENNReal.ofReal_mul (hc0 n), mul_assoc]
  have h2 : HasSum (fun n ↦ c n * (lam + R.total) ^ n) (Real.exp (lam * t)) := by
    have e1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * (lam + R.total))).mul_left
      (Real.exp (-(t * R.total)))
    have e2 : Real.exp (-(t * R.total)) * NormedSpace.exp (t * (lam + R.total)) =
        Real.exp (lam * t) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
    rw [e2] at e1
    have e3 : (fun n ↦ c n * (lam + R.total) ^ n) = fun n : ℕ ↦
        Real.exp (-(t * R.total)) * ((n ! : ℝ)⁻¹ • (t * (lam + R.total)) ^ n) := by
      funext n
      rw [hc, smul_eq_mul, mul_pow]
      ring
    rw [e3]
    exact e1
  rw [tsum_list, tsum_congr h1, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (hc0 n) (pow_nonneg h.add_nonneg n)) h2.summable, h2.tsum_eq]

/-- The same for the mean over the clocks of a function. -/
theorem mass_semi (h : GrowsAt R μ lam) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : R.Tame f)
    (h0 : ∀ x, 0 ≤ f x) :
    mass μ (R.semi t f) = ENNReal.ofReal (Real.exp (lam * t)) * mass μ f := by
  have h1 : ∀ x, ENNReal.ofReal (μ x * R.semi t f x) = ∑' l : List I,
      ENNReal.ofReal (μ x * R.weight t l) * ENNReal.ofReal (f (R.run x l)) := by
    intro x
    have e1 := (hf.summable t x).hasSum.mul_left (μ x)
    have e2 : μ x * R.semi t f x = ∑' l : List I, μ x * (R.weight t l * f (R.run x l)) :=
      e1.tsum_eq.symm
    rw [e2, ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (h.nonneg x)
      (mul_nonneg (Rings.weight_nonneg h.rates ht l) (h0 _))) e1.summable]
    refine tsum_congr fun l ↦ ?_
    rw [← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (h.nonneg x) (Rings.weight_nonneg h.rates ht l))]
  have h2 : mass μ f = ∑' x, ENNReal.ofReal (μ x) * ENNReal.ofReal (f x) :=
    tsum_congr fun x ↦ ENNReal.ofReal_mul (h.nonneg x)
  rw [h2, ← tsum_weight h ht fun y ↦ ENNReal.ofReal (f y), ENNReal.tsum_comm]
  exact tsum_congr h1

end FiniteRangeExclusion.Growth.Energy
