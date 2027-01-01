/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Quiet.Statement
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The law of the rings of finitely many clocks

* `ringMean_eq`: a mean is a sum over the number of rings, where the rings are summed one after the
  other, the first ring first (`wordSum`).
* `ringMean_one`: the total mass is one.
* `splitting`: the rings of two disjoint sets of clocks are independent.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Quiet

universe u

variable {I : Type u} [Fintype I]

/-! ## Summing over the words of a given length -/

/-- The sum of `F` over all words of `n` letters, each weighted by the product of `ρ` over its
letters. -/
noncomputable def wordSum (ρ : I → ℝ≥0) : ℕ → (List I → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F []
  | n + 1, F => ∑ i, (ρ i : ℝ≥0∞) * wordSum ρ n fun w ↦ F (i :: w)

theorem wordSum_eq (ρ : I → ℝ≥0) (n : ℕ) (F : List I → ℝ≥0∞) :
    ∑ v : Fin n → I, ((((List.ofFn v).map ρ).prod : ℝ≥0) : ℝ≥0∞) * F (List.ofFn v) =
      wordSum ρ n F := by
  induction n generalizing F with
  | zero => simp [wordSum]
  | succ n ih =>
    have key : ∀ g : (Fin (n + 1) → I) → ℝ≥0∞,
        ∑ v, g v = ∑ i, ∑ v : Fin n → I, g (Fin.cons i v : Fin (n + 1) → I) := by
      intro g
      calc ∑ v, g v = ∑ p : I × (Fin n → I), g (Fin.cons p.1 p.2 : Fin (n + 1) → I) :=
            ((Fin.consEquiv fun _ : Fin (n + 1) ↦ I).sum_comp g).symm
        _ = _ := Fintype.sum_prod_type _
    rw [key]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h : List.ofFn (Fin.cons i v : Fin (n + 1) → I) = i :: List.ofFn v := List.ofFn_cons i v
    rw [h, List.map_cons, List.prod_cons, ENNReal.coe_mul, mul_assoc]

theorem wordSum_mul_left (ρ : I → ℝ≥0) (n : ℕ) (c : ℝ≥0∞) (F : List I → ℝ≥0∞) :
    wordSum ρ n (fun w ↦ c * F w) = c * wordSum ρ n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    calc ∑ i, (ρ i : ℝ≥0∞) * wordSum ρ n (fun w ↦ c * F (i :: w))
        = ∑ i, c * ((ρ i : ℝ≥0∞) * wordSum ρ n fun w ↦ F (i :: w)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ih fun w ↦ F (i :: w), mul_left_comm]
      _ = c * wordSum ρ (n + 1) F := (Finset.mul_sum _ _ _).symm

theorem wordSum_tsum {J : Type*} (ρ : I → ℝ≥0) (n : ℕ) (F : J → List I → ℝ≥0∞) :
    wordSum ρ n (fun w ↦ ∑' j, F j w) = ∑' j, wordSum ρ n (F j) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    calc ∑ i, (ρ i : ℝ≥0∞) * wordSum ρ n (fun w ↦ ∑' j, F j (i :: w))
        = ∑' (i : I) (j : J), (ρ i : ℝ≥0∞) * wordSum ρ n fun w ↦ F j (i :: w) := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ih fun j w ↦ F j (i :: w), ENNReal.tsum_mul_left]
      _ = ∑' (j : J) (i : I), (ρ i : ℝ≥0∞) * wordSum ρ n fun w ↦ F j (i :: w) :=
          ENNReal.tsum_comm
      _ = ∑' j, wordSum ρ (n + 1) (F j) := tsum_congr fun j ↦ tsum_fintype _

/-- A function of the length alone. -/
theorem wordSum_length (ρ : I → ℝ≥0) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    wordSum ρ n (fun w ↦ g w.length) = g n * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n := by
  induction n generalizing g with
  | zero => simp [wordSum]
  | succ n ih =>
    calc ∑ i, (ρ i : ℝ≥0∞) * wordSum ρ n (fun w ↦ g (w.length + 1))
        = ∑ i, (ρ i : ℝ≥0∞) * (g (n + 1) * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ih fun k ↦ g (k + 1)]
      _ = ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) * (g (n + 1) * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n) := by
          rw [← Finset.sum_mul, ENNReal.ofNNReal_finsetSum]
      _ = g (n + 1) * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := by
          rw [pow_succ', mul_left_comm]

/-! ## Means -/

/-- The probability that no clock rings. -/
noncomputable def silent (ρ : I → ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-∑ i, (ρ i : ℝ)))

theorem coe_silent (ρ : I → ℝ≥0) : (silent ρ : ℝ) = Real.exp (-∑ i, (ρ i : ℝ)) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

/-- The factor of the words of `n` letters. -/
noncomputable def coef (ρ : I → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ((silent ρ / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

theorem tsum_words (G : List I → ℝ≥0∞) :
    ∑' w : List I, G w = ∑' n : ℕ, ∑ v : Fin n → I, G (List.ofFn v) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq G, ENNReal.tsum_sigma']
  exact tsum_congr fun n ↦ tsum_fintype _

theorem ringMean_eq (ρ : I → ℝ≥0) (F : List I → ℝ≥0∞) :
    ringMean ρ F = ∑' n : ℕ, coef ρ n * wordSum ρ n F := by
  rw [ringMean, tsum_words]
  refine tsum_congr fun n ↦ ?_
  rw [← wordSum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h : ringWeight ρ (List.ofFn v) =
      silent ρ / (n.factorial : ℝ≥0) * ((List.ofFn v).map ρ).prod := by
    rw [ringWeight, List.length_ofFn, ← mul_div_assoc, mul_div_right_comm]
    rfl
  rw [h, ENNReal.coe_mul, mul_assoc]
  rfl

theorem ringMean_mono {ρ : I → ℝ≥0} {F G : List I → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    ringMean ρ F ≤ ringMean ρ G :=
  ENNReal.tsum_le_tsum fun w ↦ mul_le_mul_right (h w) _

theorem ringMean_congr {ρ : I → ℝ≥0} {F G : List I → ℝ≥0∞} (h : ∀ w, F w = G w) :
    ringMean ρ F = ringMean ρ G :=
  congrArg (ringMean ρ) (funext h)

theorem ringMean_mul_left (ρ : I → ℝ≥0) (c : ℝ≥0∞) (F : List I → ℝ≥0∞) :
    ringMean ρ (fun w ↦ c * F w) = c * ringMean ρ F := by
  rw [ringMean, ringMean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun w ↦ mul_left_comm _ _ _

theorem ringMean_mul_right (ρ : I → ℝ≥0) (c : ℝ≥0∞) (F : List I → ℝ≥0∞) :
    ringMean ρ (fun w ↦ F w * c) = ringMean ρ F * c := by
  rw [mul_comm, ← ringMean_mul_left]
  exact ringMean_congr fun w ↦ mul_comm _ _

theorem ringMean_add (ρ : I → ℝ≥0) (F G : List I → ℝ≥0∞) :
    ringMean ρ (fun w ↦ F w + G w) = ringMean ρ F + ringMean ρ G := by
  rw [ringMean, ringMean, ringMean, ← ENNReal.tsum_add]
  exact tsum_congr fun w ↦ mul_add _ _ _

theorem ringMean_tsum {J : Type*} (ρ : I → ℝ≥0) (F : J → List I → ℝ≥0∞) :
    ringMean ρ (fun w ↦ ∑' j, F j w) = ∑' j, ringMean ρ (F j) := by
  simp only [ringMean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem tsum_coef (ρ : I → ℝ≥0) :
    ∑' n : ℕ, coef ρ n * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n = 1 := by
  have hs := ProbabilityTheory.hasSum_one_poissonMeasure (∑ i, ρ i)
  have hterm : ∀ n : ℕ, coef ρ n * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n =
      ENNReal.ofReal (Real.exp (-((∑ i, ρ i : ℝ≥0) : ℝ)) * ((∑ i, ρ i : ℝ≥0) : ℝ) ^ n /
        (n.factorial : ℝ)) := by
    intro n
    have h : silent ρ / (n.factorial : ℝ≥0) * (∑ i, ρ i) ^ n =
        Real.toNNReal (Real.exp (-((∑ i, ρ i : ℝ≥0) : ℝ)) * ((∑ i, ρ i : ℝ≥0) : ℝ) ^ n /
          (n.factorial : ℝ)) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
        NNReal.coe_natCast, coe_silent, NNReal.coe_sum]
      ring
    rw [coef, ← ENNReal.coe_pow, ← ENNReal.coe_mul, h]
    rfl
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-- The total mass is one. -/
theorem ringMean_one (ρ : I → ℝ≥0) : ringMean ρ (fun _ ↦ 1) = 1 := by
  refine (ringMean_eq ρ _).trans ((tsum_congr fun n ↦ ?_).trans (tsum_coef ρ))
  rw [wordSum_length ρ n fun _ ↦ 1, one_mul]

theorem ringMean_const (ρ : I → ℝ≥0) (c : ℝ≥0∞) : ringMean ρ (fun _ ↦ c) = c := by
  have h := ringMean_mul_left ρ c fun _ ↦ 1
  rwa [ringMean_one, mul_one] at h

/-- The mean number of rings. -/
theorem ringMean_length (ρ : I → ℝ≥0) :
    ringMean ρ (fun w ↦ (w.length : ℝ≥0∞)) = ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) := by
  have hc : ∀ n : ℕ, coef ρ (n + 1) * ((n + 1 : ℕ) : ℝ≥0∞) = coef ρ n := by
    intro n
    have h1 : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have h : silent ρ / ((n + 1).factorial : ℝ≥0) * ((n + 1 : ℕ) : ℝ≥0) =
        silent ρ / (n.factorial : ℝ≥0) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ≥0), ← div_div,
        div_mul_cancel₀ _ h1]
    rw [coef, coef, ← h, ENNReal.coe_mul, ENNReal.coe_natCast]
  rw [ringMean_eq, tsum_eq_zero_add' ENNReal.summable]
  have h0 : coef ρ 0 * wordSum ρ 0 (fun w ↦ (w.length : ℝ≥0∞)) = 0 := by simp [wordSum]
  have hs : ∀ n : ℕ, coef ρ (n + 1) * wordSum ρ (n + 1) (fun w ↦ (w.length : ℝ≥0∞)) =
      ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) * (coef ρ n * ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) ^ n) := by
    intro n
    rw [wordSum_length ρ (n + 1) fun k ↦ (k : ℝ≥0∞), ← mul_assoc, hc, pow_succ', mul_left_comm]
  rw [h0, zero_add, tsum_congr hs, ENNReal.tsum_mul_left, tsum_coef, mul_one]

/-! ## Independence -/

/-- The sum over pairs of words of given lengths. -/
noncomputable def pairSum (σ τ : I → ℝ≥0) (k l : ℕ) (Φ : List I → List I → ℝ≥0∞) : ℝ≥0∞ :=
  wordSum σ k fun u ↦ wordSum τ l (Φ u)

theorem pairSum_succ_left (σ τ : I → ℝ≥0) (k l : ℕ) (Φ : List I → List I → ℝ≥0∞) :
    pairSum σ τ (k + 1) l Φ = ∑ i, (σ i : ℝ≥0∞) * pairSum σ τ k l fun u v ↦ Φ (i :: u) v :=
  rfl

theorem pairSum_succ_right (σ τ : I → ℝ≥0) (k l : ℕ) (Φ : List I → List I → ℝ≥0∞) :
    pairSum σ τ k (l + 1) Φ = ∑ i, (τ i : ℝ≥0∞) * pairSum σ τ k l fun u v ↦ Φ u (i :: v) := by
  have h := wordSum_tsum σ k fun (i : I) u ↦ (τ i : ℝ≥0∞) * wordSum τ l fun v ↦ Φ u (i :: v)
  simp only [tsum_fintype] at h
  exact h.trans (Finset.sum_congr rfl fun i _ ↦ wordSum_mul_left _ _ _ _)

section Split

variable (ρ : I → ℝ≥0) (p : I → Prop) [DecidablePred p]

theorem wordSum_split (n : ℕ) (Φ : List I → List I → ℝ≥0∞) :
    wordSum ρ n (fun w ↦ Φ (w.filter fun i ↦ p i) (w.filter fun i ↦ ¬ p i)) =
      ∑ k ∈ Finset.antidiagonal n, (n.choose k.1 : ℝ≥0∞) *
        pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k.1 k.2 Φ := by
  induction n generalizing Φ with
  | zero => simp [wordSum, pairSum]
  | succ n ih =>
    have h1 : ∀ i, (ρ i : ℝ≥0∞) * wordSum ρ n (fun w ↦
          Φ ((i :: w).filter fun i ↦ p i) ((i :: w).filter fun i ↦ ¬ p i)) =
        (onlyRate p ρ i : ℝ≥0∞) * ∑ k ∈ Finset.antidiagonal n, (n.choose k.1 : ℝ≥0∞) *
            pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k.1 k.2 (fun u v ↦ Φ (i :: u) v) +
          (onlyRate (fun i ↦ ¬ p i) ρ i : ℝ≥0∞) *
            ∑ k ∈ Finset.antidiagonal n, (n.choose k.1 : ℝ≥0∞) *
              pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k.1 k.2
                (fun u v ↦ Φ u (i :: v)) := by
      intro i
      by_cases hi : p i
      · have e : (fun w : List I ↦
            Φ ((i :: w).filter fun i ↦ p i) ((i :: w).filter fun i ↦ ¬ p i)) =
            fun w ↦ Φ (i :: w.filter fun i ↦ p i) (w.filter fun i ↦ ¬ p i) := by
          funext w
          congr 1 <;> simp [hi]
        have h2 : onlyRate p ρ i = ρ i := if_pos hi
        have h3 : onlyRate (fun i ↦ ¬ p i) ρ i = 0 := if_neg (not_not_intro hi)
        rw [e, ih fun u v ↦ Φ (i :: u) v, h2, h3, ENNReal.coe_zero, zero_mul, add_zero]
      · have e : (fun w : List I ↦
            Φ ((i :: w).filter fun i ↦ p i) ((i :: w).filter fun i ↦ ¬ p i)) =
            fun w ↦ Φ (w.filter fun i ↦ p i) (i :: w.filter fun i ↦ ¬ p i) := by
          funext w
          congr 1 <;> simp [hi]
        have h2 : onlyRate p ρ i = 0 := if_neg hi
        have h3 : onlyRate (fun i ↦ ¬ p i) ρ i = ρ i := if_pos hi
        rw [e, ih fun u v ↦ Φ u (i :: v), h2, h3, ENNReal.coe_zero, zero_mul, zero_add]
    have h0 : wordSum ρ (n + 1)
        (fun w ↦ Φ (w.filter fun i ↦ p i) (w.filter fun i ↦ ¬ p i)) =
          ∑ i, (ρ i : ℝ≥0∞) * wordSum ρ n fun w ↦
            Φ ((i :: w).filter fun i ↦ p i) ((i :: w).filter fun i ↦ ¬ p i) := rfl
    rw [h0, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_antidiagonal_choose_succ_mul
      (fun k l ↦ pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k l Φ) n,
      Finset.sum_add_distrib, add_comm]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pairSum_succ_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [pairSum_succ_left, Finset.mul_sum,
        Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hk).symm]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem silent_split : silent ρ = silent (onlyRate p ρ) * silent (onlyRate (fun i ↦ ¬ p i) ρ) := by
  have h : ∑ i, (ρ i : ℝ) =
      ∑ i, (onlyRate p ρ i : ℝ) + ∑ i, (onlyRate (fun i ↦ ¬ p i) ρ i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : p i <;> simp [onlyRate, hi]
  apply NNReal.eq
  rw [NNReal.coe_mul, coe_silent, coe_silent, coe_silent, ← Real.exp_add, ← neg_add, h]

theorem coef_split (k l : ℕ) : coef ρ (k + l) * ((k + l).choose k : ℝ≥0∞) =
    coef (onlyRate p ρ) k * coef (onlyRate (fun i ↦ ¬ p i) ρ) l := by
  have hk : (k.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hl : (l.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
  have hc : ((k + l).choose k : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right k l)).ne'
  have hn : ((k + l).factorial : ℝ≥0) = (k + l).choose k * k.factorial * l.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have h : silent ρ / ((k + l).factorial : ℝ≥0) * ((k + l).choose k : ℝ≥0) =
      silent (onlyRate p ρ) / (k.factorial : ℝ≥0) *
        (silent (onlyRate (fun i ↦ ¬ p i) ρ) / (l.factorial : ℝ≥0)) := by
    rw [silent_split ρ p, hn, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hc hk) hl) (mul_ne_zero hk hl)]
    ring
  rw [coef, coef, coef, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, h]

end Split

theorem tsum_antidiagonal (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' n : ℕ, ∑ k ∈ Finset.antidiagonal n, f k.1 k.2 = ∑' (k : ℕ) (l : ℕ), f k l := by
  have h1 : ∀ n : ℕ, ∑ k ∈ Finset.antidiagonal n, f k.1 k.2 =
      ∑' k : ℕ × ℕ, if k.1 + k.2 = n then f k.1 k.2 else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.antidiagonal n)]
    · exact Finset.sum_congr rfl fun k hk ↦ (if_pos (Finset.mem_antidiagonal.1 hk)).symm
    · intro k hk
      exact if_neg fun h ↦ hk (Finset.mem_antidiagonal.2 h)
  calc ∑' n : ℕ, ∑ k ∈ Finset.antidiagonal n, f k.1 k.2
      = ∑' (n : ℕ) (k : ℕ × ℕ), if k.1 + k.2 = n then f k.1 k.2 else 0 := tsum_congr h1
    _ = ∑' (k : ℕ × ℕ) (n : ℕ), if k.1 + k.2 = n then f k.1 k.2 else 0 := ENNReal.tsum_comm
    _ = ∑' k : ℕ × ℕ, f k.1 k.2 := tsum_congr fun k ↦ by
        rw [tsum_eq_single (k.1 + k.2) fun n hn ↦ if_neg hn.symm, if_pos rfl]
    _ = ∑' (k : ℕ) (l : ℕ), f k l := ENNReal.tsum_prod

/-- **The rings of two disjoint sets of clocks are independent.** -/
theorem splitting : Splitting.{u} := by
  intro I _ ρ p _ Φ
  calc ringMean ρ (fun w ↦ Φ (w.filter fun i ↦ p i) (w.filter fun i ↦ ¬ p i))
      = ∑' n : ℕ, ∑ k ∈ Finset.antidiagonal n,
          coef (onlyRate p ρ) k.1 * coef (onlyRate (fun i ↦ ¬ p i) ρ) k.2 *
            pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k.1 k.2 Φ := by
        rw [ringMean_eq]
        refine tsum_congr fun n ↦ ?_
        rw [wordSum_split, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← mul_assoc, ← Finset.mem_antidiagonal.1 hk, coef_split ρ p k.1 k.2]
    _ = ∑' (k : ℕ) (l : ℕ), coef (onlyRate p ρ) k * coef (onlyRate (fun i ↦ ¬ p i) ρ) l *
          pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k l Φ :=
        tsum_antidiagonal fun k l ↦ coef (onlyRate p ρ) k *
          coef (onlyRate (fun i ↦ ¬ p i) ρ) l *
            pairSum (onlyRate p ρ) (onlyRate (fun i ↦ ¬ p i) ρ) k l Φ
    _ = ringMean (onlyRate p ρ) fun u ↦ ringMean (onlyRate (fun i ↦ ¬ p i) ρ) fun v ↦ Φ u v := by
        rw [ringMean_eq]
        refine tsum_congr fun k ↦ ?_
        have h : (fun u ↦ ringMean (onlyRate (fun i ↦ ¬ p i) ρ) fun v ↦ Φ u v) =
            fun u ↦ ∑' l : ℕ, coef (onlyRate (fun i ↦ ¬ p i) ρ) l *
              wordSum (onlyRate (fun i ↦ ¬ p i) ρ) l (Φ u) :=
          funext fun u ↦ ringMean_eq _ (Φ u)
        rw [h, wordSum_tsum, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun l ↦ ?_
        rw [wordSum_mul_left, ← mul_assoc]
        rfl

end FiniteRangeExclusion.Growth.Quiet
