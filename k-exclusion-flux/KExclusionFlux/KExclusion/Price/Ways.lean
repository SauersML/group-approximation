/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Large values along slow ways

On the levels `j = 0, 1, 2, ...` there is a variable `Z j i` at every place `i` of the whole
numbers.  A *way* over `N` levels chooses one place `i j` on each of them.  `IsWay D N i` says that
it is slow: the distance of its first place from 0 and all its steps add up to at most `D`.

`exists_bound_along_ways`: let `P (Z j i > u) ≤ C₀ * u ^ (-κ)` for all `u ≥ s`, with `κ > 2`, and
let variables be independent if their places are pairwise at least `R` apart.  Then the mean of the
supremum over all slow ways of

`∑ j < N, max (Z j (i j) - s) 0`

is at most `C * s ^ (1 - κ / 2) * (N + D)`, where `C` depends only on `R`, `κ` and `C₀`.  There is
no error term, and `N` and `D` are arbitrary.  `measure_exists_way_le` is the same as a probability.

Why it is so.  Mark the places with `Z > u`, and let `θ ^ 2` be a bound for the probability of a
mark.  Give a list of marked places, one after the other, the weight `(1 - θ) ^ d`, where `d` is
the distance that one has to go along the list, and let the *tally* be the sum of all weights.
* A slow way with `l` marks makes the tally at least `2 ^ l * (1 - θ) ^ (2 * D)`, since every part
  of its own list counts (`prod_le_tally`).
* In the mean a level multiplies the tally at most by `1 + θ ^ 2 * (2 / θ) = 1 + 2 * θ`
  (`integral_prod_mul_tally_le`).

As the logarithm is concave, the mean number of marks on the best way is at most a constant times
`θ * (N + D)` (`exists_level_bound`).  Add this up over the heights `u = s, 2 * s, 4 * s, ...`.

The use of such a bound, for a cheapest way that has to stay in its row, is an idea from the work
on first passage percolation: S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in
planar first-passage percolation* (28 November 2026), Part V, whose Lemma 6.1 and Corollary 6.2 are
close to the theorem here; and before them OpenAI, *Strict convexity and differentiability of the
planar exponential first-passage limit shape* (24 September 2026).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Finset (range Icc)
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Powers of the distance, summed over the whole numbers -/

theorem hasSum_pow_natAbs {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    HasSum (fun k : ℤ ↦ x ^ k.natAbs) ((1 - x)⁻¹ + x * (1 - x)⁻¹) := by
  have g := hasSum_geometric_of_lt_one h₀ h₁
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa only [Int.natAbs_natCast] using g
  · have e : (fun n : ℕ ↦ x ^ (-((n : ℤ) + 1)).natAbs) = fun n : ℕ ↦ x * x ^ n :=
      funext fun n ↦ by
        rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']
    have h := g.mul_left x
    rw [← e] at h
    exact h

theorem sum_pow_natAbs_sub_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) (i : ℤ) (S : Finset ℤ) :
    ∑ k ∈ S, x ^ (i - k).natAbs ≤ 2 / (1 - x) := by
  have h₂ : HasSum ((fun k : ℤ ↦ x ^ k.natAbs) ∘ Equiv.subLeft i)
      ((1 - x)⁻¹ + x * (1 - x)⁻¹) :=
    (Equiv.hasSum_iff (Equiv.subLeft i)).2 (hasSum_pow_natAbs h₀ h₁)
  have h₃ : ∑ k ∈ S, x ^ (i - k).natAbs ≤ (1 - x)⁻¹ + x * (1 - x)⁻¹ :=
    sum_le_hasSum S (fun k _ ↦ pow_nonneg h₀ _) h₂
  have h₄ : 0 < 1 - x := sub_pos.2 h₁
  have h₅ : 0 ≤ (1 - x) * (1 - x)⁻¹ := mul_nonneg h₄.le (inv_pos.2 h₄).le
  rw [div_eq_mul_inv]
  linarith

/-! ### Slow ways -/

/-- A way over `N` levels whose first place and whose steps add up to at most `D`. -/
def IsWay (D N : ℕ) (i : ℕ → ℤ) : Prop :=
  (i 0).natAbs + ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D

theorem natAbs_le_add_sum (i : ℕ → ℤ) (n : ℕ) :
    (i n).natAbs ≤ (i 0).natAbs + ∑ j ∈ range n, (i (j + 1) - i j).natAbs := by
  induction n with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    omega

theorem IsWay.natAbs_le {D N : ℕ} {i : ℕ → ℤ} (h : IsWay D N i) {j : ℕ} (hj : j ≤ N) :
    (i j).natAbs ≤ D := by
  have h₁ := natAbs_le_add_sum i j
  have h₂ : ∑ l ∈ range j, (i (l + 1) - i l).natAbs ≤ ∑ l ∈ range N, (i (l + 1) - i l).natAbs :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  have h₃ : (i 0).natAbs + ∑ l ∈ range N, (i (l + 1) - i l).natAbs ≤ D := h
  omega

theorem IsWay.mem_Icc {D N : ℕ} {i : ℕ → ℤ} (h : IsWay D N i) {j : ℕ} (hj : j ≤ N) :
    i j ∈ Icc (-(D : ℤ)) D := by
  have h₁ := h.natAbs_le hj
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

/-! ### The tally -/

/-- The weights of all lists of marked places below the level `j`, seen from the place `i`.
`χ j k` is the mark at the place `k` of the level `j`, and only places in `B` count. -/
noncomputable def tally (x : ℝ) (B : Finset ℤ) (χ : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 1
  | j + 1, i => tally x B χ j i + ∑ k ∈ B, χ j k * (tally x B χ j k * x ^ (i - k).natAbs)

theorem tally_zero (x : ℝ) (B : Finset ℤ) (χ : ℕ → ℤ → ℝ) (i : ℤ) : tally x B χ 0 i = 1 :=
  rfl

theorem tally_succ (x : ℝ) (B : Finset ℤ) (χ : ℕ → ℤ → ℝ) (j : ℕ) (i : ℤ) :
    tally x B χ (j + 1) i =
      tally x B χ j i + ∑ k ∈ B, χ j k * (tally x B χ j k * x ^ (i - k).natAbs) :=
  rfl

section Tally

variable {x : ℝ} {B : Finset ℤ} {χ : ℕ → ℤ → ℝ}

theorem one_le_tally (h₀ : 0 ≤ x) (hχ : ∀ j i, 0 ≤ χ j i) (j : ℕ) :
    ∀ i, 1 ≤ tally x B χ j i := by
  induction j with
  | zero => exact fun i ↦ (tally_zero x B χ i).ge
  | succ j ih =>
    intro i
    rw [tally_succ]
    exact (ih i).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hχ j k) (mul_nonneg (zero_le_one.trans (ih k)) (pow_nonneg h₀ _))))

/-- Going from one place to another costs at most the power of the distance. -/
theorem tally_mul_pow_le (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (hχ : ∀ j i, 0 ≤ χ j i) (i k : ℤ) (j : ℕ) :
    tally x B χ j k * x ^ (i - k).natAbs ≤ tally x B χ j i := by
  induction j with
  | zero =>
    rw [tally_zero, tally_zero, one_mul]
    exact pow_le_one₀ h₀ h₁
  | succ j ih =>
    rw [tally_succ x B χ j k, tally_succ x B χ j i, add_mul, Finset.sum_mul]
    refine add_le_add ih (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans (one_le_tally h₀ hχ j l))) (hχ j l)
    rw [← pow_add]
    exact pow_le_pow_of_le_one h₀ h₁ (by omega)

/-- A mark in `B` counts at its own place. -/
theorem one_add_mul_tally_le (h₀ : 0 ≤ x) (hχ : ∀ j i, 0 ≤ χ j i) {i : ℤ} (hi : i ∈ B) (j : ℕ) :
    (1 + χ j i) * tally x B χ j i ≤ tally x B χ (j + 1) i := by
  have h : χ j i * (tally x B χ j i * x ^ (i - i).natAbs) ≤
      ∑ k ∈ B, χ j k * (tally x B χ j k * x ^ (i - k).natAbs) :=
    Finset.single_le_sum (f := fun k ↦ χ j k * (tally x B χ j k * x ^ (i - k).natAbs))
      (fun k _ ↦ mul_nonneg (hχ j k)
        (mul_nonneg (zero_le_one.trans (one_le_tally h₀ hχ j k)) (pow_nonneg h₀ _))) hi
  rw [sub_self, Int.natAbs_zero, pow_zero, mul_one] at h
  rw [tally_succ, add_mul, one_mul]
  exact add_le_add le_rfl h

/-- **Every way counts in the tally**, with its marks and with its steps. -/
theorem prod_le_tally (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (hχ : ∀ j i, 0 ≤ χ j i) (i : ℕ → ℤ) (n : ℕ)
    (hi : ∀ j, j < n → i j ∈ B) :
    (∏ j ∈ range n, (1 + χ j (i j))) * x ^ (∑ j ∈ range n, (i (j + 1) - i j).natAbs) ≤
      tally x B χ n (i n) := by
  induction n with
  | zero =>
    refine le_of_eq ?_
    rw [Finset.prod_range_zero, Finset.sum_range_zero, pow_zero, mul_one, tally_zero]
  | succ n ih =>
    have a := ih fun j hj ↦ hi j (by omega)
    have b := one_add_mul_tally_le h₀ hχ (hi n (by omega)) n
    have c := tally_mul_pow_le (B := B) h₀ h₁ hχ (i (n + 1)) (i n) (n + 1)
    have d : 0 ≤ 1 + χ n (i n) := add_nonneg zero_le_one (hχ _ _)
    have e : 0 ≤ x ^ (i (n + 1) - i n).natAbs := pow_nonneg h₀ _
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left a d).trans b) e).trans c)
    ring

/-- The number of marks on a slow way, in terms of the tally. -/
theorem sum_mul_log_two_le (h₀ : 0 < x) (h₁ : x ≤ 1) (hχ : ∀ j i, χ j i = 0 ∨ χ j i = 1)
    {D N : ℕ} {i : ℕ → ℤ} (hi : IsWay D N i) :
    (∑ j ∈ range N, χ j (i j)) * Real.log 2 ≤
      Real.log (tally x (Icc (-(D : ℤ)) D) χ N 0) - 2 * D * Real.log x := by
  have hχ₀ : ∀ j i, 0 ≤ χ j i := fun j i ↦ by
    rcases hχ j i with h | h <;> rw [h]
    exact zero_le_one
  have a := prod_le_tally (B := Icc (-(D : ℤ)) D) h₀.le h₁ hχ₀ i N fun j hj ↦ hi.mem_Icc hj.le
  have b := tally_mul_pow_le (B := Icc (-(D : ℤ)) D) h₀.le h₁ hχ₀ 0 (i N) N
  have c : ∏ j ∈ range N, (1 + χ j (i j)) =
      Real.exp ((∑ j ∈ range N, χ j (i j)) * Real.log 2) := by
    rw [Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases hχ j (i j) with h | h
    · rw [h, zero_mul, Real.exp_zero, add_zero]
    · rw [h, one_mul, Real.exp_log two_pos, one_add_one_eq_two]
  have d : Real.exp (((2 * D : ℕ) : ℝ) * Real.log x) = x ^ (2 * D) := by
    rw [Real.exp_nat_mul, Real.exp_log h₀]
  have e : x ^ (2 * D) ≤
      x ^ (∑ j ∈ range N, (i (j + 1) - i j).natAbs) * x ^ (0 - i N).natAbs := by
    rw [← pow_add]
    have h₂ := hi.natAbs_le le_rfl
    have h₃ : (i 0).natAbs + ∑ l ∈ range N, (i (l + 1) - i l).natAbs ≤ D := hi
    exact pow_le_pow_of_le_one h₀.le h₁ (by omega)
  have f : Real.exp ((∑ j ∈ range N, χ j (i j)) * Real.log 2 +
      ((2 * D : ℕ) : ℝ) * Real.log x) ≤ tally x (Icc (-(D : ℤ)) D) χ N 0 := by
    rw [Real.exp_add, d, ← c]
    have h₂ : 0 ≤ ∏ j ∈ range N, (1 + χ j (i j)) :=
      Finset.prod_nonneg fun j _ ↦ add_nonneg zero_le_one (hχ₀ _ _)
    refine (mul_le_mul_of_nonneg_left e h₂).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a (pow_nonneg h₀.le _)).trans b
  have g := (Real.le_log_iff_exp_le
    (zero_lt_one.trans_le (one_le_tally h₀.le hχ₀ N 0))).2 f
  push_cast at g
  linarith

end Tally

/-! ### The mean of the tally -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The mean of the tally.**  Suppose that any `l` places all carry marks at most with probability
`ϖ ^ l`.  Then each level multiplies the mean by at most `1 + ϖ * g`, also if one asks in addition
for marks at a set `F` of later places. -/
theorem integral_prod_mul_tally_le {x : ℝ} (hx : 0 ≤ x) {B : Finset ℤ} {g : ℝ}
    (hg : ∀ i : ℤ, ∑ k ∈ B, x ^ (i - k).natAbs ≤ g) {χ : ℕ → ℤ → Ω → ℝ}
    (hm : ∀ j i, Measurable (χ j i)) (h₀ : ∀ j i ω, 0 ≤ χ j i ω) (h₁ : ∀ j i ω, χ j i ω ≤ 1)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hχ : ∀ F : Finset (ℕ × ℤ), ∫ ω, ∏ p ∈ F, χ p.1 p.2 ω ∂μ ≤ ϖ ^ F.card) (j : ℕ) :
    ∀ (i : ℤ) (F : Finset (ℕ × ℤ)), (∀ p ∈ F, j ≤ p.1) →
      Integrable (fun ω ↦ (∏ p ∈ F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) j i) μ ∧
      ∫ ω, (∏ p ∈ F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) j i ∂μ ≤
        ϖ ^ F.card * (1 + ϖ * g) ^ j := by
  induction j with
  | zero =>
    intro i F _
    have e : (fun ω ↦ (∏ p ∈ F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) 0 i) =
        fun ω ↦ ∏ p ∈ F, χ p.1 p.2 ω := funext fun ω ↦ by rw [tally_zero, mul_one]
    rw [e, pow_zero, mul_one]
    refine ⟨(integrable_const (1 : ℝ)).mono'
      (Finset.measurable_fun_prod F fun p _ ↦ hm p.1 p.2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_), hχ F⟩
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ ↦ h₀ _ _ _)]
    exact Finset.prod_le_one₀ (fun p _ ↦ h₀ _ _ _) fun p _ ↦ h₁ _ _ _
  | succ j ih =>
    intro i F hF
    have hF' : ∀ p ∈ F, j ≤ p.1 := fun p hp ↦ (Nat.le_succ j).trans (hF p hp)
    have hn : ∀ k : ℤ, (j, k) ∉ F := fun k hk ↦ Nat.not_succ_le_self j (hF _ hk)
    have hI : ∀ k : ℤ, ∀ p ∈ insert (j, k) F, j ≤ p.1 := by
      intro k p hp
      rcases Finset.mem_insert.1 hp with h | h
      · rw [h]
      · exact hF' p h
    have e : (fun ω ↦ (∏ p ∈ F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) (j + 1) i) =
        fun ω ↦ (∏ p ∈ F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) j i +
          ∑ k ∈ B, x ^ (i - k).natAbs * ((∏ p ∈ insert (j, k) F, χ p.1 p.2 ω) *
            tally x B (fun j i ↦ χ j i ω) j k) := by
      funext ω
      rw [tally_succ, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Finset.prod_insert (hn k)]
      ring
    have hi : ∀ k ∈ B, Integrable (fun ω ↦ x ^ (i - k).natAbs *
        ((∏ p ∈ insert (j, k) F, χ p.1 p.2 ω) * tally x B (fun j i ↦ χ j i ω) j k)) μ :=
      fun k _ ↦ (ih k _ (hI k)).1.const_mul _
    rw [e]
    refine ⟨(ih i F hF').1.add (integrable_finsetSum _ hi), ?_⟩
    rw [integral_add (ih i F hF').1 (integrable_finsetSum _ hi), integral_finsetSum _ hi]
    have hg₀ : 0 ≤ g := (Finset.sum_nonneg fun k _ ↦ pow_nonneg hx _).trans (hg 0)
    have hG : 0 ≤ ϖ ^ F.card * (1 + ϖ * g) ^ j := mul_nonneg (pow_nonneg hϖ _)
      (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hϖ hg₀)) _)
    have h₂ : ∑ k ∈ B, ∫ ω, x ^ (i - k).natAbs * ((∏ p ∈ insert (j, k) F, χ p.1 p.2 ω) *
        tally x B (fun j i ↦ χ j i ω) j k) ∂μ ≤
          ∑ k ∈ B, x ^ (i - k).natAbs * (ϖ * (ϖ ^ F.card * (1 + ϖ * g) ^ j)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((ih k _ (hI k)).2.trans (le_of_eq ?_)) (pow_nonneg hx _)
      rw [Finset.card_insert_of_notMem (hn k)]
      ring
    rw [← Finset.sum_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (hg i) (mul_nonneg hϖ hG)
    refine (add_le_add (ih i F hF').2 (h₂.trans h₃)).trans (le_of_eq ?_)
    ring

/-- **The best way collects few marks**, if marks at different places are at most as likely together
as independent ones of probability `θ ^ 2`. -/
theorem exists_marks_bound {χ : ℕ → ℤ → Ω → ℝ} (hm : ∀ j i, Measurable (χ j i))
    (h01 : ∀ j i ω, χ j i ω = 0 ∨ χ j i ω = 1) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (hχ : ∀ F : Finset (ℕ × ℤ), ∫ ω, ∏ p ∈ F, χ p.1 p.2 ω ∂μ ≤ (θ ^ 2) ^ F.card) (D N : ℕ) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∀ ω, 0 ≤ M ω) ∧
      (∀ ω i, IsWay D N i → ∑ j ∈ range N, χ j (i j) ω ≤ M ω) ∧
      ∫ ω, M ω ∂μ ≤ 8 * θ * (N + D) := by
  have h₀ : ∀ j i ω, 0 ≤ χ j i ω := fun j i ω ↦ by
    rcases h01 j i ω with h | h <;> rw [h]
    exact zero_le_one
  have h₁ : ∀ j i ω, χ j i ω ≤ 1 := fun j i ω ↦ by
    rcases h01 j i ω with h | h <;> rw [h]
    exact zero_le_one
  have hx : 0 < 1 - θ := by linarith
  have hx' : 1 - θ < 1 := by linarith
  have hl : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl₀ : 0 < Real.log 2 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + 2 * θ) ^ N := ⟨_, rfl⟩
  have ha₀ : 0 < a := by
    rw [ha]
    exact pow_pos (by linarith) N
  have hla : Real.log a ≤ 2 * θ * N := by
    rw [ha, Real.log_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * θ by linarith)
    linarith
  have hlx : -Real.log (1 - θ) ≤ 2 * θ := by
    have h₂ := Real.one_sub_inv_le_log_of_pos hx
    have h₃ : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
      rw [← one_div, div_le_iff₀ hx]
      nlinarith
    linarith
  -- the tally from the place 0
  obtain ⟨T, hT⟩ : ∃ T : Ω → ℝ, T = fun ω ↦
      tally (1 - θ) (Icc (-(D : ℤ)) D) (fun j i ↦ χ j i ω) N 0 := ⟨_, rfl⟩
  have hT₁ : ∀ ω, 1 ≤ T ω := fun ω ↦ by
    rw [hT]
    exact one_le_tally hx.le (fun j i ↦ h₀ j i ω) N 0
  have hgeo : ∀ i : ℤ, ∑ k ∈ Icc (-(D : ℤ)) D, (1 - θ) ^ (i - k).natAbs ≤ 2 / θ := fun i ↦ by
    have := sum_pow_natAbs_sub_le hx.le hx' i (Icc (-(D : ℤ)) D)
    rwa [sub_sub_cancel] at this
  have hTi : Integrable T μ ∧ ∫ ω, T ω ∂μ ≤ a := by
    have h₂ := integral_prod_mul_tally_le (μ := μ) hx.le hgeo hm h₀ h₁ (sq_nonneg θ) hχ N 0 ∅
      fun p hp ↦ absurd hp (Finset.notMem_empty p)
    have e : (fun ω ↦ (∏ p ∈ (∅ : Finset (ℕ × ℤ)), χ p.1 p.2 ω) *
        tally (1 - θ) (Icc (-(D : ℤ)) D) (fun j i ↦ χ j i ω) N 0) = T := by
      rw [hT]
      exact funext fun ω ↦ by rw [Finset.prod_empty, one_mul]
    rw [e, Finset.card_empty, pow_zero, one_mul] at h₂
    have e₂ : θ ^ 2 * (2 / θ) = 2 * θ := by
      have : θ ^ 2 * (2 / θ) = 2 * θ * (θ / θ) := by ring
      rw [this, div_self hθ.ne', mul_one]
    rw [e₂, ← ha] at h₂
    exact h₂
  -- the logarithm lies below its tangent at `a`
  have hlog : ∀ ω, Real.log (T ω) ≤ 2 * θ * N + a⁻¹ * T ω - 1 := by
    intro ω
    have hp : 0 < T ω := zero_lt_one.trans_le (hT₁ ω)
    have h₂ := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.2 ha₀) hp)
    rw [Real.log_mul (inv_pos.2 ha₀).ne' hp.ne', Real.log_inv] at h₂
    linarith
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hθD : 0 ≤ θ * D := mul_nonneg hθ.le hD
  have hθN : 0 ≤ θ * N := mul_nonneg hθ.le hN
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.log 2)⁻¹ * (2 * θ * N + 4 * θ * D - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (Real.log 2)⁻¹ * a⁻¹ := ⟨_, rfl⟩
  have hM : ∀ ω, (Real.log 2)⁻¹ * (2 * θ * N + a⁻¹ * T ω - 1 + 4 * θ * D) = c + b * T ω :=
    fun ω ↦ by
      rw [hc, hb]
      ring
  refine ⟨fun ω ↦ c + b * T ω, (integrable_const c).add (hTi.1.const_mul b), fun ω ↦ ?_,
    fun ω i hi ↦ ?_, ?_⟩
  · refine le_of_le_of_eq (mul_nonneg (inv_pos.2 hl₀).le ?_) (hM ω)
    have h₂ := Real.log_nonneg (hT₁ ω)
    have h₃ := hlog ω
    linarith
  · refine le_of_le_of_eq ?_ (hM ω)
    rw [inv_mul_eq_div, le_div_iff₀ hl₀]
    have h₂ := sum_mul_log_two_le hx hx'.le (fun j i ↦ h01 j i ω) hi
    have h₃ : Real.log (tally (1 - θ) (Icc (-(D : ℤ)) D) (fun j i ↦ χ j i ω) N 0) ≤
        2 * θ * N + a⁻¹ * T ω - 1 := by
      have := hlog ω
      rw [hT] at this
      rw [hT]
      exact this
    have h₄ := mul_le_mul_of_nonneg_left hlx (show (0 : ℝ) ≤ 2 * D by linarith)
    linarith
  · have hb₀ : 0 ≤ b := by
      rw [hb]
      exact mul_nonneg (inv_pos.2 hl₀).le (inv_pos.2 ha₀).le
    have h₂ : ∫ ω, (c + b * T ω) ∂μ ≤ c + b * a := by
      rw [integral_add (integrable_const c) (hTi.1.const_mul b), integral_const, probReal_univ,
        one_smul, integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTi.2 hb₀)
    refine h₂.trans ?_
    have h₃ : c + b * a = (2 * θ * N + 4 * θ * D) / Real.log 2 := by
      have h₅ : a⁻¹ * a = 1 := inv_mul_cancel₀ ha₀.ne'
      rw [hc, hb, div_eq_mul_inv]
      linear_combination (Real.log 2)⁻¹ * h₅
    rw [h₃, div_le_iff₀ hl₀]
    have h₄ := mul_le_mul_of_nonneg_left hl.le
      (show 0 ≤ 8 * θ * (N + D) by
        have : 8 * θ * ((N : ℝ) + D) = 8 * (θ * N) + 8 * (θ * D) := by ring
        rw [this]
        linarith)
    linarith

end Mean

/-! ### Independence of places that are far apart -/

/-- Two places of the grid that differ by at least `R` in the level or in the place. -/
def Far (R : ℕ) (p q : ℕ × ℤ) : Prop :=
  R ≤ ((p.1 : ℤ) - q.1).natAbs ∨ R ≤ (p.2 - q.2).natAbs

/-- Variables on the grid are independent if they are pairwise at least `R` apart. -/
def FarIndependent {Ω : Type*} [MeasurableSpace Ω] (R : ℕ) (Z : ℕ → ℤ → Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∀ F : Finset (ℕ × ℤ), (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Far R p q) →
    iIndepFun (fun p : F ↦ Z p.1.1 p.1.2) μ

/-- The places of one class: the level and the place have given remainders. -/
def InClass (R : ℕ) (c : ℕ × ℕ) (j : ℕ) (i : ℤ) : Prop :=
  j % R = c.1 ∧ i % (R : ℤ) = c.2

theorem InClass.far {R : ℕ} {c : ℕ × ℕ} {p q : ℕ × ℤ} (hp : InClass R c p.1 p.2)
    (hq : InClass R c q.1 q.2) (h : p ≠ q) : Far R p q := by
  by_cases h₁ : p.1 = q.1
  · have h₂ : p.2 - q.2 ≠ 0 := fun h₃ ↦ h (Prod.ext h₁ (sub_eq_zero.1 h₃))
    have h₃ : (R : ℤ) ∣ p.2 - q.2 := Int.ModEq.dvd (hq.2.trans hp.2.symm)
    exact Or.inr (Nat.le_of_dvd (Int.natAbs_pos.2 h₂) (Int.natCast_dvd.1 h₃))
  · have h₂ : (p.1 : ℤ) - q.1 ≠ 0 := fun h₃ ↦ h₁ (Nat.cast_injective (sub_eq_zero.1 h₃))
    have h₄ : (q.1 : ℤ) % R = (p.1 : ℤ) % R := by
      have h₅ : q.1 % R = p.1 % R := hq.1.trans hp.1.symm
      exact_mod_cast h₅
    have h₃ : (R : ℤ) ∣ (p.1 : ℤ) - q.1 := Int.ModEq.dvd h₄
    exact Or.inl (Nat.le_of_dvd (Int.natAbs_pos.2 h₂) (Int.natCast_dvd.1 h₃))

section Marks

variable {Ω : Type*} {Z : ℕ → ℤ → Ω → ℝ}

/-- The mark at a place where `Z` is above `u`. -/
noncomputable def mark (Z : ℕ → ℤ → Ω → ℝ) (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) : ℝ :=
  {ω | u < Z j i ω}.indicator (fun _ ↦ 1) ω

/-- The same, for the places of one class only. -/
noncomputable def classMark (Z : ℕ → ℤ → Ω → ℝ) (R : ℕ) (c : ℕ × ℕ) (u : ℝ) (j : ℕ) (i : ℤ)
    (ω : Ω) : ℝ :=
  {ω | InClass R c j i ∧ u < Z j i ω}.indicator (fun _ ↦ 1) ω

theorem mark_of_lt {u : ℝ} {j : ℕ} {i : ℤ} {ω : Ω} (h : u < Z j i ω) : mark Z u j i ω = 1 :=
  Set.indicator_of_mem (s := {ω | u < Z j i ω}) h _

theorem mark_of_not {u : ℝ} {j : ℕ} {i : ℤ} {ω : Ω} (h : ¬ u < Z j i ω) : mark Z u j i ω = 0 :=
  Set.indicator_of_notMem (s := {ω | u < Z j i ω}) h _

theorem mark_nonneg (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) : 0 ≤ mark Z u j i ω := by
  by_cases h : u < Z j i ω
  · rw [mark_of_lt h]
    exact zero_le_one
  · rw [mark_of_not h]

theorem mark_le_one (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) : mark Z u j i ω ≤ 1 := by
  by_cases h : u < Z j i ω
  · rw [mark_of_lt h]
  · rw [mark_of_not h]
    exact zero_le_one

theorem classMark_of {R : ℕ} {c : ℕ × ℕ} {u : ℝ} {j : ℕ} {i : ℤ} {ω : Ω}
    (h : InClass R c j i ∧ u < Z j i ω) : classMark Z R c u j i ω = 1 :=
  Set.indicator_of_mem (s := {ω | InClass R c j i ∧ u < Z j i ω}) h _

theorem classMark_of_not {R : ℕ} {c : ℕ × ℕ} {u : ℝ} {j : ℕ} {i : ℤ} {ω : Ω}
    (h : ¬ (InClass R c j i ∧ u < Z j i ω)) : classMark Z R c u j i ω = 0 :=
  Set.indicator_of_notMem (s := {ω | InClass R c j i ∧ u < Z j i ω}) h _

theorem classMark_zero_or_one (R : ℕ) (c : ℕ × ℕ) (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) :
    classMark Z R c u j i ω = 0 ∨ classMark Z R c u j i ω = 1 := by
  by_cases h : InClass R c j i ∧ u < Z j i ω
  · exact Or.inr (classMark_of h)
  · exact Or.inl (classMark_of_not h)

theorem classMark_nonneg (R : ℕ) (c : ℕ × ℕ) (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) :
    0 ≤ classMark Z R c u j i ω := by
  rcases classMark_zero_or_one (Z := Z) R c u j i ω with h | h <;> rw [h]
  exact zero_le_one

theorem classMark_le_one (R : ℕ) (c : ℕ × ℕ) (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) :
    classMark Z R c u j i ω ≤ 1 := by
  rcases classMark_zero_or_one (Z := Z) R c u j i ω with h | h <;> rw [h]
  exact zero_le_one

theorem measurable_classMark [MeasurableSpace Ω] (hZ : ∀ j i, Measurable (Z j i)) (R : ℕ)
    (c : ℕ × ℕ) (u : ℝ) (j : ℕ) (i : ℤ) : Measurable (classMark Z R c u j i) :=
  measurable_const.indicator
    ((MeasurableSet.const (InClass R c j i)).inter (measurableSet_lt measurable_const (hZ j i)))

/-- Every place belongs to a class. -/
theorem mark_le_sum_classMark {R : ℕ} (hR : 1 ≤ R) (u : ℝ) (j : ℕ) (i : ℤ) (ω : Ω) :
    mark Z u j i ω ≤ ∑ c ∈ range R ×ˢ range R, classMark Z R c u j i ω := by
  have h₀ : ∀ c ∈ range R ×ˢ range R, 0 ≤ classMark Z R c u j i ω :=
    fun c _ ↦ classMark_nonneg R c u j i ω
  by_cases h : u < Z j i ω
  · have hR' : (0 : ℤ) < R := by omega
    have h₁ := Int.emod_nonneg i hR'.ne'
    have h₂ := Int.emod_lt_of_pos i hR'
    have h₃ : (j % R, (i % (R : ℤ)).toNat) ∈ range R ×ˢ range R :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hR), Finset.mem_range.2 (by omega)⟩
    have h₄ : InClass R (j % R, (i % (R : ℤ)).toNat) j i := ⟨rfl, (Int.toNat_of_nonneg h₁).symm⟩
    have h₅ : mark Z u j i ω = classMark Z R (j % R, (i % (R : ℤ)).toNat) u j i ω :=
      (mark_of_lt h).trans (classMark_of ⟨h₄, h⟩).symm
    rw [h₅]
    exact Finset.single_le_sum (f := fun c ↦ classMark Z R c u j i ω) h₀ h₃
  · rw [mark_of_not h]
    exact Finset.sum_nonneg h₀

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Places of one class carry marks together only as often as independent ones. -/
theorem integral_prod_classMark_le (hZ : ∀ j i, Measurable (Z j i)) {R : ℕ}
    (hind : FarIndependent R Z μ) {u ϖ : ℝ} (hu : ∀ j i, μ.real {ω | u < Z j i ω} ≤ ϖ)
    (c : ℕ × ℕ) (F : Finset (ℕ × ℤ)) :
    ∫ ω, ∏ p ∈ F, classMark Z R c u p.1 p.2 ω ∂μ ≤ ϖ ^ F.card := by
  have hϖ : 0 ≤ ϖ := measureReal_nonneg.trans (hu 0 0)
  by_cases hF : ∀ p ∈ F, InClass R c p.1 p.2
  · have h₁ := hind F fun p hp q hq h ↦ (hF p hp).far (hF q hq) h
    obtain ⟨S, hS⟩ : ∃ S : Set Ω,
        S = ⋂ p ∈ (Finset.univ : Finset F), (fun ω ↦ Z p.1.1 p.1.2 ω) ⁻¹' Set.Ioi u := ⟨_, rfl⟩
    have hSm : MeasurableSet S := by
      rw [hS]
      exact Finset.measurableSet_biInter _ fun p _ ↦ hZ p.1.1 p.1.2 measurableSet_Ioi
    have h₂ : μ S = ∏ p : F, μ ((fun ω ↦ Z p.1.1 p.1.2 ω) ⁻¹' Set.Ioi u) := by
      rw [hS]
      exact h₁.measure_inter_preimage_eq_mul Finset.univ fun p _ ↦ measurableSet_Ioi
    have h₃ : μ.real S ≤ ϖ ^ F.card := by
      rw [measureReal_def, h₂, ENNReal.toReal_prod]
      refine (Finset.prod_le_prod₀ (fun p _ ↦ ENNReal.toReal_nonneg) fun p _ ↦
        hu p.1.1 p.1.2).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have h₄ : ∀ ω, ∏ p ∈ F, classMark Z R c u p.1 p.2 ω ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h]
        exact Finset.prod_le_one₀ (fun p _ ↦ classMark_nonneg R c u p.1 p.2 ω)
          fun p _ ↦ classMark_le_one R c u p.1 p.2 ω
      · rw [Set.indicator_of_notMem h]
        have h₅ : ∃ p ∈ F, ¬ u < Z p.1 p.2 ω := by
          by_contra h₆
          push Not at h₆
          refine h ?_
          rw [hS]
          exact Set.mem_iInter₂.2 fun p _ ↦ h₆ p.1 p.2
        obtain ⟨p, hp, h₆⟩ := h₅
        have h₇ : ∏ p ∈ F, classMark Z R c u p.1 p.2 ω = 0 :=
          Finset.prod_eq_zero hp (classMark_of_not fun h₈ ↦ h₆ h₈.2)
        exact h₇.le
    have h₅ : ∀ ω, 0 ≤ ∏ p ∈ F, classMark Z R c u p.1 p.2 ω := fun ω ↦
      Finset.prod_nonneg fun p _ ↦ classMark_nonneg R c u p.1 p.2 ω
    have h₆ : ∫ ω, ∏ p ∈ F, classMark Z R c u p.1 p.2 ω ∂μ ≤
        ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ h₅) ((integrable_const (1 : ℝ)).indicator hSm)
        (ae_of_all _ h₄)
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one] at h₆
    exact h₆.trans h₃
  · push Not at hF
    obtain ⟨p, hp, h₁⟩ := hF
    have h₂ : (fun ω ↦ ∏ p ∈ F, classMark Z R c u p.1 p.2 ω) = fun _ ↦ 0 := funext fun ω ↦
      Finset.prod_eq_zero hp (classMark_of_not fun h₃ ↦ h₁ h₃.1)
    rw [h₂, integral_zero]
    exact pow_nonneg hϖ _

/-- **How many variables above `u` a slow way can meet.** -/
theorem exists_level_bound (hZ : ∀ j i, Measurable (Z j i)) {R : ℕ} (hR : 1 ≤ R)
    (hind : FarIndependent R Z μ) {u θ : ℝ} (hθ : 0 < θ)
    (hu : ∀ j i, μ.real {ω | u < Z j i ω} ≤ θ ^ 2) (D N : ℕ) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∀ ω, 0 ≤ M ω) ∧
      (∀ ω i, IsWay D N i → ∑ j ∈ range N, mark Z u j (i j) ω ≤ M ω) ∧
      ∫ ω, M ω ∂μ ≤ 8 * R ^ 2 * θ * (N + D) := by
  have hR₁ : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hθ' : θ ≤ 1 / 2
  · choose M hM₁ hM₂ hM₃ hM₄ using fun c : ℕ × ℕ ↦ exists_marks_bound (μ := μ)
      (measurable_classMark hZ R c u) (classMark_zero_or_one R c u) hθ hθ'
      (integral_prod_classMark_le hZ hind hu c) D N
    refine ⟨fun ω ↦ ∑ c ∈ range R ×ˢ range R, M c ω, integrable_finsetSum _ fun c _ ↦ hM₁ c,
      fun ω ↦ Finset.sum_nonneg fun c _ ↦ hM₂ c ω, fun ω i hi ↦ ?_, ?_⟩
    · refine (Finset.sum_le_sum fun j _ ↦ mark_le_sum_classMark hR u j (i j) ω).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun c _ ↦ hM₃ c ω i hi
    · have h₁ : ∫ ω, ∑ c ∈ range R ×ˢ range R, M c ω ∂μ =
          ∑ c ∈ range R ×ˢ range R, ∫ ω, M c ω ∂μ := integral_finsetSum _ fun c _ ↦ hM₁ c
      refine h₁.le.trans ((Finset.sum_le_sum fun c _ ↦ hM₄ c).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  · push Not at hθ'
    refine ⟨fun _ ↦ N, integrable_const _, fun _ ↦ hN, fun ω i _ ↦ ?_, ?_⟩
    · have h₁ : ∑ j ∈ range N, mark Z u j (i j) ω ≤ (range N).card • (1 : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ mark_le_one u j (i j) ω
      rw [Finset.card_range, nsmul_eq_mul, mul_one] at h₁
      exact h₁
    · have h₀ : ∫ _ω, (N : ℝ) ∂μ = N := by rw [integral_const, probReal_univ, one_smul]
      refine h₀.le.trans ?_
      have h₁ : 1 ≤ 8 * (R : ℝ) ^ 2 * θ := by nlinarith
      have h₂ := mul_le_mul_of_nonneg_right h₁ (add_nonneg hN hD)
      linarith

end Marks

/-! ### Adding up the heights -/

/-- A number is at most the sum of the dyadic heights below it. -/
theorem min_sub_le_sum {Ω : Type*} (Z : ℕ → ℤ → Ω → ℝ) (s : ℝ) (j : ℕ) (i : ℤ)
    (ω : Ω) (K : ℕ) :
    min (Z j i ω) (s * 2 ^ K) - s ≤ ∑ k ∈ range K, s * 2 ^ k * mark Z (s * 2 ^ k) j i ω := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero, mul_one, sub_nonpos]
    exact min_le_right _ _
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases h : s * 2 ^ K < Z j i ω
    · rw [mark_of_lt h, mul_one]
      rw [min_eq_right h.le] at ih
      have h₁ := min_le_right (Z j i ω) (s * 2 ^ (K + 1))
      have h₂ : s * 2 ^ (K + 1) = s * 2 ^ K + s * 2 ^ K := by ring
      linarith
    · rw [mark_of_not h, mul_zero, add_zero]
      rw [min_eq_left (not_lt.1 h)] at ih
      exact (sub_le_sub_right (min_le_left _ _) _).trans ih

/-- The constant in `exists_bound_along_ways`. -/
noncomputable def wayConst (R : ℕ) (κ C₀ : ℝ) : ℝ :=
  8 * R ^ 2 * √C₀ / (1 - (2 : ℝ) ^ (1 - κ / 2))

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → ℤ → Ω → ℝ}

/-- **Large values along slow ways.**  If `P (Z j i > u) ≤ C₀ * u ^ (-κ)` for `u ≥ s`, with `κ > 2`,
and if variables at least `R` apart are independent, then the mean of the supremum over all slow
ways of the sum of the parts of the `Z j (i j)` above `s` is at most
`wayConst R κ C₀ * s ^ (1 - κ / 2) * (N + D)`. -/
theorem exists_bound_along_ways (hZ : ∀ j i, Measurable (Z j i)) {R : ℕ} (hR : 1 ≤ R)
    (hind : FarIndependent R Z μ) {κ C₀ s : ℝ} (hκ : 2 < κ) (hC : 0 < C₀) (hs : 0 < s)
    (hP : ∀ u, s ≤ u → ∀ j i, μ.real {ω | u < Z j i ω} ≤ C₀ * u ^ (-κ)) (D N : ℕ) :
    ∃ M : Ω → ℝ≥0∞, AEMeasurable M μ ∧
      (∀ ω i, IsWay D N i →
        ENNReal.ofReal (∑ j ∈ range N, max (Z j (i j) ω - s) 0) ≤ M ω) ∧
      ∫⁻ ω, M ω ∂μ ≤ ENNReal.ofReal (wayConst R κ C₀ * s ^ (1 - κ / 2) * (N + D)) := by
  have hu : ∀ k : ℕ, 0 < s * 2 ^ k := fun k ↦ mul_pos hs (pow_pos two_pos k)
  have hsu : ∀ k : ℕ, s ≤ s * 2 ^ k := fun k ↦
    le_mul_of_one_le_right hs.le (one_le_pow₀ one_le_two)
  have hθ : ∀ k : ℕ, 0 < √C₀ * (s * 2 ^ k) ^ (-(κ / 2)) := fun k ↦
    mul_pos (Real.sqrt_pos.2 hC) (Real.rpow_pos_of_pos (hu k) _)
  have hsq : ∀ k : ℕ, (√C₀ * (s * 2 ^ k) ^ (-(κ / 2))) ^ 2 = C₀ * (s * 2 ^ k) ^ (-κ) := by
    intro k
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_natCast, ← Real.rpow_mul (hu k).le]
    congr 2
    push_cast
    ring
  choose M hM₁ hM₂ hM₃ hM₄ using fun k : ℕ ↦ exists_level_bound (μ := μ) hZ hR hind
    (u := s * 2 ^ k) (hθ k) (fun j i ↦ (hP _ (hsu k) j i).trans_eq (hsq k).symm) D N
  -- the ratio of the bounds for two heights that follow each other
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (1 - κ / 2) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by
    rw [hq]
    exact Real.rpow_nonneg zero_le_two _
  have hq₁ : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * R ^ 2 * √C₀ * s ^ (1 - κ / 2) * (N + D) := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by
    rw [hA]
    have : 0 ≤ s ^ (1 - κ / 2) := Real.rpow_nonneg hs.le _
    positivity
  have hb : ∀ k : ℕ, s * 2 ^ k * ∫ ω, M k ω ∂μ ≤ A * q ^ k := by
    intro k
    refine (mul_le_mul_of_nonneg_left (hM₄ k) (hu k).le).trans (le_of_eq ?_)
    have h₁ : s * 2 ^ k * (s * 2 ^ k) ^ (-(κ / 2)) = s ^ (1 - κ / 2) * q ^ k := by
      rw [hq, Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow hs.le (pow_nonneg zero_le_two k),
        sub_eq_add_neg, Real.rpow_add (hu k), Real.rpow_one]
    rw [hA]
    linear_combination (8 * (R : ℝ) ^ 2 * √C₀ * (N + D)) * h₁
  refine ⟨fun ω ↦ ∑' k, ENNReal.ofReal (s * 2 ^ k * M k ω),
    AEMeasurable.tsum fun k ↦ ((hM₁ k).const_mul _).aemeasurable.ennreal_ofReal,
    fun ω i hi ↦ ?_, ?_⟩
  · -- a height above all `Z` on the way
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((∑ j ∈ range N, |Z j (i j) ω|) / s) one_lt_two
    have hK' : ∀ j ∈ range N, Z j (i j) ω ≤ s * 2 ^ K := by
      intro j hj
      have h₁ : |Z j (i j) ω| ≤ ∑ j ∈ range N, |Z j (i j) ω| :=
        Finset.single_le_sum (f := fun j ↦ |Z j (i j) ω|) (fun _ _ ↦ abs_nonneg _) hj
      have h₂ := (div_lt_iff₀ hs).1 hK
      have h₃ := le_abs_self (Z j (i j) ω)
      linarith
    have h₁ : ∑ j ∈ range N, max (Z j (i j) ω - s) 0 ≤ ∑ k ∈ range K, s * 2 ^ k * M k ω := by
      have h₂ : ∀ j ∈ range N, max (Z j (i j) ω - s) 0 ≤
          ∑ k ∈ range K, s * 2 ^ k * mark Z (s * 2 ^ k) j (i j) ω := by
        intro j hj
        have h₃ := min_sub_le_sum Z s j (i j) ω K
        rw [min_eq_left (hK' j hj)] at h₃
        exact max_le h₃ (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hu k).le (mark_nonneg (s * 2 ^ k) j (i j) ω))
      refine (Finset.sum_le_sum h₂).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM₃ k ω i hi) (hu k).le
    refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hu k).le (hM₂ k ω)]
    exact ENNReal.sum_le_tsum _
  · have h₀ : ∫⁻ ω, ∑' k, ENNReal.ofReal (s * 2 ^ k * M k ω) ∂μ =
        ∑' k, ∫⁻ ω, ENNReal.ofReal (s * 2 ^ k * M k ω) ∂μ :=
      lintegral_tsum fun k ↦ ((hM₁ k).const_mul _).aemeasurable.ennreal_ofReal
    have h₁ : ∀ k, ∫⁻ ω, ENNReal.ofReal (s * 2 ^ k * M k ω) ∂μ ≤ ENNReal.ofReal (A * q ^ k) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal ((hM₁ k).const_mul _)
        (ae_of_all _ fun ω ↦ mul_nonneg (hu k).le (hM₂ k ω)), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (hb k)
    refine h₀.le.trans ((ENNReal.tsum_le_tsum h₁).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hA₀ (pow_nonneg hq₀ k))
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left A), tsum_mul_left,
      tsum_geometric_of_lt_one hq₀ hq₁, hA, hq, wayConst]
    congr 1
    ring

/-- **The same as a probability**: up to a small probability all slow ways at once have a small sum
of the parts above `s`. -/
theorem measure_exists_way_le (hZ : ∀ j i, Measurable (Z j i)) {R : ℕ} (hR : 1 ≤ R)
    (hind : FarIndependent R Z μ) {κ C₀ s : ℝ} (hκ : 2 < κ) (hC : 0 < C₀) (hs : 0 < s)
    (hP : ∀ u, s ≤ u → ∀ j i, μ.real {ω | u < Z j i ω} ≤ C₀ * u ^ (-κ)) (D N : ℕ) {t : ℝ}
    (ht : 0 < t) :
    μ {ω | ∃ i, IsWay D N i ∧ t ≤ ∑ j ∈ range N, max (Z j (i j) ω - s) 0} ≤
      ENNReal.ofReal (wayConst R κ C₀ * s ^ (1 - κ / 2) * (N + D) / t) := by
  obtain ⟨M, hM₁, hM₂, hM₃⟩ := exists_bound_along_ways hZ hR hind hκ hC hs hP D N
  have h₁ : {ω | ∃ i, IsWay D N i ∧ t ≤ ∑ j ∈ range N, max (Z j (i j) ω - s) 0} ⊆
      {ω | ENNReal.ofReal t ≤ M ω} := by
    rintro ω ⟨i, hi, h⟩
    exact (ENNReal.ofReal_le_ofReal h).trans (hM₂ ω i hi)
  refine (measure_mono h₁).trans ((meas_ge_le_lintegral_div hM₁ (ENNReal.ofReal_pos.2 ht).ne'
    ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_div_right hM₃ _

end Main

end KExclusionFlux.KExclusion.Price
