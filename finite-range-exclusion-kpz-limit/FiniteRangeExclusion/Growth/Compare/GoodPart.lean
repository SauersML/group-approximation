/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Means

/-!
# The good part: moving and inserting rings

Let the rings `ζ` lead from the flip `e` to the flip `e'`.  If the rings `l` have the block `B`, let
them act on `e'`; or put `ζ` in front of them and let all of them act on `e`: the result is the
same, and so is the block.  The rings inside the block and those outside are independent, so only
the number of rings inside the block enters into the ratio of the two probabilities
(`ringWeight_insert`).  This proves `GoodPart`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

section Weights

variable {I : Type*}

theorem pow_le_prod (ρ : I → ℝ≥0) (q : ℝ≥0) (ζ : List I) (h : ∀ i ∈ ζ, q ≤ ρ i) :
    q ^ ζ.length ≤ (ζ.map ρ).prod := by
  induction ζ with
  | nil => simp
  | cons i ζ ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact mul_le_mul' (h i List.mem_cons_self) (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

theorem factorial_add_le {a b n : ℕ} (h : b + a ≤ n) : (a + b).factorial ≤ b.factorial * n ^ a := by
  rw [add_comm a b, ← Nat.factorial_mul_ascFactorial]
  refine Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add b a).trans ?_)
  exact Nat.pow_le_pow_left h a

variable [Fintype I]

/-- **Inserting rings.**  In front of at most `K` rings put at most `n` others, each of a clock that
rings on average at least `q` times.  The probability falls at most by a constant factor. -/
theorem ringWeight_insert (ρ : I → ℝ≥0) {q : ℝ≥0} (hq : 0 < q) (hq1 : q ≤ 1) {n K : ℕ}
    (ζ u : List I) (hζ : ζ.length ≤ n) (hζq : ∀ i ∈ ζ, q ≤ ρ i) (hu : u.length ≤ K) :
    ringWeight ρ u ≤ (((K + n : ℕ) : ℝ≥0) / q) ^ n * ringWeight ρ (ζ ++ u) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = ((K + n : ℕ) : ℝ≥0) / q := ⟨_, rfl⟩
  have h1 : ((K + n : ℕ) : ℝ≥0) ^ ζ.length ≤ c ^ n * (ζ.map ρ).prod := by
    calc ((K + n : ℕ) : ℝ≥0) ^ ζ.length = c ^ ζ.length * q ^ ζ.length := by
          rw [← mul_pow, hc, div_mul_cancel₀ _ hq.ne']
      _ ≤ c ^ n * (ζ.map ρ).prod := by
          refine mul_le_mul' ?_ (pow_le_prod ρ q ζ hζq)
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · have h2 : ζ.length = n := by omega
            rw [h2]
          · refine pow_le_pow_right₀ ?_ hζ
            rw [hc, one_le_div hq]
            refine hq1.trans ?_
            have h2 : 1 ≤ K + n := by omega
            exact_mod_cast h2
  have h2 : (((ζ.length + u.length).factorial : ℕ) : ℝ≥0) ≤
      (u.length.factorial : ℝ≥0) * (c ^ n * (ζ.map ρ).prod) := by
    have h3 : (ζ.length + u.length).factorial ≤ u.length.factorial * (K + n) ^ ζ.length :=
      factorial_add_le (by omega)
    calc (((ζ.length + u.length).factorial : ℕ) : ℝ≥0)
        ≤ ((u.length.factorial * (K + n) ^ ζ.length : ℕ) : ℝ≥0) := Nat.cast_le.2 h3
      _ = (u.length.factorial : ℝ≥0) * ((K + n : ℕ) : ℝ≥0) ^ ζ.length := by
          rw [Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_right h1 _
  have hf : (0 : ℝ≥0) < ((ζ.length + u.length).factorial : ℕ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hg : (0 : ℝ≥0) < (u.length.factorial : ℕ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h3 : (u.map ρ).prod / (u.length.factorial : ℝ≥0) ≤
      c ^ n * (((ζ ++ u).map ρ).prod / ((ζ ++ u).length.factorial : ℝ≥0)) := by
    rw [List.map_append, List.prod_append, List.length_append, div_le_iff₀ hg]
    calc (u.map ρ).prod = (u.map ρ).prod * 1 := (mul_one _).symm
      _ ≤ (u.map ρ).prod * ((u.length.factorial : ℝ≥0) * (c ^ n * (ζ.map ρ).prod) /
            ((ζ.length + u.length).factorial : ℕ)) :=
          mul_le_mul_right ((one_le_div hf).2 h2) _
      _ = c ^ n * ((ζ.map ρ).prod * (u.map ρ).prod /
            ((ζ.length + u.length).factorial : ℕ)) * (u.length.factorial : ℝ≥0) := by ring
  rw [ringWeight, ringWeight, ← hc, mul_left_comm]
  exact mul_le_mul_right h3 _

/-- If the function `g` is dominated by `f` after an insertion that costs a factor `c`, then the
mean of `g` is at most `c` times the mean of `f`. -/
theorem ringMean_insert (ρ : I → ℝ≥0) (ζ : List I) (c : ℝ≥0∞) (g f : List I → ℝ≥0∞)
    (h : ∀ u, g u = 0 ∨
      ((ringWeight ρ u : ℝ≥0∞) ≤ c * ringWeight ρ (ζ ++ u) ∧ g u ≤ f (ζ ++ u))) :
    ringMean ρ g ≤ c * ringMean ρ f := by
  calc ringMean ρ g ≤ ∑' u, c * ((ringWeight ρ (ζ ++ u) : ℝ≥0∞) * f (ζ ++ u)) := by
        refine ENNReal.tsum_le_tsum fun u ↦ ?_
        rcases h u with h0 | ⟨h1, h2⟩
        · rw [h0, mul_zero]
          exact zero_le
        · rw [← mul_assoc]
          exact mul_le_mul' h1 h2
    _ = c * ∑' u, (ringWeight ρ (ζ ++ u) : ℝ≥0∞) * f (ζ ++ u) := ENNReal.tsum_mul_left
    _ ≤ c * ringMean ρ f := mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        (List.append_right_injective ζ) fun w ↦ (ringWeight ρ w : ℝ≥0∞) * f w) _

end Weights

variable {V Ω I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {adj : V → V → Prop}
  {ht : Ω → V → ℤ} {R : Rings Ω I} {supp : I → Finset V}

open Classical in
/-- The comparison on the event that the block is `B`. -/
theorem good_block (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (ρ : I → ℝ≥0) {q : ℝ≥0}
    (hq : 0 < q) (hq1 : q ≤ 1) {n K : ℕ} {W : Finset V} (B : Finset V) (G : Ω → ℝ) {e e' : Flip ht}
    {ζ : List I} (hζ : ζ.length ≤ n) (hζi : ∀ i ∈ ζ, supp i ⊆ W ∧ q ≤ ρ i)
    (hlo : R.run e.lo ζ = e'.lo) (hhi : R.run e.hi ζ = e'.hi) :
    ringMean ρ (fun l ↦ if block adj supp W l = B then
        (if B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K then gap R G e' l
          else 0) else 0) ≤
      (((((K + n : ℕ) : ℝ≥0) / q) ^ n : ℝ≥0) : ℝ≥0∞) *
        ringMean ρ fun l ↦ if block adj supp W l = B then gap R G e l else 0 := by
  have hrun : ∀ (e₁ : Flip ht) (l : List I), block adj supp W l = B → gap R G e₁ l =
      gap R G e₁ ((l.filter fun i ↦ supp i ⊆ B) ++ l.filter fun i ↦ ¬ supp i ⊆ B) := by
    intro e₁ l hl
    have ho := ((block_eq_iff hR.conn).1 hl).2
    rw [gap, gap, ← run_eq hh hR l ho, ← run_eq hh hR l ho]
  have hgap : ∀ u v : List I, gap R G e' (u ++ v) = gap R G e ((ζ ++ u) ++ v) := by
    intro u v
    rw [gap, gap, List.append_assoc, run_append e.hi, run_append e.lo, hlo, hhi]
  rw [ringMean_block hR ρ W B
      (fun l ↦ if B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K then gap R G e' l else 0)
      (fun u v ↦ if B.card ≤ K ∧ u.length ≤ K then gap R G e' (u ++ v) else 0)
      fun l hl ↦ by simp only [hrun e' l hl],
    ringMean_block hR ρ W B (gap R G e) (fun u v ↦ gap R G e (u ++ v)) fun l hl ↦ hrun e l hl]
  refine ringMean_insert _ ζ _ _ _ fun u ↦ ?_
  by_cases hu : block adj supp W u = B ∧ u.length ≤ K
  · right
    have hWB : W ⊆ B := by
      rw [← hu.1]
      exact subset_block
    constructor
    · rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      refine ringWeight_insert _ hq hq1 ζ u hζ (fun i hi ↦ ?_) hu.2
      have h1 : onlyRate (fun i ↦ supp i ⊆ B) ρ i = ρ i := if_pos ((hζi i hi).1.trans hWB)
      rw [h1]
      exact (hζi i hi).2
    · refine ringMean_mono fun v ↦ ?_
      have hb : block adj supp W (ζ ++ u) = B := by
        rw [block_append fun i hi ↦ (hζi i hi).1, hu.1]
      by_cases h1 : block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i
      · have h2 : block adj supp W (ζ ++ u) = B ∧ ∀ i ∈ v, Outer adj supp B i := ⟨hb, h1.2⟩
        rw [if_pos h1, if_pos h2, ← hgap u v]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · rw [if_neg h1]
        exact zero_le
  · left
    refine (ringMean_congr (G := fun _ ↦ 0) fun v ↦ ?_).trans (ringMean_const _ 0)
    by_cases h1 : block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i
    · have h2 : ¬ (B.card ≤ K ∧ u.length ≤ K) := fun h ↦ hu ⟨h1.1, h.2⟩
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

/-- **Two flips with the same surroundings are comparable after a short time.** -/
theorem goodPart (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) :
    GoodPart adj ht R supp := by
  classical
  intro δ q n₁ K W hδ hq hq1 hconn G hG e e' he he' hee
  lift q to ℝ≥0 using hq.le
  obtain ⟨ζ, hζ, hζi, hlo, hhi⟩ := hconn e e' he he' hee
  rw [jump_semi hR hδ hG, jump_semi hR hδ hG]
  have hc : ENNReal.ofReal ((((K + n₁ : ℕ) : ℝ) / q) ^ n₁) =
      (((((K + n₁ : ℕ) : ℝ≥0) / q) ^ n₁ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast]
  have h1 : mean R δ (gap R G e') =
      mean R δ (fun l ↦ if (block adj supp W l).card ≤ K ∧
        (l.filter fun i ↦ supp i ⊆ block adj supp W l).length ≤ K then gap R G e' l else 0) +
      rest adj supp R δ K (fun _ ↦ True) W G e' := by
    rw [rest, mean, mean, mean, ← ringMean_add]
    refine ringMean_congr fun l ↦ ?_
    by_cases hl : Good adj supp K W l
    · have h2 : ¬ (True ∧ ¬ Good adj supp K W l) := fun h ↦ h.2 hl
      have h3 : (block adj supp W l).card ≤ K ∧
        (l.filter fun i ↦ supp i ⊆ block adj supp W l).length ≤ K := hl
      rw [if_pos h3, if_neg h2, add_zero]
    · have h2 : True ∧ ¬ Good adj supp K W l := ⟨trivial, hl⟩
      have h3 : ¬ ((block adj supp W l).card ≤ K ∧
        (l.filter fun i ↦ supp i ⊆ block adj supp W l).length ≤ K) := hl
      rw [if_neg h3, if_pos h2, zero_add]
  rw [h1, hc]
  refine add_le_add ?_ le_rfl
  rw [mean, mean]
  calc ringMean (hits R δ) (fun l ↦ if (block adj supp W l).card ≤ K ∧
        (l.filter fun i ↦ supp i ⊆ block adj supp W l).length ≤ K then gap R G e' l else 0)
      = ∑ B, ringMean (hits R δ) (fun l ↦ if block adj supp W l = B then
          (if B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K then gap R G e' l else 0)
          else 0) :=
        (sum_blocks (hits R δ) W fun B l ↦
          if B.card ≤ K ∧ (l.filter fun i ↦ supp i ⊆ B).length ≤ K then gap R G e' l else 0).symm
    _ ≤ ∑ B, (((((K + n₁ : ℕ) : ℝ≥0) / q) ^ n₁ : ℝ≥0) : ℝ≥0∞) *
          ringMean (hits R δ) fun l ↦ if block adj supp W l = B then gap R G e l else 0 :=
        Finset.sum_le_sum fun B _ ↦ good_block hh hR (hits R δ) (NNReal.coe_pos.1 hq)
          (by exact_mod_cast hq1) B G hζ
          (fun i hi ↦ ⟨(hζi i hi).1, NNReal.le_toNNReal_of_coe_le (hζi i hi).2⟩) hlo hhi
    _ = (((((K + n₁ : ℕ) : ℝ≥0) / q) ^ n₁ : ℝ≥0) : ℝ≥0∞) * ringMean (hits R δ) (gap R G e) := by
        rw [← Finset.mul_sum, sum_blocks (hits R δ) W fun _ l ↦ gap R G e l]

end FiniteRangeExclusion.Growth.Compare
