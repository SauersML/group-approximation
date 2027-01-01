/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Flips
public import FiniteRangeExclusion.Growth.Quiet.Words

/-!
# Means over the rings, sorted by the block

* `jump_semi`: the increment of `e^(δ R) G` over a flip is the mean of `gap`.
* `ringMean_block`: on the event that the block is `B`, the rings inside `B` and the rings outside
  are independent.
* `sum_blocks`: a mean is the sum over all possible blocks.
* `sq_ringMean_le`: the square of a mean is at most the mean of the square.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

section Law

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {δ : ℝ}

omit [Fintype I] in
theorem coe_hits (hR : R.Nonneg) (hδ : 0 ≤ δ) (i : I) : (hits R δ i : ℝ) = δ * R.rate i :=
  Real.coe_toNNReal _ (mul_nonneg hδ (hR i))

/-- The two ways to write the probability of the rings `l`. -/
theorem coe_ringWeight (hR : R.Nonneg) (hδ : 0 ≤ δ) (l : List I) :
    (ringWeight (hits R δ) l : ℝ) = R.weight δ l := by
  have h1 : (((l.map (hits R δ)).prod : ℝ≥0) : ℝ) = δ ^ l.length * (l.map R.rate).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, NNReal.coe_mul, ih, coe_hits hR hδ, List.length_cons,
        List.map_cons, List.prod_cons, pow_succ]
      ring
  have h2 : ∑ i, (hits R δ i : ℝ) = δ * R.total := by
    rw [Rings.total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ coe_hits hR hδ i
  rw [ringWeight, NNReal.coe_mul, NNReal.coe_div, h1, NNReal.coe_natCast,
    Real.coe_toNNReal _ (Real.exp_pos _).le, h2, Rings.weight]
  ring

theorem summable_weight (hR : R.Nonneg) (hδ : 0 ≤ δ) : Summable (R.weight δ) := by
  have h1 : ∑' l, (ringWeight (hits R δ) l : ℝ≥0∞) = 1 := by
    rw [← ringMean_one (hits R δ), ringMean]
    exact tsum_congr fun l ↦ (mul_one _).symm
  have h2 : Summable (ringWeight (hits R δ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by rw [h1]; exact ENNReal.one_ne_top)
  exact (summable_congr fun l ↦ coe_ringWeight hR hδ l).1 (NNReal.summable_coe.2 h2)

theorem weight_nonneg (hR : R.Nonneg) (hδ : 0 ≤ δ) (l : List I) : 0 ≤ R.weight δ l := by
  rw [← coe_ringWeight hR hδ]
  exact NNReal.coe_nonneg _

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} {ht : Ω → V → ℤ}
  {supp : I → Finset V} {G : Ω → ℝ}

omit [Fintype V] in
/-- The increment of `e^(δ R) G` over a flip. -/
theorem jump_semi (hR : IsLocal adj ht R supp) (hδ : 0 ≤ δ) (hG : UnitMono ht G) (e : Flip ht) :
    e.jump (R.semi δ G) = mean R δ (gap R G e) := by
  have hw := weight_nonneg hR.nonneg hδ
  have h1 : ∀ x : Ω, Summable fun l ↦ R.weight δ l * G (R.run x l) := fun x ↦
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hw l) (hG.nonneg _))
      (fun l ↦ mul_le_of_le_one_right (hw l) (hG.le_one _)) (summable_weight hR.nonneg hδ)
  have h2 : R.semi δ G e.hi - R.semi δ G e.lo =
      ∑' l, R.weight δ l * (G (R.run e.hi l) - G (R.run e.lo l)) := by
    rw [Rings.semi, Rings.semi, ← (h1 e.hi).tsum_sub (h1 e.lo)]
    exact tsum_congr fun l ↦ (mul_sub _ _ _).symm
  have h3 : ∀ l, 0 ≤ R.weight δ l * (G (R.run e.hi l) - G (R.run e.lo l)) := fun l ↦
    mul_nonneg (hw l) (sub_nonneg.2 (hG.mono _ _ (run_mono hR l e.lo_le)))
  have h4 : Summable fun l ↦ R.weight δ l * (G (R.run e.hi l) - G (R.run e.lo l)) :=
    ((h1 e.hi).sub (h1 e.lo)).congr fun l ↦ (mul_sub _ _ _).symm
  rw [Flip.jump, h2, ENNReal.ofReal_tsum_of_nonneg h3 h4, mean, ringMean]
  refine tsum_congr fun l ↦ ?_
  rw [ENNReal.ofReal_mul (hw l), ← coe_ringWeight hR.nonneg hδ, ENNReal.ofReal_coe_nnreal, gap]

omit [Fintype V] [Fintype I] in
theorem gap_le_one (hG : UnitMono ht G) (e : Flip ht) (l : List I) : gap R G e l ≤ 1 := by
  rw [gap, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [hG.le_one (R.run e.hi l), hG.nonneg (R.run e.lo l)]

end Law

section Block

variable {V Ω I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {adj : V → V → Prop}
  {ht : Ω → V → ℤ} {R : Rings Ω I} {supp : I → Finset V}

open Classical in
/-- **Inside and outside are independent.**  If on the event that the block is `B` the function `f`
can be written with the rings inside `B` and the other rings, its mean over this event is a double
mean. -/
theorem ringMean_block (hR : IsLocal adj ht R supp) (ρ : I → ℝ≥0) (W B : Finset V)
    (f : List I → ℝ≥0∞) (Φ : List I → List I → ℝ≥0∞)
    (hf : ∀ l, block adj supp W l = B →
      f l = Φ (l.filter fun i ↦ supp i ⊆ B) (l.filter fun i ↦ ¬ supp i ⊆ B)) :
    ringMean ρ (fun l ↦ if block adj supp W l = B then f l else 0) =
      ringMean (onlyRate (fun i ↦ supp i ⊆ B) ρ) fun u ↦
        ringMean (onlyRate (fun i ↦ ¬ supp i ⊆ B) ρ) fun v ↦
          if block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i then Φ u v else 0 := by
  rw [← splitting ρ (fun i ↦ supp i ⊆ B) fun u v ↦
    if block adj supp W u = B ∧ ∀ i ∈ v, Outer adj supp B i then Φ u v else 0]
  refine ringMean_congr fun l ↦ ?_
  by_cases hb : block adj supp W l = B
  · rw [if_pos hb, if_pos ((block_eq_iff hR.conn).1 hb), hf l hb]
  · rw [if_neg hb, if_neg fun h ↦ hb ((block_eq_iff hR.conn).2 h)]

open Classical in
/-- A mean is the sum over all possible blocks. -/
theorem sum_blocks (ρ : I → ℝ≥0) (W : Finset V) (φ : Finset V → List I → ℝ≥0∞) :
    ∑ B, ringMean ρ (fun l ↦ if block adj supp W l = B then φ B l else 0) =
      ringMean ρ fun l ↦ φ (block adj supp W l) l := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _), ← ringMean_tsum]
  refine ringMean_congr fun l ↦ ?_
  refine (tsum_eq_single (block adj supp W l) fun B hB ↦ ?_).trans ?_
  · exact if_neg hB.symm
  · exact if_pos rfl

end Block

section Square

variable {I : Type*} [Fintype I]

theorem two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast h

/-- The square of a mean is at most the mean of the square. -/
theorem sq_ringMean_le (ρ : I → ℝ≥0) (f : List I → ℝ≥0∞) (hf : ∀ l, f l ≤ 1) :
    ringMean ρ f ^ 2 ≤ ringMean ρ fun l ↦ f l ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ringMean ρ f := ⟨_, rfl⟩
  have h1 : S ≤ 1 := by
    rw [hS, ← ringMean_one ρ]
    exact ringMean_mono hf
  have h2 : S ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
  have h3 : S ^ 2 + S ^ 2 ≤ S ^ 2 + ringMean ρ fun l ↦ f l ^ 2 := by
    calc S ^ 2 + S ^ 2 = 2 * S * S := by ring
      _ = ringMean ρ fun l ↦ 2 * S * f l := by rw [ringMean_mul_left, ← hS]
      _ ≤ ringMean ρ fun l ↦ S ^ 2 + f l ^ 2 := ringMean_mono fun l ↦ by
          rw [mul_assoc]
          exact two_mul_le S (f l)
      _ = S ^ 2 + ringMean ρ fun l ↦ f l ^ 2 := by rw [ringMean_add, ringMean_const]
  rw [← hS]
  exact (ENNReal.add_le_add_iff_left h2).1 h3

end Square

end FiniteRangeExclusion.Growth.Compare
