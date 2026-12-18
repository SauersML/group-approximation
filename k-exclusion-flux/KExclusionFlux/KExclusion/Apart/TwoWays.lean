/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Visits
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false

/-!
# Two cheap ways through a region are rarer than one

Let `H` be a finite region. A piece of a route that begins and ends in `H` *saves* `r` if it is
cheaper by more than `r` than the typical price `τ` of the whole units of time between its two ends
(`Piece.Saves`). Suppose that for any two points near `H` the best way from one to the other saves
`r` with probability at most `P`. Then

* there is a piece that saves `r` with probability at most `N ^ 2 * P`, where `N` is the number of
  points (`blockLaw_saves_le`);
* there are two such pieces that are never at the same place at the same moment with probability at
  most `(N ^ 2 * P) ^ 2` (`blockLaw_two_saves_le`).

So if `P` is exponentially small and `N` isn't large, two such pieces cost nearly twice as much in
the exponent as one of them. The second statement is the inequality of van den Berg and Kesten for
pieces, `blockLaw_piece_apart`.

`τ` may be any function of the time and the way. The page
`k-exclusion-is-rough-at-every-density-proof` of this repository uses this in Section 3.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- The piece `q` begins and ends in `H`, and it is cheaper by more than `r` than the typical price
`τ` of the whole units of time between. -/
def Piece.Saves (a b : ℝ) (τ : ℕ → ℤ → ℝ) (H : Set (ℤ × ℕ)) (r : ℝ) (ω : Blocks) (q : Piece) :
    Prop :=
  ∃ k₁ k₂ : ℕ, q.Spans H k₁ k₂ ∧ q.price a b ω < τ (k₂ - (k₁ + 1)) (q.y - q.x) - r

variable {a b : ℝ} {τ : ℕ → ℤ → ℝ} {H : Set (ℤ × ℕ)} {F : Finset (ℤ × ℕ)} {r r' P P' : ℝ}

/-- For any two points of `F` the best way from the one to the other saves `r` with probability at
most `P`. -/
def RareSaving (a b : ℝ) (τ : ℕ → ℤ → ℝ) (F : Finset (ℤ × ℕ)) (r P : ℝ) : Prop :=
  ∀ e ∈ F, ∀ e' ∈ F, e.2 ≤ e'.2 →
    blockLaw.real {ω | price a b univ ω e.2 (e'.2 - e.2) e.1 e'.1 <
      τ (e'.2 - e.2) (e'.1 - e.1) - r} ≤ P

/-- **One piece.** `F` has to contain the points of `H` and the points one unit of time later. -/
theorem blockLaw_saves_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ e ∈ H, e ∈ F ∧ (e.1, e.2 + 1) ∈ F)
    (hP : 0 ≤ P) (h : RareSaving a b τ F r P) :
    blockLaw.real {ω | ∃ q : Piece, q.Saves a b τ H r ω} ≤ (F.card : ℝ) ^ 2 * P := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : (ℤ × ℕ) × (ℤ × ℕ) → Set Blocks, B = fun e ↦
      {ω | price a b univ ω e.1.2 (e.2.2 - e.1.2) e.1.1 e.2.1 <
        τ (e.2.2 - e.1.2) (e.2.1 - e.1.1) - r} := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ((ℤ × ℕ) × (ℤ × ℕ)), S =
      (F ×ˢ F).filter fun e ↦ e.1.2 ≤ e.2.2 := ⟨_, rfl⟩
  have h1 : {ω | ∃ q : Piece, q.Saves a b τ H r ω} ⊆ ⋃ e ∈ S, B e := by
    rintro ω ⟨q, k₁, k₂, ⟨hx, hy, hk, hq⟩, hlt⟩
    have h2 := (hq a b ha hb ω).trans_lt hlt
    rcases Nat.lt_or_ge k₁ k₂ with h3 | h3
    · have h4 : ((q.x, k₁ + 1), (q.y, k₂)) ∈ S := by
        rw [hS]
        exact Finset.mem_filter.2
          ⟨Finset.mk_mem_product (hF _ hx).2 (hF _ hy).1, Nat.succ_le_of_lt h3⟩
      refine mem_iUnion₂.2 ⟨_, h4, ?_⟩
      rw [hB]
      exact h2
    · have h5 : k₂ = k₁ := le_antisymm h3 hk
      have h6 : k₂ - (k₁ + 1) = k₁ + 1 - (k₁ + 1) := by omega
      have h7 : (q.y, k₁ + 1) ∈ F := by
        rw [← h5]
        exact (hF _ hy).2
      have h4 : ((q.x, k₁ + 1), (q.y, k₁ + 1)) ∈ S := by
        rw [hS]
        exact Finset.mem_filter.2 ⟨Finset.mk_mem_product (hF _ hx).2 h7, le_rfl⟩
      rw [h6] at h2
      refine mem_iUnion₂.2 ⟨_, h4, ?_⟩
      rw [hB]
      exact h2
  have h2 : ∀ e ∈ S, blockLaw.real (B e) ≤ P := by
    intro e he
    rw [hS] at he
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
    obtain ⟨h5, h6⟩ := Finset.mem_product.1 h3
    rw [hB]
    exact h e.1 h5 e.2 h6 h4
  have h3 : (S.card : ℝ) ≤ (F.card : ℝ) ^ 2 := by
    have h4 : S.card ≤ F.card ^ 2 := by
      rw [hS, sq, ← Finset.card_product]
      exact Finset.card_filter_le _ _
    exact_mod_cast h4
  refine (measureReal_mono h1 (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h3 hP

/-- **Two pieces** that are never at the same place at the same moment. -/
theorem blockLaw_two_saves_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ e ∈ H, e ∈ F ∧ (e.1, e.2 + 1) ∈ F) (hP : 0 ≤ P) (h : RareSaving a b τ F r P) :
    blockLaw.real {ω | ∃ q q' : Piece, q.Apart q' ∧ q.Saves a b τ H r ω ∧ q'.Saves a b τ H r ω} ≤
      ((F.card : ℝ) ^ 2 * P) ^ 2 := by
  have hlow : ∀ q : Piece, IsLowerSet {t : ℝ | ∃ k₁ k₂ : ℕ, q.Spans H k₁ k₂ ∧
      t < τ (k₂ - (k₁ + 1)) (q.y - q.x) - r} := by
    rintro q s t hts ⟨k₁, k₂, h1, h2⟩
    exact ⟨k₁, k₂, h1, hts.trans_lt h2⟩
  have h1 : blockLaw {ω | ∃ q q' : Piece, q.Apart q' ∧ q.Saves a b τ H r ω ∧
      q'.Saves a b τ H r ω} ≤ blockLaw {ω | ∃ q : Piece, q.Saves a b τ H r ω} *
        blockLaw {ω | ∃ q : Piece, q.Saves a b τ H r ω} := blockLaw_piece_apart a b hlow hlow
  have h2 := blockLaw_saves_le ha hb hF hP h
  have h3 : blockLaw.real {ω | ∃ q q' : Piece, q.Apart q' ∧ q.Saves a b τ H r ω ∧
      q'.Saves a b τ H r ω} ≤ blockLaw.real {ω | ∃ q : Piece, q.Saves a b τ H r ω} *
        blockLaw.real {ω | ∃ q : Piece, q.Saves a b τ H r ω} := by
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) h1
    rw [ENNReal.toReal_mul] at h4
    exact h4
  rw [sq (((F.card : ℝ) ^ 2) * P)]
  exact h3.trans (mul_le_mul h2 h2 measureReal_nonneg (mul_nonneg (sq_nonneg _) hP))

/-- **Two pieces that save `r`, or one that saves `r'`.** -/
theorem blockLaw_two_or_large_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ e ∈ H, e ∈ F ∧ (e.1, e.2 + 1) ∈ F) (hP : 0 ≤ P) (h : RareSaving a b τ F r P)
    (hP' : 0 ≤ P') (h' : RareSaving a b τ F r' P') :
    blockLaw.real {ω | (∃ q q' : Piece, q.Apart q' ∧ q.Saves a b τ H r ω ∧
      q'.Saves a b τ H r ω) ∨ ∃ q : Piece, q.Saves a b τ H r' ω} ≤
        ((F.card : ℝ) ^ 2 * P) ^ 2 + (F.card : ℝ) ^ 2 * P' := by
  rw [setOf_or]
  exact (measureReal_union_le _ _).trans
    (add_le_add (blockLaw_two_saves_le ha hb hF hP h) (blockLaw_saves_le ha hb hF hP' h'))

/-! ### A power against an exponential function -/

theorem exists_mul_pow_le_exp (C : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, h₀ ≤ h → C * h ^ k ≤ Real.exp (c * h) := by
  have hf : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hck : 0 < c ^ (k + 1) := pow_pos hc _
  refine ⟨|C| * (k + 1).factorial / c ^ (k + 1) + 1, by positivity, fun h hh ↦ ?_⟩
  have h1 : |C| * (k + 1).factorial / c ^ (k + 1) ≤ h := by linarith
  have h2 : 0 ≤ h := le_trans (by positivity) h1
  have h3 := Real.pow_div_factorial_le_exp (c * h) (mul_nonneg hc.le h2) (k + 1)
  refine le_trans ?_ h3
  rw [le_div_iff₀ hf]
  have h4 : |C| * (k + 1).factorial ≤ h * c ^ (k + 1) := (div_le_iff₀ hck).1 h1
  have h5 : 0 ≤ h ^ k := pow_nonneg h2 k
  calc C * h ^ k * (k + 1).factorial ≤ |C| * h ^ k * (k + 1).factorial := by
        gcongr
        exact le_abs_self C
    _ = |C| * (k + 1).factorial * h ^ k := by ring
    _ ≤ h * c ^ (k + 1) * h ^ k := mul_le_mul_of_nonneg_right h4 h5
    _ = (c * h) ^ (k + 1) := by ring

/-- If the number of points grows at most like `h ^ 2`, two pieces with the exponent `9 / 10` each,
or one with the exponent `19 / 10`, have together at least the exponent `17 / 10`. -/
theorem exists_two_exponents {C β : ℝ} (hβ : 0 < β) : ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, h₀ ≤ h → ∀ N : ℝ, 0 ≤ N → N ≤ C * h ^ 2 →
      (N ^ 2 * Real.exp (-(9 / 10 * (β * h)))) ^ 2 + N ^ 2 * Real.exp (-(19 / 10 * (β * h))) ≤
        Real.exp (-(17 / 10 * (β * h))) := by
  obtain ⟨h₀, h1, h2⟩ := exists_mul_pow_le_exp (C ^ 4 + C ^ 2) (c := β / 10) (by positivity) 8
  refine ⟨max h₀ 1, lt_max_of_lt_left h1, fun h hh N hN hN' ↦ ?_⟩
  have h3 : 1 ≤ h := (le_max_right _ _).trans hh
  have h4 := h2 h ((le_max_left _ _).trans hh)
  have h5 : N ^ 2 ≤ C ^ 2 * h ^ 4 := (pow_le_pow_left₀ hN hN' 2).trans_eq (by ring)
  have h6 : N ^ 4 ≤ C ^ 4 * h ^ 8 := (pow_le_pow_left₀ hN hN' 4).trans_eq (by ring)
  have h7 : h ^ 4 ≤ h ^ 8 := pow_le_pow_right₀ h3 (by norm_num)
  have h8 : N ^ 4 + N ^ 2 ≤ Real.exp (β / 10 * h) := by
    have h9 := mul_le_mul_of_nonneg_left h7 (sq_nonneg C)
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(18 / 10 * (β * h))) := ⟨_, rfl⟩
  have e1 : Real.exp (-(9 / 10 * (β * h))) ^ 2 = E := by
    rw [hE, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(19 / 10 * (β * h))) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    have h9 : 0 ≤ β * h := mul_nonneg hβ.le (zero_le_one.trans h3)
    linarith
  have e3 : Real.exp (β / 10 * h) * E = Real.exp (-(17 / 10 * (β * h))) := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  calc (N ^ 2 * Real.exp (-(9 / 10 * (β * h)))) ^ 2 + N ^ 2 * Real.exp (-(19 / 10 * (β * h)))
      = N ^ 4 * Real.exp (-(9 / 10 * (β * h))) ^ 2 +
        N ^ 2 * Real.exp (-(19 / 10 * (β * h))) := by ring
    _ ≤ N ^ 4 * E + N ^ 2 * E := by
        rw [e1]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 (sq_nonneg N))
    _ = (N ^ 4 + N ^ 2) * E := by ring
    _ ≤ Real.exp (β / 10 * h) * E := mul_le_mul_of_nonneg_right h8 hE0
    _ = Real.exp (-(17 / 10 * (β * h))) := e3

end KExclusionFlux.KExclusion.Price
