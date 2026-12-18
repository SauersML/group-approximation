/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Place
public import KExclusionFlux.KExclusion.Apart.Recount

set_option autoImplicit false

/-!
# The probability that the meeting place is untypical, with fixed numbers

All lengths and times are given numbers here.  `blockLaw_cross_untypical_le` bounds the probability
that the two families cross near a place with an untypical box, at some time before `T`, by the
number of contacts.  `blockLaw_not_typical_meeting_le` adds up everything that can go wrong in
`exists_typical_meeting`.  The numbers are chosen in the next file.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ}

/-- The two families cross near a place with an untypical box, for all handicaps in an interval of
the length one, at the time `k`. -/
def CrossUntypical (K p Q δ C₀ : ℝ) (l N k t w S : ℕ) (M : ℝ) : Set Blocks :=
  {ω | ∃ z, ω ∈ Untypical K p Q δ C₀ k t w M z ∧ ∃ c₀ : ℝ, ∀ c, c₀ < c → c ≤ c₀ + 1 →
    ∃ β, z - β ∈ Finset.Icc (-(S : ℤ)) S ∧
      Crosses K p ω l c k (2 * t + 1) (N - (k + (2 * t + 1))) (M + 1) β z}

/-- **Untypical boxes at a crossing are counted by contacts.** -/
theorem blockLaw_cross_untypical_le (hp : 0 < p) (hpK : p < K) {l N T t w S : ℕ}
    {Q δ C₀ M M' e D : ℝ} (hTN : T + (2 * t + 1) ≤ N) (hQt : C₀ * Q ≤ t)
    (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t)) (hM : 0 ≤ M) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hbad : ∀ (z : ℤ) (s : ℕ), blockLaw.real {ω | ¬ TypicalNear K p ω Q δ C₀ z s} ≤ e)
    (hG : ∀ (k : ℕ) (z : ℤ), 1 / 2 ≤ blockLaw.real {ω | heard ω z k (2 * t + 1) ≤ M'})
    (hfew : ∑ k ∈ Finset.range T, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N (M + 1 + M + M') k} ≤
      ENNReal.ofReal D)
    (hX : ∀ᵐ ω ∂blockLaw, Exchange (K - p) p ω) :
    blockLaw.real (⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M) ≤
      (2 * S + 1) * (2 * e) * D := by
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have h1 : ∀ k ∈ Finset.range T, blockLaw (CrossUntypical K p Q δ C₀ l N k t w S M) ≤
      ((2 * S + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal e) *
        ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N (M + 1 + M + M') k} := by
    intro k hk
    have g1 : k < T := Finset.mem_range.1 hk
    have g2 : (Finset.Icc (-(S : ℤ)) S).card = 2 * S + 1 := by
      rw [Int.card_Icc]
      omega
    have g3 : k + (2 * t + 1 + (N - (k + (2 * t + 1)))) = N := by omega
    have g4 : ∀ z, blockLaw (Untypical K p Q δ C₀ k t w M z) ≤ ENNReal.ofReal e := by
      intro z
      refine (measure_mono (untypical_subset hp hpK hQt hw)).trans ?_
      rw [← ofReal_measureReal (measure_ne_top blockLaw _)]
      exact ENNReal.ofReal_le_ofReal (hbad z (k + t))
    have g5 : ∀ z, 2⁻¹ ≤ blockLaw {ω | heard ω z k (2 * t + 1) ≤ M'} := by
      intro z
      rw [← ofReal_measureReal (measure_ne_top blockLaw _)]
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hG k z))
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have g6 : ∀ (z : ℤ) (i : ℕ), i < 2 * t + 1 → (z, k + i) ∈ around k (2 * t + 1) w z := by
      intro z i hi
      refine mem_around ?_ (Nat.le_add_right k i) (Nat.add_lt_add_left hi k)
      rw [sub_self, abs_zero]
      exact hw0
    have g7 := blockLaw_exists_crosses_le (l := l) (m := 2 * t + 1)
      (r := N - (k + (2 * t + 1))) hp hpK hM
      (hX.mono fun ω h ↦ h.mono (Int.natCast_nonneg l) k) (V := around k (2 * t + 1) w)
      (fun z e he ↦ he.2) g6 (E := Untypical K p Q δ C₀ k t w M)
      (fun z ↦ measurableSet_untypical K p Q δ C₀ k t w M z)
      (fun z ω ω' h hω ↦ untypical_congr h hω) (fun z ω hω ↦ hω.2) ENNReal.ofReal_ne_top g4 g5
      (M + 1) (Finset.Icc (-(S : ℤ)) S)
    rw [g2, g3] at g7
    exact g7
  have hS : (0 : ℝ) ≤ 2 * S + 1 := by
    have g1 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    linarith
  have h2 : ((2 * S + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal e) * ENNReal.ofReal D =
      ENNReal.ofReal ((2 * S + 1) * (2 * e) * D) := by
    have g1 : ((2 * S + 1 : ℕ) : ℝ) = 2 * S + 1 := by norm_num
    rw [ENNReal.ofReal_mul (mul_nonneg hS (mul_nonneg zero_le_two he)), ENNReal.ofReal_mul hS,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← g1, ENNReal.ofReal_natCast]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hS (mul_nonneg zero_le_two he)) hD) ?_
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [← Finset.mul_sum, ← h2]
  exact mul_le_mul' le_rfl hfew

/-- **The meeting place is typical, up to the sum of all that can go wrong.** -/
theorem blockLaw_not_typical_meeting_le (hp : 0 < p) (hpK : p < K) {l N T t w R X X' S : ℕ}
    {Q δ C₀ M Y Y' e₁ e₂ e₃ e₄ e₅ : ℝ}
    (hX : ∀ᵐ ω ∂blockLaw, Exchange (K - p) p ω)
    (hW : ∀ᵐ ω ∂blockLaw, ∀ (m n : ℕ) (x y : ℤ), ∃ j : ℤ,
      price (K - p) p Set.univ ω m n x y = j + (K - p) * ((y : ℝ) - x))
    (ht1 : 1 ≤ t) (htR : t ≤ R) (hRN : T + R ≤ N) (htN : T + (2 * t + 1) ≤ N)
    (hQt : C₀ * Q ≤ t) (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t))
    (hY'X : Y' + l ≤ X) (hXX' : X + Y + w ≤ X') (hYS : Y ≤ S) (hYl : 2 * Y < l)
    (h1 : blockLaw.real {ω | ¬ MeetsAt K p ω l N T} ≤ e₁)
    (h2 : ∀ (k : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω k R (N - k - R) Y q} ≤ e₂)
    (h3 : ∀ (k : ℕ) (u : ℤ), blockLaw.real {ω | M ≤ heard ω u k (2 * t + 1)} ≤ e₃)
    (h4 : ∀ q : ℤ, blockLaw.real {ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' q} ≤ e₄)
    (h5 : blockLaw.real (⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M) ≤ e₅) :
    blockLaw.real {ω | ¬ ∃ s ≤ T, FirstMeetsAt K p ω l N s ∧ C₀ * Q ≤ s ∧
      ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z → TypicalNear K p ω Q δ C₀ z s} ≤
        e₁ + (T + 1) * (2 * X + 1) * e₂ + (T + 1) * (2 * X' + 1) * e₃ + 2 * e₄ + e₅ := by
  obtain ⟨B₂, hB₂⟩ : ∃ B : Set Blocks, B = ⋃ i ∈ Finset.range (T + 1) ×ˢ Finset.Icc (-(X : ℤ)) X,
      {ω | ¬ Stays K p ω i.1 R (N - i.1 - R) Y i.2} := ⟨_, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B : Set Blocks, B = ⋃ i ∈ Finset.range (T + 1) ×ˢ Finset.Icc (-(X' : ℤ)) X',
      {ω | M ≤ heard ω i.2 i.1 (2 * t + 1)} := ⟨_, rfl⟩
  have hcard : ∀ x : ℕ, (((Finset.range (T + 1) ×ˢ Finset.Icc (-(x : ℤ)) x).card : ℕ) : ℝ) =
      (T + 1) * (2 * x + 1) := by
    intro x
    have g1 : (Finset.range (T + 1) ×ˢ Finset.Icc (-(x : ℤ)) x).card = (T + 1) * (2 * x + 1) := by
      rw [Finset.card_product, Finset.card_range, Int.card_Icc]
      congr 1
      omega
    rw [g1]
    norm_num
  have b2 : blockLaw.real B₂ ≤ (T + 1) * (2 * X + 1) * e₂ := by
    rw [hB₂]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h2 i.1 i.2).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, hcard]
  have b3 : blockLaw.real B₃ ≤ (T + 1) * (2 * X' + 1) * e₃ := by
    rw [hB₃]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h3 i.1 i.2).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, hcard]
  have b0 : blockLaw.real {ω | ¬ (Exchange (K - p) p ω ∧ ∀ (m n : ℕ) (x y : ℤ), ∃ j : ℤ,
      price (K - p) p Set.univ ω m n x y = j + (K - p) * ((y : ℝ) - x))} = 0 := by
    exact (congrArg ENNReal.toReal (ae_iff.1 (hX.and hW))).trans ENNReal.toReal_zero
  have hcover : {ω | ¬ ∃ s ≤ T, FirstMeetsAt K p ω l N s ∧ C₀ * Q ≤ s ∧
      ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z → TypicalNear K p ω Q δ C₀ z s} ⊆
        {ω | ¬ (Exchange (K - p) p ω ∧ ∀ (m n : ℕ) (x y : ℤ), ∃ j : ℤ,
          price (K - p) p Set.univ ω m n x y = j + (K - p) * ((y : ℝ) - x))} ∪
        ({ω | ¬ MeetsAt K p ω l N T} ∪ (B₂ ∪ (B₃ ∪
          ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' 0} ∪ ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l} ∪
            ⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M))))) := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := hno
    have pull : ∀ {P : Blocks → Prop}, ω ∉ {ω | ¬ P ω} → P ω := fun h ↦ by_contra h
    have m0 := pull n0
    refine absurd (exists_typical_meeting hp hpK m0.1 m0.2 ht1 htR hRN htN hQt hw hY'X hXX' hYS hYl
      (pull n1) (fun k hk q hq ↦ ?_) (fun k hk u hu ↦ ?_) (pull n4) (pull n5)
      fun k hk hC ↦ ?_) hω
    · by_contra hS
      refine n2 ?_
      rw [hB₂]
      exact Set.mem_iUnion₂.2 ⟨(k, q), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_Icc.2 (abs_le.1 hq)⟩, hS⟩
    · by_contra hS
      refine n3 ?_
      rw [hB₃]
      exact Set.mem_iUnion₂.2 ⟨(k, u), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_Icc.2 (abs_le.1 hu)⟩, (not_le.1 hS).le⟩
    · exact n6 (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hC⟩)
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  rw [b0, zero_add]
  have g1 := measureReal_union_le (μ := blockLaw) {ω | ¬ MeetsAt K p ω l N T} (B₂ ∪ (B₃ ∪
    ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' 0} ∪ ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l} ∪
      ⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M))))
  have g2 := measureReal_union_le (μ := blockLaw) B₂ (B₃ ∪
    ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' 0} ∪ ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l} ∪
      ⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M)))
  have g3 := measureReal_union_le (μ := blockLaw) B₃
    ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' 0} ∪ ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l} ∪
      ⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M))
  have g4 := measureReal_union_le (μ := blockLaw) {ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' 0}
    ({ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l} ∪
      ⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M)
  have g5 := measureReal_union_le (μ := blockLaw) {ω | ¬ Stays K p ω 0 T (N - 0 - T) Y' l}
    (⋃ k ∈ Finset.range T, CrossUntypical K p Q δ C₀ l N k t w S M)
  have g6 := h4 0
  have g7 := h4 l
  linarith

end KExclusionFlux.KExclusion.Price
