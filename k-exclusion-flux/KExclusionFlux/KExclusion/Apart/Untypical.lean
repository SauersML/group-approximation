/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Meeting
public import KExclusionFlux.KExclusion.Apart.Nearby
public import KExclusionFlux.KExclusion.Price.Boxes

set_option autoImplicit false

/-!
# An untypical box, seen by the clocks near it

* `TypicalPrices.typicalNear_compl_le`: the box of the radius `C₀ * Q` around a given place and time
  is untypical up to `δ * Q` with a probability of at most `C * exp (-(c * Q))`.
* `Untypical`: the clocks in a region around `z` ring at most `M` times at each place, and with the
  other clocks silent the box is untypical.  This event depends only on the clocks of the region
  (`untypical_congr`).
* `typicalNear_hush_iff`: if the clocks of the region ring at most `M` times at each place, and the
  region is wide enough, then it does not matter for the box whether the other clocks are silent.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ} {ω ω' : Blocks} {Q δ C₀ : ℝ} {z : ℤ} {s : ℕ}

/-! ### The probability of an untypical box -/

theorem exists_pow_four_le_exp {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℝ, 0 ≤ Q → (a * Q + b) ^ 4 ≤ C * Real.exp (c * Q) := by
  obtain ⟨η, hη⟩ : ∃ η, η = c / a := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos hc ha
  have hηa : η * a = c := by
    rw [hη]
    exact div_mul_cancel₀ c ha.ne'
  have h4 : (0 : ℝ) < (Nat.factorial 4 : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos 4)
  refine ⟨(Nat.factorial 4 : ℝ) / η ^ 4 * Real.exp (η * b),
    mul_nonneg (div_nonneg h4.le (pow_nonneg hη0.le 4)) (Real.exp_pos _).le, fun Q hQ ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (η * (a * Q + b))
    (mul_nonneg hη0.le (add_nonneg (mul_nonneg ha.le hQ) hb)) 4
  have h2 : η * (a * Q + b) = c * Q + η * b := by
    rw [← hηa]
    ring
  rw [div_le_iff₀ h4] at h1
  have h3 : (a * Q + b) ^ 4 ≤ Real.exp (c * Q + η * b) * (Nat.factorial 4 : ℝ) / η ^ 4 := by
    rw [le_div_iff₀ (pow_pos hη0 4), ← h2]
    refine le_trans (le_of_eq ?_) h1
    ring
  refine h3.trans (le_of_eq ?_)
  rw [Real.exp_add]
  ring

/-- **A given box is untypical with an exponentially small probability.** -/
theorem TypicalPrices.typicalNear_compl_le (H : TypicalPrices K p) (hf : Shape (speed K) K)
    (hp : p ∈ Set.Icc 0 K) (hδ : 0 < δ) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ (z : ℤ) (s : ℕ),
      blockLaw.real {ω | ¬ TypicalNear K p ω Q δ C₀ z s} ≤ C * Real.exp (-(c * Q)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := H.dev_le hf hp hδ (C₀ := 2 * C₀) (mul_pos two_pos hC₀)
  obtain ⟨g, hg, h2⟩ := exists_heard_tail
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min c₁ δ := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]
    exact lt_min hc₁ hδ
  obtain ⟨C₃, hC₃, h3⟩ := exists_pow_four_le_exp (mul_pos two_pos hC₀) zero_le_three (half_pos hc₂0)
  have hD : 0 ≤ C₁ + Real.exp g := add_nonneg hC₁ (Real.exp_pos g).le
  refine ⟨c₂ / 2, C₃ * (C₁ + Real.exp g), half_pos hc₂0, mul_nonneg hC₃ hD, fun Q hQ z s ↦ ?_⟩
  have hCQ : 0 ≤ C₀ * Q := mul_nonneg hC₀.le hQ
  obtain ⟨t, ht⟩ : ∃ t, t = ⌈C₀ * Q⌉₊ := ⟨_, rfl⟩
  have ht1 : C₀ * Q ≤ t := by
    rw [ht]
    exact Nat.le_ceil _
  have ht2 : (t : ℝ) < C₀ * Q + 1 := by
    rw [ht]
    exact Nat.ceil_lt_add_one hCQ
  obtain ⟨T, hT⟩ : ∃ T, T = Finset.Icc (s - t) (s + t) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Finset.Icc (z - t) (z + t) := ⟨_, rfl⟩
  have hTc : T.card ≤ 2 * t + 1 := by
    rw [hT, Nat.card_Icc]
    omega
  have hUc : U.card ≤ 2 * t + 1 := by
    rw [hU, Int.card_Icc]
    omega
  have hTm : ∀ m : ℕ, (s : ℝ) - C₀ * Q ≤ m → (m : ℝ) ≤ s + C₀ * Q → m ∈ T := by
    intro m g1 g2
    have g3 : (s : ℝ) ≤ ((m + t : ℕ) : ℝ) := by
      push_cast
      linarith
    have g4 : (m : ℝ) ≤ ((s + t : ℕ) : ℝ) := by
      push_cast
      linarith
    have g5 : s ≤ m + t := Nat.cast_le.1 g3
    have g6 : m ≤ s + t := Nat.cast_le.1 g4
    rw [hT, Finset.mem_Icc]
    omega
  have hUm : ∀ u : ℤ, |(u : ℝ) - z| ≤ C₀ * Q → u ∈ U := by
    intro u g1
    obtain ⟨g2, g3⟩ := abs_le.1 (g1.trans ht1)
    have g4 : (z : ℝ) ≤ ((u + t : ℤ) : ℝ) := by
      push_cast
      linarith
    have g5 : (u : ℝ) ≤ ((z + t : ℤ) : ℝ) := by
      push_cast
      linarith
    have g6 : z ≤ u + t := Int.cast_le.1 g4
    have g7 : u ≤ z + t := Int.cast_le.1 g5
    rw [hU, Finset.mem_Icc]
    omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ × ℤ × ℤ → Set Blocks, ∀ i ω, ω ∈ F i ↔
      (1 ≤ i.2.1 ∧ (i.2.1 : ℝ) ≤ 2 * C₀ * Q ∧ |(i.2.2.2 : ℝ) - i.2.2.1| ≤ 2 * C₀ * Q) ∧
        δ * Q < |price (K - p) p Set.univ ω i.1 i.2.1 i.2.2.1 i.2.2.2 -
          i.2.1 * (speed K p + gap (speed K) K p (((i.2.2.2 : ℝ) - i.2.2.1) / i.2.1))| :=
    ⟨fun i ↦ {ω | (1 ≤ i.2.1 ∧ (i.2.1 : ℝ) ≤ 2 * C₀ * Q ∧
        |(i.2.2.2 : ℝ) - i.2.2.1| ≤ 2 * C₀ * Q) ∧
          δ * Q < |price (K - p) p Set.univ ω i.1 i.2.1 i.2.2.1 i.2.2.2 -
            i.2.1 * (speed K p + gap (speed K) K p (((i.2.2.2 : ℝ) - i.2.2.1) / i.2.1))|},
      fun _ _ ↦ Iff.rfl⟩
  have hcover : {ω | ¬ TypicalNear K p ω Q δ C₀ z s} ⊆
      (⋃ i ∈ T ×ˢ Finset.range (2 * t + 1) ×ˢ U ×ˢ U, F i) ∪
        ⋃ i ∈ T ×ˢ U, {ω | δ * Q ≤ heard ω i.2 i.1 1} := by
    intro ω hω
    by_contra hno
    have hω' : ¬ TypicalNear K p ω Q δ C₀ z s := hω
    refine hω' ⟨fun m n u v hn g1 g2 g3 g4 ↦ ?_, fun k u g1 g2 g3 ↦ ?_⟩
    · by_contra g5
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have g6 : (n : ℝ) ≤ 2 * C₀ * Q := by linarith
      have g7 : (n : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by
        push_cast
        linarith
      have g8 : n ≤ 2 * t := Nat.cast_le.1 g7
      have g9 : |(v : ℝ) - u| ≤ 2 * C₀ * Q := by
        have e1 := abs_sub_le (v : ℝ) z u
        rw [abs_sub_comm (z : ℝ) u] at e1
        linarith
      have g10 : (m, n, u, v) ∈ T ×ˢ Finset.range (2 * t + 1) ×ˢ U ×ˢ U :=
        Finset.mem_product.2 ⟨hTm m g1 (by linarith), Finset.mem_product.2
          ⟨Finset.mem_range.2 (show n < 2 * t + 1 by omega),
            Finset.mem_product.2 ⟨hUm u g3, hUm v g4⟩⟩⟩
      exact hno (Or.inl (Set.mem_iUnion₂.2
        ⟨(m, n, u, v), g10, (hF (m, n, u, v) ω).2 ⟨⟨hn, g6, g9⟩, not_le.1 g5⟩⟩))
    · by_contra g5
      have g6 : heard ω u k 1 = ((ω (u, k)).1 : ℝ) := by
        unfold heard
        rw [Finset.sum_range_one, Nat.add_zero]
      have g7 : δ * Q ≤ heard ω u k 1 := by
        rw [g6]
        exact (not_le.1 g5).le
      exact hno (Or.inr (Set.mem_iUnion₂.2
        ⟨(k, u), Finset.mem_product.2 ⟨hTm k g1 g2, hUm u g3⟩, g7⟩))
  have hE : ∀ x, c₂ ≤ x → Real.exp (-(x * Q)) ≤ Real.exp (-(c₂ * Q)) := fun x hx ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx hQ))
  have hEpos := Real.exp_pos (-(c₂ * Q))
  have hF1 : ∀ i, blockLaw.real (F i) ≤ C₁ * Real.exp (-(c₂ * Q)) := by
    intro i
    by_cases hi : 1 ≤ i.2.1 ∧ (i.2.1 : ℝ) ≤ 2 * C₀ * Q ∧ |(i.2.2.2 : ℝ) - i.2.2.1| ≤ 2 * C₀ * Q
    · refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
        ((h1 Q hQ i.1 i.2.1 i.2.2.1 i.2.2.2 hi.1 hi.2.1 hi.2.2).trans
          (mul_le_mul_of_nonneg_left (hE c₁ (hc₂.le.trans (min_le_left _ _))) hC₁))
      exact ((hF i ω).1 hω).2
    · have g1 : F i = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hi ((hF i ω).1 hω).1
      rw [g1, measureReal_empty]
      exact mul_nonneg hC₁ hEpos.le
  have hF2 : ∀ i : ℕ × ℤ, blockLaw.real {ω | δ * Q ≤ heard ω i.2 i.1 1} ≤
      Real.exp g * Real.exp (-(c₂ * Q)) := by
    intro i
    refine (h2 i.2 i.1 1 (δ * Q)).trans ?_
    rw [Nat.cast_one, mul_one, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hE δ (hc₂.le.trans (min_le_right _ _))) (Real.exp_pos g).le
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hI1 : (((T ×ˢ Finset.range (2 * t + 1) ×ˢ U ×ˢ U).card : ℕ) : ℝ) ≤ (2 * t + 1) ^ 4 := by
    have g1 : (T ×ˢ Finset.range (2 * t + 1) ×ˢ U ×ˢ U).card ≤ (2 * t + 1) ^ 4 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range]
      calc T.card * ((2 * t + 1) * (U.card * U.card)) ≤
            (2 * t + 1) * ((2 * t + 1) * ((2 * t + 1) * (2 * t + 1))) :=
              Nat.mul_le_mul hTc (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hUc hUc))
        _ = (2 * t + 1) ^ 4 := by ring
    exact_mod_cast g1
  have hI2 : (((T ×ˢ U).card : ℕ) : ℝ) ≤ (2 * t + 1) ^ 4 := by
    have g1 : (T ×ˢ U).card ≤ (2 * t + 1) ^ 4 := by
      rw [Finset.card_product]
      calc T.card * U.card ≤ (2 * t + 1) * (2 * t + 1) := Nat.mul_le_mul hTc hUc
        _ = (2 * t + 1) ^ 2 := by ring
        _ ≤ (2 * t + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    exact_mod_cast g1
  have hsum1 : blockLaw.real (⋃ i ∈ T ×ˢ Finset.range (2 * t + 1) ×ˢ U ×ˢ U, F i) ≤
      (2 * t + 1) ^ 4 * (C₁ * Real.exp (-(c₂ * Q))) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hF1 i).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI1 (mul_nonneg hC₁ hEpos.le)
  have hsum2 : blockLaw.real (⋃ i ∈ T ×ˢ U, {ω | δ * Q ≤ heard ω i.2 i.1 1}) ≤
      (2 * t + 1) ^ 4 * (Real.exp g * Real.exp (-(c₂ * Q))) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hF2 i).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI2 (mul_nonneg (Real.exp_pos g).le hEpos.le)
  have hpoly : ((2 : ℝ) * t + 1) ^ 4 ≤ C₃ * Real.exp (c₂ / 2 * Q) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) 4).trans (h3 Q hQ)
  have hexp : Real.exp (c₂ / 2 * Q) * Real.exp (-(c₂ * Q)) = Real.exp (-(c₂ / 2 * Q)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  calc blockLaw.real {ω | ¬ TypicalNear K p ω Q δ C₀ z s} ≤
        (2 * t + 1) ^ 4 * (C₁ * Real.exp (-(c₂ * Q))) +
          (2 * t + 1) ^ 4 * (Real.exp g * Real.exp (-(c₂ * Q))) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans (add_le_add hsum1 hsum2))
    _ = (2 * t + 1) ^ 4 * ((C₁ + Real.exp g) * Real.exp (-(c₂ * Q))) := by ring
    _ ≤ C₃ * Real.exp (c₂ / 2 * Q) * ((C₁ + Real.exp g) * Real.exp (-(c₂ * Q))) :=
        mul_le_mul_of_nonneg_right hpoly (mul_nonneg hD hEpos.le)
    _ = C₃ * (C₁ + Real.exp g) * (Real.exp (c₂ / 2 * Q) * Real.exp (-(c₂ * Q))) := by ring
    _ = C₃ * (C₁ + Real.exp g) * Real.exp (-(c₂ / 2 * Q)) := by rw [hexp]

/-! ### The box, seen by the clocks near it -/

theorem TypicalNear.congr
    (h : ∀ (m n : ℕ) (u v : ℤ), (s : ℝ) - C₀ * Q ≤ m → (m : ℝ) + n ≤ s + C₀ * Q →
      |(u : ℝ) - z| ≤ C₀ * Q → |(v : ℝ) - z| ≤ C₀ * Q →
        price (K - p) p Set.univ ω m n u v = price (K - p) p Set.univ ω' m n u v)
    (h' : ∀ (k : ℕ) (u : ℤ), (s : ℝ) - C₀ * Q ≤ k → (k : ℝ) ≤ s + C₀ * Q →
      |(u : ℝ) - z| ≤ C₀ * Q → ω (u, k) = ω' (u, k))
    (H : TypicalNear K p ω Q δ C₀ z s) : TypicalNear K p ω' Q δ C₀ z s := by
  refine ⟨fun m n u v hn h1 h2 h3 h4 ↦ ?_, fun k u h1 h2 h3 ↦ ?_⟩
  · rw [← h m n u v h1 h2 h3 h4]
    exact H.1 m n u v hn h1 h2 h3 h4
  · rw [← h' k u h1 h2 h3]
    exact H.2 k u h1 h2 h3

/-- The clocks at a distance of at most `w` from `z`, between the times `k` and `k + m`. -/
def around (k m w : ℕ) (z : ℤ) : Set (ℤ × ℕ) :=
  {e | |e.1 - z| ≤ (w : ℤ) ∧ k ≤ e.2 ∧ e.2 < k + m}

theorem mem_around {k m w j : ℕ} {u z : ℤ} (h : |(u : ℝ) - z| ≤ w) (h1 : k ≤ j) (h2 : j < k + m) :
    (u, j) ∈ around k m w z := by
  have h3 : |u - z| ≤ (w : ℤ) := by exact_mod_cast h
  exact ⟨h3, h1, h2⟩

variable {k t w : ℕ} {M : ℝ}

/-- **The box does not feel the clocks far away.** -/
theorem typicalNear_hush_iff (hp : 0 < p) (hpK : p < K) (ht : C₀ * Q ≤ t)
    (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t))
    (hM : ∀ e ∈ around k (2 * t + 1) w z, heard ω e.1 k (2 * t + 1) ≤ M) :
    TypicalNear K p ω Q δ C₀ z (k + t) ↔
      TypicalNear K p (hush (around k (2 * t + 1) w z) ω) Q δ C₀ z (k + t) := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  have hK : 0 ≤ K := (hp.trans hpK).le
  have hd : 0 < min (K - p) p := lt_min (sub_pos.2 hpK) hp
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hKt : 0 ≤ K * t := mul_nonneg hK (Nat.cast_nonneg t)
  have hM0 : 0 ≤ M := by
    have h1 : (z, k) ∈ around k (2 * t + 1) w z :=
      mem_around (by rw [sub_self, abs_zero]; exact hw0) le_rfl (by omega)
    exact (heard_nonneg ω z k (2 * t + 1)).trans (hM (z, k) h1)
  have htw : (t : ℝ) ≤ w := by
    by_contra h1
    have h2 := mul_nonneg hd.le (sub_nonneg.2 (not_le.1 h1).le)
    linarith
  have hread : ∀ (j : ℕ) (u : ℤ), ((k + t : ℕ) : ℝ) - C₀ * Q ≤ j →
      (j : ℝ) ≤ ((k + t : ℕ) : ℝ) + C₀ * Q → |(u : ℝ) - z| ≤ C₀ * Q →
        ω (u, j) = hush (around k (2 * t + 1) w z) ω (u, j) := by
    intro j u h1 h2 h3
    push_cast at h1 h2
    have h4 : (k : ℝ) ≤ j := by linarith
    have h5 : (j : ℝ) ≤ ((k + 2 * t : ℕ) : ℝ) := by
      push_cast
      linarith
    have h6 : k ≤ j := Nat.cast_le.1 h4
    have h7 : j ≤ k + 2 * t := Nat.cast_le.1 h5
    exact (hush_of_mem (mem_around (by linarith) h6 (by omega)) ω).symm
  have hprice : ∀ (m n : ℕ) (u v : ℤ), ((k + t : ℕ) : ℝ) - C₀ * Q ≤ m →
      (m : ℝ) + n ≤ ((k + t : ℕ) : ℝ) + C₀ * Q → |(u : ℝ) - z| ≤ C₀ * Q →
        |(v : ℝ) - z| ≤ C₀ * Q → price (K - p) p Set.univ ω m n u v =
          price (K - p) p Set.univ (hush (around k (2 * t + 1) w z) ω) m n u v := by
    intro m n u v h1 h2 h3 h4
    push_cast at h1 h2
    have h5 : (k : ℝ) ≤ m := by linarith
    have h6 : ((m + n : ℕ) : ℝ) ≤ ((k + 2 * t : ℕ) : ℝ) := by
      push_cast
      linarith
    have h7 : k ≤ m := Nat.cast_le.1 h5
    have h8 : m + n ≤ k + 2 * t := Nat.cast_le.1 h6
    refine price_congr_near (l := M + 2 * K * t + 1) ha hp.le (fun e g1 g2 g3 ↦ ?_) ?_
    · have g4 := (min_mul_le_toll (K - p) p u e.1).trans_lt (g3.trans_le hw)
      have g5 : |(e.1 : ℝ) - u| < w - t := lt_of_mul_lt_mul_left g4 hd.le
      have g6 := abs_sub_le (e.1 : ℝ) u z
      exact (hush_of_mem (mem_around (u := e.1) (j := e.2) (by linarith) (h7.trans g1)
        (by omega)) ω).symm
    · have g1 : heard ω u m n ≤ heard ω u k (2 * t + 1) := heard_mono ω u h7 (by omega)
      have g2 : heard ω u k (2 * t + 1) ≤ M :=
        hM (u, k) (mem_around (by linarith) le_rfl (by omega))
      have g3 := toll_le_sum_mul_abs hp.le hpK.le u v
      have g4 : |(v : ℝ) - u| ≤ 2 * t := by
        have e1 := abs_sub_le (v : ℝ) z u
        rw [abs_sub_comm (z : ℝ) u] at e1
        linarith
      have g5 := mul_le_mul_of_nonneg_left g4 hK
      linarith
  exact ⟨TypicalNear.congr hprice hread, TypicalNear.congr
    (fun m n u v h1 h2 h3 h4 ↦ (hprice m n u v h1 h2 h3 h4).symm)
    fun j u h1 h2 h3 ↦ (hread j u h1 h2 h3).symm⟩

/-- The clocks in the region around `z` ring at most `M` times at each place, and with the other
clocks silent the box around the place `z` and the time `k + t` is untypical. -/
def Untypical (K p Q δ C₀ : ℝ) (k t w : ℕ) (M : ℝ) (z : ℤ) : Set Blocks :=
  {ω | ¬ TypicalNear K p (hush (around k (2 * t + 1) w z) ω) Q δ C₀ z (k + t) ∧
    ∀ e ∈ around k (2 * t + 1) w z, heard ω e.1 k (2 * t + 1) ≤ M}

theorem mem_untypical (hp : 0 < p) (hpK : p < K) (ht : C₀ * Q ≤ t)
    (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t))
    (hM : ∀ e ∈ around k (2 * t + 1) w z, heard ω e.1 k (2 * t + 1) ≤ M)
    (h : ¬ TypicalNear K p ω Q δ C₀ z (k + t)) : ω ∈ Untypical K p Q δ C₀ k t w M z :=
  ⟨fun h1 ↦ h ((typicalNear_hush_iff hp hpK ht hw hM).2 h1), hM⟩

theorem untypical_subset (hp : 0 < p) (hpK : p < K) (ht : C₀ * Q ≤ t)
    (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t)) :
    Untypical K p Q δ C₀ k t w M z ⊆ {ω | ¬ TypicalNear K p ω Q δ C₀ z (k + t)} :=
  fun _ h h1 ↦ h.1 ((typicalNear_hush_iff hp hpK ht hw h.2).1 h1)

/-- The event depends only on the clocks of the region. -/
theorem untypical_congr (h : ∀ e ∈ around k (2 * t + 1) w z, ω e = ω' e)
    (hω : ω ∈ Untypical K p Q δ C₀ k t w M z) : ω' ∈ Untypical K p Q δ C₀ k t w M z := by
  have h1 : hush (around k (2 * t + 1) w z) ω = hush (around k (2 * t + 1) w z) ω' := by
    funext e
    by_cases he : e ∈ around k (2 * t + 1) w z
    · rw [hush_of_mem he, hush_of_mem he, h e he]
    · rw [hush_of_notMem he, hush_of_notMem he]
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [← h1]
    exact hω.1
  · have h2 : heard ω' e.1 k (2 * t + 1) = heard ω e.1 k (2 * t + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have h3 := Finset.mem_range.1 hi
        rw [h (e.1, k + i) ⟨he.1, Nat.le_add_right k i, Nat.add_lt_add_left h3 k⟩]
    exact h2.trans_le (hω.2 e he)

theorem measurableSet_typicalNear (K p Q δ C₀ : ℝ) (z : ℤ) (s : ℕ) :
    MeasurableSet {ω | TypicalNear K p ω Q δ C₀ z s} := by
  have h1 : MeasurableSet {ω : Blocks | ∀ (m n : ℕ) (u v : ℤ), 1 ≤ n → (s : ℝ) - C₀ * Q ≤ m →
      (m : ℝ) + n ≤ s + C₀ * Q → |(u : ℝ) - z| ≤ C₀ * Q → |(v : ℝ) - z| ≤ C₀ * Q →
        |price (K - p) p Set.univ ω m n u v -
          n * (speed K p + gap (speed K) K p (((v : ℝ) - u) / n))| ≤ δ * Q} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun u ↦
      MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_norm.comp
      ((measurable_price _ _ _ _ _ _ _).sub measurable_const)) measurable_const
  have h2 : MeasurableSet {ω : Blocks | ∀ (k : ℕ) (u : ℤ), (s : ℝ) - C₀ * Q ≤ k →
      (k : ℝ) ≤ s + C₀ * Q → |(u : ℝ) - z| ≤ C₀ * Q → ((ω (u, k)).1 : ℝ) ≤ δ * Q} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_number_at (u, k)) measurable_const
  exact h1.inter h2

theorem measurableSet_untypical (K p Q δ C₀ : ℝ) (k t w : ℕ) (M : ℝ) (z : ℤ) :
    MeasurableSet (Untypical K p Q δ C₀ k t w M z) := by
  have h1 : MeasurableSet {ω : Blocks | ∀ e ∈ around k (2 * t + 1) w z,
      heard ω e.1 k (2 * t + 1) ≤ M} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦ measurable_number_at (e.1, k + i))
      measurable_const
  exact ((measurable_hush (around k (2 * t + 1) w z))
    (measurableSet_typicalNear K p Q δ C₀ z (k + t)).compl).inter h1

end KExclusionFlux.KExclusion.Price
