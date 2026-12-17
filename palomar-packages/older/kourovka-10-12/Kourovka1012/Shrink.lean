/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kourovka1012.Words
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Words with few syllables

`tot F r k W` is the sum of `F` over all sections of the word `W` that lie `r` places deeper.
The main result is `shrink`: for every `ε > 0` there are `r₀` and `C` such that a word at place `0`
of length and weight at most `n` has, in all its sections at a depth `r ≥ r₀` together, at most
`ε * n + C` syllables.

The reason: let `P > 2 * H` be a prime. A syllable with at most `H` letters acts trivially at some
slope `r ≠ 1` modulo `P` (`exists_slope`). All these slopes occur between two depths `a < b`. If few
syllables were lost between `a` and `b`, then most syllables would be kept, and each kept one
with at most `H` letters would be lost at its slope. So a fixed proportion is lost (`block`).
-/

@[expose] public section

namespace Kourovka1012

open Function Equiv

/-- The sum of `F` over all sections of `W` that lie `r` places deeper. -/
noncomputable def tot (F : ∀ j, Word j → ℕ) : ℕ → ∀ k : ℕ, Word k → ℕ
  | 0, k, W => F k W
  | r + 1, k, W => ∑ d : A k, tot F r (k + 1) (W.sect d)

theorem tot_succ (F : ∀ j, Word j → ℕ) (r k : ℕ) (W : Word k) :
    tot F (r + 1) k W = ∑ d : A k, tot F r (k + 1) (W.sect d) := rfl

theorem tot_succ_deep (F : ∀ j, Word j → ℕ) (r k : ℕ) (W : Word k) :
    tot F (r + 1) k W = tot (fun j V => ∑ d : A j, F (j + 1) (V.sect d)) r k W := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [tot_succ, tot_succ]
    exact Finset.sum_congr rfl fun d _ => ih _ _

theorem tot_le {F G : ∀ j, Word j → ℕ} (r k : ℕ)
    (h : ∀ j, j = k + r → ∀ V : Word j, F j V ≤ G j V) (W : Word k) :
    tot F r k W ≤ tot G r k W := by
  induction r generalizing k with
  | zero => exact h k rfl W
  | succ r ih =>
    rw [tot_succ, tot_succ]
    exact Finset.sum_le_sum fun d _ => ih (k + 1) (fun j hj V => h j (by omega) V) _

theorem tot_add (F G : ∀ j, Word j → ℕ) (r k : ℕ) (W : Word k) :
    tot (fun j V => F j V + G j V) r k W = tot F r k W + tot G r k W := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [tot_succ, tot_succ, tot_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => ih _ _

theorem tot_mul (c : ℕ) (F : ∀ j, Word j → ℕ) (r k : ℕ) (W : Word k) :
    tot (fun j V => c * F j V) r k W = c * tot F r k W := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [tot_succ, tot_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => ih _ _

theorem tot_sum {ι : Type} (s : Finset ι) (F : ι → ∀ j, Word j → ℕ) (r k : ℕ) (W : Word k) :
    tot (fun j V => ∑ i ∈ s, F i j V) r k W = ∑ i ∈ s, tot (F i) r k W := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [tot_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => ih _ _

/-- The number of all entries that can stand in place `k + r`, after all possible entries in the
places from `k` on. -/
def width : ℕ → ℕ → ℕ
  | 0, k => Fintype.card (A k)
  | r + 1, k => Fintype.card (A k) * width r (k + 1)

theorem tot_card (r k : ℕ) (W : Word k) :
    tot (fun j _ => Fintype.card (A j)) r k W = width r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [tot_succ, Finset.sum_congr rfl fun d _ => ih (k + 1) (W.sect d), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    rfl

/-- The number of syllables of all sections at depth `r`. -/
noncomputable def lens (r : ℕ) (W : Word 0) : ℕ := tot (fun _ V => V.len) r 0 W

/-- The number of syllables of the kind `K` of all sections at depth `r`. -/
noncomputable def cnts (K : Y → Prop) (r : ℕ) (W : Word 0) : ℕ := tot (fun _ V => V.cnt K) r 0 W

theorem lens_zero (W : Word 0) : lens 0 W = W.len := rfl

theorem lens_succ_le (r : ℕ) (W : Word 0) : lens (r + 1) W ≤ lens r W := by
  unfold lens
  rw [tot_succ_deep]
  exact tot_le r 0 (fun j _ V => V.sum_len) W

theorem lens_anti (W : Word 0) : Antitone fun r => lens r W :=
  antitone_nat_of_succ_le fun r => lens_succ_le r W

theorem tot_wt (r k : ℕ) (W : Word k) : tot (fun _ V => V.wt) r k W = W.wt := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [tot_succ, Finset.sum_congr rfl fun d _ => ih (k + 1) (W.sect d)]
    exact W.sum_wt

theorem cnts_succ (K : Y → Prop) (r : ℕ) (W : Word 0) :
    cnts K r W + 2 * lens (r + 1) W ≤ cnts K (r + 1) W + 2 * lens r W := by
  unfold cnts lens
  rw [tot_succ_deep, tot_succ_deep, ← tot_mul, ← tot_mul, ← tot_add, ← tot_add]
  exact tot_le r 0 (fun j _ V => V.sum_cnt K) W

theorem cnts_le (K : Y → Prop) {a b : ℕ} (hab : a ≤ b) (W : Word 0) :
    cnts K a W + 2 * lens b W ≤ cnts K b W + 2 * lens a W := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have h := cnts_succ K b W
    omega

theorem lens_kill {r : ℕ} (hq : q (r + 1) ≠ 1) (W : Word 0) :
    lens (r + 1) W + cnts (Kill (p (r + 1)) (q (r + 1))) r W ≤ lens r W + width r 0 := by
  unfold cnts lens
  rw [tot_succ_deep, ← tot_add, ← tot_card r 0 W, ← tot_add]
  refine tot_le r 0 (fun j hj V => ?_) W
  have hjr : j = r := by omega
  subst hjr
  exact V.sum_kill hq

/-- A syllable with at most `H` letters acts trivially at some slope other than `1` modulo a
prime `P > 2 * H`. -/
theorem exists_slope {P H : ℕ} (hP : P.Prime) (hH : 2 * H < P) (y : Y) (hy : sz y ≤ H) :
    ∃ r ∈ (Finset.range P).erase 1, Kill P r y := by
  haveI := Fact.mk hP
  unfold sz at hy
  by_cases h0 : y.1 + y.2.1 = 0
  · refine ⟨0, Finset.mem_erase.2 ⟨zero_ne_one, Finset.mem_range.2 hP.pos⟩, ?_⟩
    have h1 : y.1 = 0 := by omega
    unfold Kill
    rw [h1, mul_zero]
    exact dvd_zero P
  · have hc : ((y.1 + y.2.1 : ℕ) : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (by omega)
    have hr : (((-(y.1 : ZMod P) / ((y.1 + y.2.1 : ℕ) : ZMod P)).val : ℕ) : ZMod P)
        = -(y.1 : ZMod P) / ((y.1 + y.2.1 : ℕ) : ZMod P) := ZMod.natCast_zmod_val _
    have hk : Kill P (-(y.1 : ZMod P) / ((y.1 + y.2.1 : ℕ) : ZMod P)).val y := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      have e : ∀ c x : ZMod P, c ≠ 0 → c * (x / c) = x := fun c x h => by field_simp
      rw [Nat.cast_add, Nat.cast_mul, hr, e _ _ hc, add_neg_cancel]
    refine ⟨_, Finset.mem_erase.2 ⟨fun h1 => ?_, Finset.mem_range.2 (ZMod.val_lt _)⟩, hk⟩
    rw [h1] at hk
    have h2 := Nat.le_of_dvd (by omega) hk
    omega

/-- Few syllables have more than `H` letters; the others act trivially at some slope. -/
theorem len_le_kill {P H : ℕ} (hP : P.Prime) (hH : 2 * H < P) {k : ℕ} (W : Word k) :
    (H + 1) * W.len ≤ (H + 1) * ∑ r ∈ (Finset.range P).erase 1, W.cnt (Kill P r) + W.wt := by
  classical
  induction W with
  | nil ρ => simp [Word.len]
  | snoc W y ρ ih =>
    simp only [Word.len, Word.cnt, Word.wt, Finset.sum_add_distrib]
    have h : H + 1 ≤ (H + 1) * (∑ r ∈ (Finset.range P).erase 1, if Kill P r y then 1 else 0)
        + sz y := by
      by_cases hy : sz y ≤ H
      · obtain ⟨r, hr, hk⟩ := exists_slope hP hH y hy
        have h1 : (if Kill P r y then 1 else 0)
            ≤ ∑ r ∈ (Finset.range P).erase 1, if Kill P r y then 1 else 0 :=
          Finset.single_le_sum (f := fun r => if Kill P r y then 1 else 0)
            (fun _ _ => Nat.zero_le _) hr
        rw [ite_eq_left hk] at h1
        exact (Nat.le_mul_of_pos_right _ h1).trans (Nat.le_add_right _ _)
      · omega
    rw [mul_add, mul_add]
    omega

/-- Between two suitable depths `a ≤ b` a fixed proportion of the syllables is lost, up to a
constant and to a small multiple of the weight. -/
theorem block {P H : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (hH : 2 * H < P) (a : ℕ) :
    ∃ b C : ℕ, a ≤ b ∧ ∀ W : Word 0,
      (H + 1) * lens a W + 2 * P * (H + 1) * lens b W
        ≤ 2 * P * (H + 1) * lens a W + C + W.wt := by
  choose κ hκ using fun r => exists_level hP h3 r (a + 1)
  refine ⟨(Finset.range P).sup κ + a,
    (H + 1) * ∑ r ∈ (Finset.range P).erase 1, width (κ r - 1) 0, Nat.le_add_left _ _,
    fun W => ?_⟩
  set b := (Finset.range P).sup κ + a
  have hab : lens b W ≤ lens a W := lens_anti W (Nat.le_add_left _ _)
  have h1 : ∀ r ∈ (Finset.range P).erase 1,
      cnts (Kill P r) a W ≤ 2 * (lens a W - lens b W) + width (κ r - 1) 0 := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_erase.1 hr
    obtain ⟨hk1, hk2, hk3⟩ := hκ r
    obtain ⟨s, hs⟩ : ∃ s, κ r = s + 1 := ⟨κ r - 1, by omega⟩
    have hsb : κ r ≤ b := (Finset.le_sup hr2).trans (Nat.le_add_right _ _)
    rw [hs] at hk1 hk2 hk3 hsb
    have h2 := lens_kill (r := s) (by rw [hk3]; exact hr1) W
    rw [hk2, hk3] at h2
    have h4 := cnts_le (Kill P r) (show a ≤ s by omega) W
    have h5 : lens b W ≤ lens (s + 1) W := lens_anti W hsb
    have h6 : lens (s + 1) W ≤ lens s W := lens_succ_le s W
    rw [hs, Nat.add_sub_cancel]
    omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h2
  have h3' : ((Finset.range P).erase 1).card * (2 * (lens a W - lens b W))
      ≤ P * (2 * (lens a W - lens b W)) := by
    refine Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans ?_)
    rw [Finset.card_range]
  have h4 : (H + 1) * lens a W
      ≤ (H + 1) * ∑ r ∈ (Finset.range P).erase 1, cnts (Kill P r) a W + W.wt := by
    have h5 := tot_le (F := fun _ V => (H + 1) * V.len)
      (G := fun _ V => (H + 1) * ∑ r ∈ (Finset.range P).erase 1, V.cnt (Kill P r) + V.wt) a 0
      (fun j _ V => len_le_kill hP hH V) W
    rw [tot_add, tot_mul, tot_mul, tot_sum, tot_wt] at h5
    exact h5
  have h5 := Nat.mul_le_mul_left (H + 1) (h2.trans (Nat.add_le_add_right h3' _))
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  rw [hc, Nat.add_sub_cancel_left] at h5
  rw [hc] at h4 ⊢
  nlinarith [h4, h5]

/-- Many blocks one after the other. -/
theorem blocks {P H : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (hH : 2 * H < P) (R : ℕ) :
    ∃ b C : ℕ, ∀ W : Word 0,
      R * ((H + 1) * lens b W) ≤ 2 * P * (H + 1) * W.len + C + R * W.wt := by
  have h : ∃ b C : ℕ, ∀ W : Word 0,
      R * ((H + 1) * lens b W) + 2 * P * (H + 1) * lens b W
        ≤ 2 * P * (H + 1) * W.len + C + R * W.wt := by
    induction R with
    | zero => exact ⟨0, 0, fun W => by rw [lens_zero]; omega⟩
    | succ R ih =>
      obtain ⟨b, C, h⟩ := ih
      obtain ⟨b', C', hb, h'⟩ := block hP h3 hH b
      refine ⟨b', C + C', fun W => ?_⟩
      have h1 := h W
      have h2 := h' W
      have h4 : (R + 1) * ((H + 1) * lens b' W) ≤ (R + 1) * ((H + 1) * lens b W) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lens_anti W hb))
      have h5 : (R + 1) * ((H + 1) * lens b W)
          = R * ((H + 1) * lens b W) + (H + 1) * lens b W := by ring
      have h6 : (R + 1) * W.wt = R * W.wt + W.wt := by ring
      omega
  obtain ⟨b, C, h⟩ := h
  exact ⟨b, C, fun W => (Nat.le_add_right _ _).trans (h W)⟩

/-- **Shrinking.** At a large depth the sections of a word of length and weight at most `n` have
together at most `ε * n + C` syllables. -/
theorem shrink {ε : ℝ} (hε : 0 < ε) : ∃ (r₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r, r₀ ≤ r → ∀ (W : Word 0)
    (n : ℕ), W.len ≤ n → W.wt ≤ n → (lens r W : ℝ) ≤ ε * n + C := by
  obtain ⟨H, hH⟩ := exists_nat_ge (2 / ε)
  obtain ⟨P, hP1, hP⟩ := Nat.exists_infinite_primes (2 * H + 3)
  obtain ⟨R, hR⟩ := exists_nat_ge (4 * P / ε)
  obtain ⟨b, C, hb⟩ := blocks hP (by omega) (show 2 * H < P by omega) (R + 1)
  refine ⟨b, C, Nat.cast_nonneg C, fun r hr W n hl hw => ?_⟩
  have h1 : lens r W ≤ lens b W := lens_anti W hr
  have h2 : (R + 1) * ((H + 1) * lens r W) ≤ 2 * P * (H + 1) * n + C + (R + 1) * n := by
    calc (R + 1) * ((H + 1) * lens r W)
        ≤ (R + 1) * ((H + 1) * lens b W) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ ≤ 2 * P * (H + 1) * W.len + C + (R + 1) * W.wt := hb W
      _ ≤ 2 * P * (H + 1) * n + C + (R + 1) * n :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
            (Nat.mul_le_mul_left _ hw)
  have h3 : ((R : ℝ) + 1) * (((H : ℝ) + 1) * lens r W)
      ≤ 2 * P * ((H : ℝ) + 1) * n + C + ((R : ℝ) + 1) * n := by exact_mod_cast h2
  have hH' : 2 ≤ ε * H := by rwa [div_le_iff₀' hε] at hH
  have hR' : 4 * (P : ℝ) ≤ ε * R := by rwa [div_le_iff₀' hε] at hR
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have e1 : 0 ≤ ((H : ℝ) + 1) * n * (ε * (R + 1) - 4 * P) :=
    mul_nonneg (mul_nonneg (by linarith) hn) (by linarith)
  have e2 : 0 ≤ ((R : ℝ) + 1) * n * (ε * (H + 1) - 2) :=
    mul_nonneg (mul_nonneg (by linarith) hn) (by linarith)
  have e3 : 0 ≤ (C : ℝ) * (((R : ℝ) + 1) * (H + 1) - 1) :=
    mul_nonneg hC (by nlinarith [mul_nonneg hR0 hH0])
  have hpos : (0 : ℝ) < ((R : ℝ) + 1) * ((H : ℝ) + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith [h3, e1, e2, e3]

end Kourovka1012

end
