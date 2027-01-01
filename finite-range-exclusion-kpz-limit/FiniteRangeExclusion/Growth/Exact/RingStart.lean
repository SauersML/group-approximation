/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingPoint
public import FiniteRangeExclusion.Growth.Variance.Coin

/-!
# On a fixed window the steps of a long closed path are almost independent

All closed paths of length `N` with the height `0` at the site `0` are equally likely.  Look at `n`
consecutive steps after a site `a`; `ups a n s` is the set of those that go up.

`sum_ups_close`: the mean of a function `f` of this set differs from the mean for independent fair
steps by at most a constant times `n ^ 2 / (N - n)`, if `|f| ≤ 1`.

The proof has no binomial coefficients.  Let `G` be a function of the first `n` steps.  A reflection
at a site exchanges the two steps next to it, so all steps outside the window have the same mean
together with `G` (`sum_mul_stepAt_eq`).  All steps of a closed path add up to zero, so this mean is
at most `n / (N - n)` (`abs_sum_mul_stepAt_le`).  Hence the step `n + 1` is almost independent of
the first `n`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {N : ℕ} [NeZero N] {a j y : ZMod N} {n : ℕ}

omit [NeZero N] in
/-- The set of all `i < n` for which the step after the site `a + i` goes up. -/
def ups (a : ZMod N) (n : ℕ) (s : Shape N) : Finset ℕ :=
  {i ∈ range n | stepAt (a + (i : ZMod N)) s.1 = 1}

omit [NeZero N] in
theorem stepAt_cases (s : Shape N) (j : ZMod N) : stepAt j s.1 = 1 ∨ stepAt j s.1 = -1 := by
  have h := s.2.1 j
  unfold stepAt
  omega

omit [NeZero N] in
theorem abs_stepAt (s : Shape N) (j : ZMod N) : |(stepAt j s.1 : ℝ)| = 1 := by
  rcases stepAt_cases s j with e | e
  · rw [e, Int.cast_one, abs_one]
  · rw [e, Int.cast_neg, Int.cast_one, abs_neg, abs_one]

/-- A function that does not change under the reflection at `j + 1` has the same mean with the step
after `j` and with the step after `j + 1`. -/
theorem sum_mul_stepAt_next {G : Shape N → ℝ} (hG : ∀ s, G (s.flip (j + 1)) = G s) :
    ∑ s, G s * (stepAt (j + 1) s.1 : ℝ) = ∑ s, G s * (stepAt j s.1 : ℝ) := by
  have k : ∑ s : Shape N, G (s.flip (j + 1)) * (stepAt j (s.flip (j + 1)).1 : ℝ) =
      ∑ s, G s * (stepAt j s.1 : ℝ) :=
    (surface (0 : ZMod N)).sum_flip (j + 1) fun s ↦ G s * (stepAt j s.1 : ℝ)
  rw [← k]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [hG, flip_val, stepAt_pose, s.2.1.stepAt_reflect]

omit [NeZero N] in
theorem ups_flip (h : ∀ i < n, a + (i : ZMod N) ≠ y ∧ a + (i : ZMod N) + 1 ≠ y) (s : Shape N) :
    ups a n (s.flip y) = ups a n s := by
  refine filter_congr fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := h i (mem_range.1 hi)
  rw [flip_val, stepAt_pose, stepAt_reflect_of_ne h1 h2]

/-- All steps outside the window have the same mean together with a function of the window. -/
theorem sum_mul_stepAt_eq (a : ZMod N) (g : Finset ℕ → ℝ) {m : ℕ} (hm : n ≤ m) (hN : m < N) :
    ∑ s : Shape N, g (ups a n s) * (stepAt (a + (m : ZMod N)) s.1 : ℝ) =
      ∑ s : Shape N, g (ups a n s) * (stepAt (a + (n : ZMod N)) s.1 : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have e : a + ((m + 1 : ℕ) : ZMod N) = a + (m : ZMod N) + 1 := by
      push_cast
      ring
    rw [← ih (by omega), e]
    refine sum_mul_stepAt_next (G := fun s ↦ g (ups a n s)) fun s ↦ congrArg g (ups_flip ?_ s)
    intro i hi
    constructor
    · intro k
      rw [← e] at k
      have k1 := natCast_inj_of_lt (by omega) hN (add_left_cancel k)
      omega
    · intro k
      have k1 := natCast_inj_of_lt (by omega) (by omega) (add_left_cancel (add_right_cancel k))
      omega

theorem sum_around (a : ZMod N) (F : ZMod N → ℝ) :
    ∑ j, F j = ∑ m ∈ range N, F (a + (m : ZMod N)) := by
  refine (sum_nbij (fun m : ℕ ↦ a + (m : ZMod N)) (fun _ _ ↦ mem_univ _) (fun m hm m' hm' e ↦ ?_)
    (fun j _ ↦ ?_) fun _ _ ↦ rfl).symm
  · have e' : a + (m : ZMod N) = a + (m' : ZMod N) := e
    exact natCast_inj_of_lt (mem_range.1 (mem_coe.1 hm)) (mem_range.1 (mem_coe.1 hm'))
      (add_left_cancel e')
  · obtain ⟨m, hm, e⟩ := exists_walk j a
    exact ⟨m, mem_coe.2 (mem_range.2 hm), e⟩

/-- A step outside the window is almost independent of the window. -/
theorem abs_sum_mul_stepAt_le (a : ZMod N) {g : Finset ℕ → ℝ} {B : ℝ} (hg : ∀ A, |g A| ≤ B)
    {K : ℕ} (hn : n ≤ K) (hK : K < N) :
    |∑ s : Shape N, g (ups a n s) * (stepAt (a + (n : ZMod N)) s.1 : ℝ)| ≤
      Fintype.card (Shape N) * B * (K / (N - K)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod N → ℝ, ∀ j, Q j =
      ∑ s : Shape N, g (ups a n s) * (stepAt j s.1 : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg ∅)
  have hM : (0 : ℝ) ≤ Fintype.card (Shape N) := Nat.cast_nonneg _
  have b1 : ∀ j, |Q j| ≤ Fintype.card (Shape N) * B := fun j ↦ by
    rw [hQ]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ B) fun s _ ↦ ?_).trans
      (le_of_eq ?_))
    · rw [abs_mul, abs_stepAt, mul_one]
      exact hg _
    · rw [sum_const, card_univ, nsmul_eq_mul]
  have k1 : ∑ j, Q j = 0 := by
    rw [sum_congr rfl fun j _ ↦ hQ j, sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    have e : ∑ j, s.1 (j + 1) = ∑ j, s.1 j := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) s.1
    have e2 : ∑ j, stepAt j s.1 = 0 := by
      unfold stepAt
      rw [sum_sub_distrib, e, sub_self]
    rw [← mul_sum, ← Int.cast_sum, e2, Int.cast_zero, mul_zero]
  have k2 : ∀ m ∈ Ico n N, Q (a + (m : ZMod N)) = Q (a + (n : ZMod N)) := fun m hm ↦ by
    rw [hQ, hQ]
    exact sum_mul_stepAt_eq a g (mem_Ico.1 hm).1 (mem_Ico.1 hm).2
  rw [sum_around a, ← sum_range_add_sum_Ico _ (hn.trans hK.le), sum_congr rfl k2, sum_const,
    Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hn.trans hK.le)] at k1
  have k3 : |∑ m ∈ range n, Q (a + (m : ZMod N))| ≤ n * (Fintype.card (Shape N) * B) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦
      (Fintype.card (Shape N) * B : ℝ)) fun _ _ ↦ b1 _).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  have hK' : (0 : ℝ) < N - K := sub_pos.2 (Nat.cast_lt.2 hK)
  have hn' : (n : ℝ) ≤ K := Nat.cast_le.2 hn
  have k4 : ((N : ℝ) - n) * |Q (a + (n : ZMod N))| ≤ n * (Fintype.card (Shape N) * B) := by
    have e : ((N : ℝ) - n) * Q (a + (n : ZMod N)) = -∑ m ∈ range n, Q (a + (m : ZMod N)) := by
      linarith
    have h0 : (0 : ℝ) ≤ N - n := by linarith
    have e' : ((N : ℝ) - n) * |Q (a + (n : ZMod N))| = |((N : ℝ) - n) * Q (a + (n : ZMod N))| := by
      rw [abs_mul, abs_of_nonneg h0]
    rw [e', e, abs_neg]
    exact k3
  rw [← hQ, ← mul_div_assoc, le_div_iff₀ hK']
  have k5 := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) - K ≤ N - n)
    (abs_nonneg (Q (a + (n : ZMod N))))
  have k6 := mul_le_mul_of_nonneg_right hn' (mul_nonneg hM hB)
  linarith

omit [NeZero N] in
theorem ups_succ (a : ZMod N) (n : ℕ) (s : Shape N) : ups a (n + 1) s =
    if stepAt (a + (n : ZMod N)) s.1 = 1 then insert n (ups a n s) else ups a n s := by
  unfold ups
  rw [range_add_one, filter_insert]

/-- **On a fixed window the steps of a long closed path are almost independent.** -/
theorem sum_ups_close (a : ZMod N) {B : ℝ} {K : ℕ} (hK : K < N) (hn : n ≤ K) :
    ∀ {f : Finset ℕ → ℝ}, (∀ A, |f A| ≤ B) →
      |∑ s : Shape N, f (ups a n s) - Fintype.card (Shape N) * coin (fun _ ↦ 1 / 2) n f| ≤
        n * (Fintype.card (Shape N) * B * (K / (N - K))) := by
  induction n with
  | zero =>
    intro f _
    have e : ∀ s : Shape N, ups a 0 s = ∅ := fun s ↦ by rw [ups, range_zero, filter_empty]
    have e1 : ∑ s : Shape N, f (ups a 0 s) = Fintype.card (Shape N) * f ∅ :=
      (sum_congr rfl fun s _ ↦ congrArg f (e s)).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
    refine le_of_eq ?_
    rw [e1, coin_zero, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro f hf
    obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Finset ℕ → ℝ, ∀ A, f₁ A = f (insert n A) := ⟨_, fun _ ↦ rfl⟩
    have b1 : ∀ A, |f₁ A| ≤ B := fun A ↦ by
      rw [hf₁]
      exact hf _
    have h0 := ih (by omega) hf
    have h1 := ih (by omega) b1
    have h2 := abs_sum_mul_stepAt_le (n := n) a (g := fun A ↦ f₁ A - f A) (B := 2 * B)
      (fun A ↦ by
        have c0 := abs_le.1 (hf A)
        have c1 := abs_le.1 (b1 A)
        exact abs_le.2 ⟨by linarith [c0.2, c1.1], by linarith [c0.1, c1.2]⟩) (by omega : n ≤ K) hK
    have e4 : (Fintype.card (Shape N) : ℝ) * (2 * B) * (K / (N - K)) =
        2 * (Fintype.card (Shape N) * B * (K / (N - K))) := by ring
    rw [e4] at h2
    have e1 : ∀ s : Shape N, f (ups a (n + 1) s) = (f (ups a n s) + f₁ (ups a n s)) / 2 +
        (f₁ (ups a n s) - f (ups a n s)) * (stepAt (a + (n : ZMod N)) s.1 : ℝ) / 2 := by
      intro s
      rw [ups_succ, hf₁]
      rcases stepAt_cases s (a + (n : ZMod N)) with e | e
      · rw [if_pos e, e, Int.cast_one]
        ring
      · have e' : ¬ stepAt (a + (n : ZMod N)) s.1 = 1 := by omega
        rw [if_neg e', e, Int.cast_neg, Int.cast_one]
        ring
    have e2 : ∑ s : Shape N, f (ups a (n + 1) s) =
        (∑ s : Shape N, f (ups a n s) + ∑ s : Shape N, f₁ (ups a n s)) / 2 +
          (∑ s : Shape N, (f₁ (ups a n s) - f (ups a n s)) *
            (stepAt (a + (n : ZMod N)) s.1 : ℝ)) / 2 := by
      rw [sum_congr rfl fun s _ ↦ e1 s, sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib]
    have e3 : coin (fun _ ↦ (1 / 2 : ℝ)) (n + 1) f =
        (coin (fun _ ↦ 1 / 2) n f + coin (fun _ ↦ 1 / 2) n f₁) / 2 := by
      have e0 : f₁ = fun A ↦ f (insert n A) := funext hf₁
      rw [coin_succ, e0]
      ring
    rw [e2, e3]
    push_cast
    have a0 := abs_le.1 h0
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [a0.1, a1.1, a2.1], by linarith [a0.2, a1.2, a2.2]⟩

omit [NeZero N] in
/-- A ring of even length has a closed path. -/
theorem nonempty_shape (h : 2 ∣ N) : Nonempty (Shape N) := by
  obtain ⟨p⟩ : Nonempty (ZMod N →+* ZMod 2) := ⟨ZMod.castHom h (ZMod 2)⟩
  refine ⟨⟨fun z ↦ if p z = 0 then 0 else 1, fun z ↦ ?_, ?_⟩⟩
  · have k : ∀ q : ZMod 2, (if q + 1 = 0 then (0 : ℤ) else 1) = (if q = 0 then 0 else 1) + 1 ∨
        (if q + 1 = 0 then (0 : ℤ) else 1) = (if q = 0 then 0 else 1) - 1 := by decide
    change (if p (z + 1) = 0 then (0 : ℤ) else 1) = (if p z = 0 then 0 else 1) + 1 ∨
      (if p (z + 1) = 0 then (0 : ℤ) else 1) = (if p z = 0 then 0 else 1) - 1
    rw [map_add, map_one]
    exact k (p z)
  · change (if p 0 = 0 then (0 : ℤ) else 1) = 0
    rw [map_zero, if_pos rfl]

end FiniteRangeExclusion.Growth.Exact
