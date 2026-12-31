/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.MarkovChain.Contraction
public import ColdIsingBox.MarkovChain.Moves

/-!
# Births and deaths of defects

The state is the number `n a ≤ N` of defects of each kind `a`. A defect dies at rate `1` and a
defect of kind `a` is born at rate `r a n`. If the birth rates change little when one defect is
added, the chain has gap at least `1/2` (part (b) of Lemma 5 of the paper on surfaces).
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-- One more defect of kind `a`, if there is room. -/
def up (n : A → Fin (N + 1)) (a : A) : A → Fin (N + 1) :=
  if h : (n a : ℕ) < N then Function.update n a ⟨n a + 1, by omega⟩ else n

/-- One defect of kind `a` less, if there is one. -/
def down (n : A → Fin (N + 1)) (a : A) : A → Fin (N + 1) :=
  Function.update n a ⟨n a - 1, by omega⟩

theorem up_same {n : A → Fin (N + 1)} {a : A} (h : (n a : ℕ) < N) :
    (up n a a : ℕ) = n a + 1 := by
  rw [up, dif_pos h, Function.update_self]

theorem up_other (n : A → Fin (N + 1)) {a c : A} (h : c ≠ a) : up n a c = n c := by
  unfold up
  split_ifs
  · rw [Function.update_of_ne h]
  · rfl

theorem down_same (n : A → Fin (N + 1)) (a : A) : (down n a a : ℕ) = n a - 1 := by
  rw [down, Function.update_self]

theorem down_other (n : A → Fin (N + 1)) {a c : A} (h : c ≠ a) : down n a c = n c := by
  rw [down, Function.update_of_ne h]

theorem down_up {n : A → Fin (N + 1)} {a : A} (h : (n a : ℕ) < N) : down (up n a) a = n := by
  funext c
  by_cases hc : c = a
  · subst hc
    exact Fin.ext (by rw [down_same, up_same h, Nat.add_sub_cancel])
  · rw [down_other _ hc, up_other _ hc]

theorem up_down {n : A → Fin (N + 1)} {a : A} (h : 0 < (n a : ℕ)) : up (down n a) a = n := by
  have hlt : (down n a a : ℕ) < N := by
    have := (n a).isLt
    rw [down_same]
    omega
  funext c
  by_cases hc : c = a
  · subst hc
    exact Fin.ext (by rw [up_same hlt, down_same]; omega)
  · rw [up_other _ hc, down_other _ hc]

/-- The rates of the moves: births on the left, deaths on the right. -/
def rate (r : A → (A → Fin (N + 1)) → ℝ) (n : A → Fin (N + 1)) : A ⊕ A → ℝ
  | .inl a => if (n a : ℕ) < N then r a n else 0
  | .inr a => (n a : ℕ)

/-- The moves. -/
def move (n : A → Fin (N + 1)) : A ⊕ A → (A → Fin (N + 1))
  | .inl a => up n a
  | .inr a => down n a

/-- The birth and death chain of the defects. -/
def birthDeath (r : A → (A → Fin (N + 1)) → ℝ) : Matrix (A → Fin (N + 1)) (A → Fin (N + 1)) ℝ :=
  ofMoves (rate r) move

/-- The distance of two states, with the weight `w a` for a defect of kind `a`. -/
def weightDist (w : A → ℝ) (x y : A → Fin (N + 1)) : ℝ :=
  ∑ a, w a * |((x a : ℕ) : ℝ) - ((y a : ℕ) : ℝ)|

/-- `x` has one defect more than `y`. -/
def OneMore (x y : A → Fin (N + 1)) : Prop :=
  ∃ b, (y b : ℕ) < N ∧ x = up y b

theorem weightDist_comm (w : A → ℝ) (x y : A → Fin (N + 1)) :
    weightDist w x y = weightDist w y x :=
  sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]

theorem weightDist_up (w : A → ℝ) {y : A → Fin (N + 1)} {b : A} (h : (y b : ℕ) < N) :
    weightDist w (up y b) y = w b := by
  unfold weightDist
  rw [sum_eq_single b]
  · rw [up_same h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one, mul_one]
  · intro a _ ha
    rw [up_other _ ha, sub_self, abs_zero, mul_zero]
  · exact fun hb ↦ absurd (mem_univ b) hb

/-- A function that is Lipschitz for neighbours is Lipschitz. -/
theorem lipschitz_of_oneMore (w : A → ℝ) (f : (A → Fin (N + 1)) → ℝ) (M : ℝ)
    (h : ∀ x y : A → Fin (N + 1), OneMore x y ∨ OneMore y x → f x - f y ≤ M * weightDist w x y)
    (x y : A → Fin (N + 1)) : f x - f y ≤ M * weightDist w x y := by
  obtain ⟨m, hm⟩ : ∃ m, ∑ a, ((x a : ℤ) - (y a : ℤ)).natAbs = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hxy : x = y
    · subst hxy
      simp [weightDist]
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hxy
    have hb' : (x b : ℕ) ≠ y b := fun e ↦ hb (Fin.ext e)
    have hxb := (x b).isLt
    have hyb := (y b).isLt
    -- one step from `x` towards `y`
    obtain ⟨z, hz, hzb, hzo⟩ : ∃ z : A → Fin (N + 1), (OneMore x z ∨ OneMore z x) ∧
        ((x b : ℕ) < y b ∧ (z b : ℕ) = x b + 1 ∨ (y b : ℕ) < x b ∧ (z b : ℕ) + 1 = x b) ∧
        ∀ a, a ≠ b → z a = x a := by
      rcases lt_or_gt_of_ne hb' with h1 | h1
      · have h2 : (x b : ℕ) < N := by omega
        exact ⟨up x b, Or.inr ⟨b, h2, rfl⟩, Or.inl ⟨h1, up_same h2⟩, fun a ha ↦ up_other _ ha⟩
      · have h2 : 0 < (x b : ℕ) := by omega
        have h3 : (down x b b : ℕ) < N := by
          rw [down_same]
          omega
        refine ⟨down x b, Or.inl ⟨b, h3, (up_down h2).symm⟩, Or.inr ⟨h1, ?_⟩,
          fun a ha ↦ down_other _ ha⟩
        rw [down_same]
        omega
    have hsplit : weightDist w x y = weightDist w x z + weightDist w z y := by
      unfold weightDist
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← mul_add]
      congr 1
      by_cases ha : a = b
      · subst ha
        rcases hzb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e : ((z a : ℕ) : ℝ) = (x a : ℕ) + 1 := by exact_mod_cast h2
          have l : ((x a : ℕ) : ℝ) + 1 ≤ (y a : ℕ) := by exact_mod_cast h1
          rw [e, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          ring
        · have e : ((z a : ℕ) : ℝ) + 1 = (x a : ℕ) := by exact_mod_cast h2
          have l : ((y a : ℕ) : ℝ) + 1 ≤ (x a : ℕ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          ring
      · rw [hzo a ha, sub_self, abs_zero, zero_add]
    have hlt : ∑ a, ((z a : ℤ) - (y a : ℤ)).natAbs < m := by
      rw [← hm]
      refine sum_lt_sum (fun a _ ↦ ?_) ⟨b, mem_univ _, by omega⟩
      by_cases ha : a = b
      · subst ha
        omega
      · rw [hzo a ha]
    have h1 := h x z hz
    have h2 := ih _ hlt z rfl
    rw [hsplit, mul_add]
    linarith

/-- **The gap of the births and deaths of defects.**  `w` are the sizes of the kinds. If adding one
defect of kind `b` changes the birth rates by at most `w b / 2`, weighted by the sizes, then the
chain has gap at least `1/2`. -/
theorem variance_le_of_defects {μ : (A → Fin (N + 1)) → ℝ} (hμ : IsProbability μ)
    (hpos : ∀ n, 0 < μ n) {r : A → (A → Fin (N + 1)) → ℝ} (hr : ∀ a n, 0 ≤ r a n)
    (hbal : ∀ a n, (n a : ℕ) < N → μ n * r a n = μ (up n a) * ((n a : ℕ) + 1))
    {w : A → ℝ} (hw : ∀ a, 0 < w a)
    (hsmall : ∀ n b, (n b : ℕ) < N → ∑ a, w a * |r a (up n b) - r a n| ≤ w b / 2)
    (f : (A → Fin (N + 1)) → ℝ) :
    1 / 2 * variance μ f ≤ energy μ (birthDeath r) f := by
  have hrate : ∀ n i, 0 ≤ rate r n i := by
    intro n i
    cases i with
    | inl a =>
      change 0 ≤ if (n a : ℕ) < N then r a n else 0
      split_ifs
      · exact hr _ _
      · exact le_rfl
    | inr a => exact Nat.cast_nonneg _
  have hrev : Reversible μ (birthDeath r) := by
    refine reversible_ofMoves (σ := Sum.swap) Sum.swap_swap fun n i hi ↦ ?_
    cases i with
    | inl a =>
      have h : (n a : ℕ) < N := by
        by_contra h
        exact hi (if_neg h)
      refine ⟨down_up h, ?_⟩
      change μ n * (if (n a : ℕ) < N then r a n else 0) = μ (up n a) * ((up n a a : ℕ) : ℝ)
      rw [if_pos h, up_same h, Nat.cast_add, Nat.cast_one]
      exact hbal a n h
    | inr a =>
      have h : 0 < (n a : ℕ) := by
        refine Nat.pos_of_ne_zero fun h ↦ hi ?_
        change ((n a : ℕ) : ℝ) = 0
        rw [h, Nat.cast_zero]
      have h3 : (down n a a : ℕ) < N := by
        have := (n a).isLt
        rw [down_same]
        omega
      refine ⟨up_down h, ?_⟩
      change μ n * ((n a : ℕ) : ℝ) =
        μ (down n a) * (if (down n a a : ℕ) < N then r a (down n a) else 0)
      have h4 := hbal a (down n a) h3
      rw [up_down h, down_same] at h4
      rw [if_pos h3, h4]
      congr 1
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h]
  refine variance_le_of_contraction hμ hpos (isGenerator_ofMoves hrate _) hrev
    (d := weightDist w) (Λ := fun x y ↦ OneMore x y ∨ OneMore y x) ?_
    (fun f M _ h x y ↦ lipschitz_of_oneMore w f M h x y) ?_ f
  · rintro x y (⟨b, h, rfl⟩ | ⟨b, h, rfl⟩)
    · rw [weightDist_up w h]
      exact hw b
    · rw [weightDist_comm, weightDist_up w h]
      exact hw b
  -- the drift, first for `x` with one defect more than `y`
  have main : ∀ (y : A → Fin (N + 1)) (b : A), (y b : ℕ) < N → ∀ f : (A → Fin (N + 1)) → ℝ,
      (∀ u v, f u - f v ≤ weightDist w u v) → f (up y b) - f y = w b →
      ∑ u, birthDeath r (up y b) u * f u - ∑ u, birthDeath r y u * f u ≤ -(1 / 2 * w b) := by
    intro y b hb f hf hfb
    obtain ⟨x, hx⟩ : ∃ x, x = up y b := ⟨_, rfl⟩
    rw [← hx] at hfb ⊢
    have hxb : (x b : ℕ) = y b + 1 := by rw [hx, up_same hb]
    have hxo : ∀ a, a ≠ b → x a = y a := fun a ha ↦ by rw [hx, up_other _ ha]
    have gen : ∀ z, ∑ u, birthDeath r z u * f u - ∑ u, birthDeath r z u * f z =
        ∑ i, rate r z i * (f (move z i) - f z) := by
      intro z
      have h0 := (isGenerator_ofMoves hrate (move (A := A) (N := N))).sum_eq_zero z
      rw [← sum_mul, show ∑ u, birthDeath r z u = 0 from h0, zero_mul, sub_zero]
      exact sum_ofMoves_mul (rate r) move z f
    have gen' : ∀ z, ∑ u, birthDeath r z u * f u = ∑ i, rate r z i * (f (move z i) - f z) :=
      fun z ↦ sum_ofMoves_mul (rate r) move z f
    rw [gen', gen', Fintype.sum_sum_type, Fintype.sum_sum_type]
    have births : ∑ a, rate r x (.inl a) * (f (move x (.inl a)) - f x) -
        ∑ a, rate r y (.inl a) * (f (move y (.inl a)) - f y) ≤ w b / 2 := by
      rw [← sum_sub_distrib]
      refine le_trans (sum_le_sum fun a _ ↦ ?_) (hsmall y b hb)
      rw [← hx]
      change (if (x a : ℕ) < N then r a x else 0) * (f (up x a) - f x) -
        (if (y a : ℕ) < N then r a y else 0) * (f (up y a) - f y) ≤ w a * |r a x - r a y|
      have habs : r a x - r a y ≤ |r a x - r a y| := le_abs_self _
      by_cases ha : a = b
      · subst ha
        rw [if_pos hb, ← hx, hfb]
        split_ifs with h
        · have h1 : f (up x a) - f x ≤ w a := (hf _ _).trans_eq (weightDist_up w h)
          have h2 := mul_le_mul_of_nonneg_left h1 (hr a x)
          have h3 := mul_le_mul_of_nonneg_right habs (hw a).le
          linarith [mul_comm (w a) |r a x - r a y|, sub_mul (r a x) (r a y) (w a)]
        · have h1 := mul_nonneg (hr a y) (hw a).le
          have h2 := mul_nonneg (hw a).le (abs_nonneg (r a x - r a y))
          linarith
      · rw [hxo a ha]
        split_ifs with h
        swap
        · rw [zero_mul, zero_mul, sub_zero]
          exact mul_nonneg (hw a).le (abs_nonneg _)
        have hxa : (x a : ℕ) < N := by rwa [hxo a ha]
        have h1 : f (up x a) - f x ≤ w a := (hf _ _).trans_eq (weightDist_up w hxa)
        have h1' : -(w a) ≤ f (up x a) - f x := by
          have := (hf x (up x a)).trans_eq ((weightDist_comm w _ _).trans (weightDist_up w hxa))
          linarith
        have h1a : |f (up x a) - f x| ≤ w a := abs_le.2 ⟨h1', h1⟩
        -- the two births can be made in either order
        have hcomm : up x a = up (up y a) b := by
          have hyab : (up y a b : ℕ) < N := by rwa [up_other _ (Ne.symm ha)]
          funext c
          apply Fin.ext
          by_cases hca : c = a
          · rw [hca, up_same hxa, up_other _ ha, up_same h, hxo a ha]
          by_cases hcb : c = b
          · rw [hcb, up_other _ (Ne.symm ha), up_same hyab, up_other _ (Ne.symm ha), hxb]
          · rw [up_other _ hca, up_other _ hcb, up_other _ hca, hxo c hcb]
        have h2 : f (up x a) - f (up y a) ≤ w b := by
          rw [hcomm]
          have hyab : (up y a b : ℕ) < N := by rwa [up_other _ (Ne.symm ha)]
          exact (hf _ _).trans_eq (weightDist_up w hyab)
        have h3 : r a y * ((f (up x a) - f x) - (f (up y a) - f y)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hr a y) (by linarith)
        have h4 : (r a x - r a y) * (f (up x a) - f x) ≤ w a * |r a x - r a y| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, mul_comm (w a)]
          exact mul_le_mul_of_nonneg_left h1a (abs_nonneg _)
        linear_combination h3 + h4
    have deaths : ∑ a, rate r x (.inr a) * (f (move x (.inr a)) - f x) -
        ∑ a, rate r y (.inr a) * (f (move y (.inr a)) - f y) ≤ -(w b) := by
      rw [← sum_sub_distrib]
      have key : ∀ a, rate r x (.inr a) * (f (move x (.inr a)) - f x) -
          rate r y (.inr a) * (f (move y (.inr a)) - f y) ≤ if a = b then -(w b) else 0 := by
        intro a
        change ((x a : ℕ) : ℝ) * (f (down x a) - f x) -
          ((y a : ℕ) : ℝ) * (f (down y a) - f y) ≤ _
        split_ifs with ha
        · subst ha
          have e : down x a = y := by rw [hx, down_up hb]
          rw [e, hxb, Nat.cast_add, Nat.cast_one]
          have h1 : ((y a : ℕ) : ℝ) * (f y - f (down y a)) ≤ ((y a : ℕ) : ℝ) * w a := by
            rcases Nat.eq_zero_or_pos (y a : ℕ) with h | h
            · rw [h, Nat.cast_zero, zero_mul, zero_mul]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h3 : (down y a a : ℕ) < N := by
              have := (y a).isLt
              rw [down_same]
              omega
            have h4 := (hf (up (down y a) a) (down y a)).trans_eq (weightDist_up w h3)
            rwa [up_down h] at h4
          have h2 : f y - f x = -(w a) := by linarith
          rw [h2]
          linear_combination h1
        · rw [hxo a ha]
          rcases Nat.eq_zero_or_pos (y a : ℕ) with h | h
          · rw [h, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
          rw [← mul_sub]
          refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
          have hda : (down y a b : ℕ) < N := by rwa [down_other _ (Ne.symm ha)]
          have e : down x a = up (down y a) b := by
            funext c
            apply Fin.ext
            by_cases hca : c = a
            · rw [hca, down_same, up_other _ ha, down_same, hxo a ha]
            by_cases hcb : c = b
            · rw [hcb, down_other _ (Ne.symm ha), up_same hda, down_other _ (Ne.symm ha), hxb]
            · rw [down_other _ hca, up_other _ hcb, down_other _ hca, hxo c hcb]
          have h1 : f (down x a) - f (down y a) ≤ w b := by
            rw [e]
            exact (hf _ _).trans_eq (weightDist_up w hda)
          linarith
      refine (sum_le_sum fun a _ ↦ key a).trans_eq ?_
      rw [sum_ite_eq' univ b fun _ ↦ -(w b), if_pos (mem_univ _)]
    linarith
  rintro x y (⟨b, h, rfl⟩ | ⟨b, h, rfl⟩) f hf hfxy
  · rw [weightDist_up w h] at hfxy ⊢
    exact main y b h f hf hfxy
  · rw [weightDist_comm, weightDist_up w h] at hfxy ⊢
    have h1 := main x b h (fun u ↦ -f u) (fun u v ↦ by
      have := hf v u
      rw [weightDist_comm] at this
      linarith) (by linarith)
    simp only [mul_neg, sum_neg_distrib] at h1
    unfold birthDeath at h1 ⊢
    linarith

end ColdIsing.Words
