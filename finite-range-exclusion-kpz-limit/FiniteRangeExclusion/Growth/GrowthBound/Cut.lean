/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.GrowthBound.Mean

/-!
# The lower tail: a start is the minimum of two starts

Let `A` and `B` be two starts, seen from the origin.  `glue M A B` has the steps of `A` on the left
of the origin and those of `B` on its right.  Then `A` lies above the minimum of `glue M A B` and
`glue M B A`: on the left it agrees with the first, on the right with the second.  The rule commutes
with minima, so the rise from `A` is at least the smaller one of the two other rises
(`min_rise_le`).

If `A` and `B` are independent and have independent steps, so do the two glued starts, and their
probabilities are mixed (`coin_glue`).  This gives for `s ≥ 0`

`riseMean M q r ≤ riseMean M q r' + riseMean M q' r`  for the function `exp (-s * (u - d))`,

for all probabilities (`riseMean_cut`).  The two means on the right are known exactly for the right
choice of `q'` and `r'`.  For last passage percolation this way to the tail from exact exponential
moments is due to E. Emrah, C. Janjigian and T. Seppäläinen, arXiv:2004.04285, Lemma 4.3.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-! ### Gluing two starts at the origin -/

/-- The steps of `A` before `M` and those of `B` from `M` on. -/
def glue (M : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  {k ∈ A | k < M} ∪ {k ∈ B | M ≤ k}

theorem mem_glue {M k : ℕ} {A B : Finset ℕ} :
    k ∈ glue M A B ↔ k ∈ A ∧ k < M ∨ k ∈ B ∧ M ≤ k := by
  rw [glue, mem_union, mem_filter, mem_filter]

theorem glue_insert_left {M k : ℕ} (hk : k < M) (A B : Finset ℕ) :
    glue M (insert k A) B = insert k (glue M A B) := by
  ext x
  rw [mem_insert, mem_glue, mem_glue, mem_insert]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h1)
  · rintro (h1 | h1 | h1)
    · exact Or.inl ⟨Or.inl h1, h1.trans_lt hk⟩
    · exact Or.inl ⟨Or.inr h1.1, h1.2⟩
    · exact Or.inr h1

theorem glue_insert_right {M k : ℕ} (hk : M ≤ k) (A B : Finset ℕ) :
    glue M A (insert k B) = insert k (glue M A B) := by
  ext x
  rw [mem_insert, mem_glue, mem_glue, mem_insert]
  constructor
  · rintro (h1 | ⟨h1 | h1, h2⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (h1 | h1 | h1)
    · exact Or.inr ⟨Or.inl h1, hk.trans_eq h1.symm⟩
    · exact Or.inl h1
    · exact Or.inr ⟨Or.inr h1.1, h1.2⟩

theorem glue_insert_left_of_le {M k : ℕ} (hk : M ≤ k) (A B : Finset ℕ) :
    glue M (insert k A) B = glue M A B := by
  ext x
  rw [mem_glue, mem_glue, mem_insert]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | h1)
    · exact absurd h2 (by omega)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro (h1 | h1)
    · exact Or.inl ⟨Or.inr h1.1, h1.2⟩
    · exact Or.inr h1

theorem glue_insert_right_of_lt {M k : ℕ} (hk : k < M) (A B : Finset ℕ) :
    glue M A (insert k B) = glue M A B := by
  ext x
  rw [mem_glue, mem_glue, mem_insert]
  constructor
  · rintro (h1 | ⟨h1 | h1, h2⟩)
    · exact Or.inl h1
    · exact absurd h2 (by omega)
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr ⟨Or.inr h1.1, h1.2⟩

/-! ### Means over two independent starts -/

/-- Means over two independent starts can be taken in either order. -/
theorem coin_comm (p p' : ℕ → ℝ) (m n : ℕ) (K : Finset ℕ → Finset ℕ → ℝ) :
    coin p m (fun A ↦ coin p' n fun B ↦ K A B) = coin p' n fun B ↦ coin p m fun A ↦ K A B := by
  induction m generalizing K with
  | zero => rfl
  | succ m ih =>
    have h1 := ih K
    have h2 := ih fun A ↦ K (insert m A)
    calc coin p (m + 1) (fun A ↦ coin p' n fun B ↦ K A B)
        = (1 - p m) * coin p m (fun A ↦ coin p' n fun B ↦ K A B) +
            p m * coin p m (fun A ↦ coin p' n fun B ↦ K (insert m A) B) := rfl
      _ = (1 - p m) * coin p' n (fun B ↦ coin p m fun A ↦ K A B) +
            p m * coin p' n (fun B ↦ coin p m fun A ↦ K (insert m A) B) := by rw [h1, h2]
      _ = coin p' n fun B ↦ (1 - p m) * coin p m (fun A ↦ K A B) +
            p m * coin p m fun A ↦ K (insert m A) B := by
          rw [coin_add, coin_mul_left, coin_mul_left]
      _ = coin p' n fun B ↦ coin p (m + 1) fun A ↦ K A B := rfl

/-- The glued start has the probabilities of the first start on the left of the origin and those of
the second one on its right. -/
theorem coin_glue (M : ℕ) (a b a' b' : ℝ) (n : ℕ) (G : Finset ℕ → ℝ) :
    coin (split M a b) n (fun A ↦ coin (split M a' b') n fun B ↦ G (glue M A B)) =
      coin (split M a b') n G := by
  induction n generalizing G with
  | zero =>
    have e : glue M ∅ ∅ = ∅ := by
      ext x
      rw [mem_glue]
      simp
    change G (glue M ∅ ∅) = G ∅
    rw [e]
  | succ n ih =>
    have h0 := ih G
    have h1 := ih fun D ↦ G (insert n D)
    have h2 : coin (split M a b) (n + 1)
        (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M A B)) =
        (1 - split M a b n) *
          coin (split M a b) n (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M A B)) +
        split M a b n * coin (split M a b) n
          (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M (insert n A) B)) := rfl
    rw [h2, coin_succ (split M a b') n G]
    rcases lt_or_ge n M with hn | hn
    · have e1 : (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M A B)) =
          fun A ↦ coin (split M a' b') n fun B ↦ G (glue M A B) := funext fun A ↦ by
        have e : (fun B ↦ G (glue M A (insert n B))) = fun B ↦ G (glue M A B) :=
          funext fun B ↦ by rw [glue_insert_right_of_lt hn]
        rw [coin_succ, e]
        ring
      have e2 : (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M (insert n A) B)) =
          fun A ↦ coin (split M a' b') n fun B ↦ G (insert n (glue M A B)) := funext fun A ↦ by
        have e : (fun B ↦ G (glue M (insert n A) (insert n B))) =
            fun B ↦ G (insert n (glue M A B)) :=
          funext fun B ↦ by rw [glue_insert_right_of_lt hn, glue_insert_left hn]
        have e' : (fun B ↦ G (glue M (insert n A) B)) = fun B ↦ G (insert n (glue M A B)) :=
          funext fun B ↦ by rw [glue_insert_left hn]
        rw [coin_succ, e, e']
        ring
      rw [e1, e2, h0, h1, split_left hn, split_left hn]
    · have e1 : (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M A B)) =
          fun A ↦ (1 - split M a' b' n) * coin (split M a' b') n (fun B ↦ G (glue M A B)) +
            split M a' b' n * coin (split M a' b') n fun B ↦ G (insert n (glue M A B)) :=
        funext fun A ↦ by
          have e : (fun B ↦ G (glue M A (insert n B))) = fun B ↦ G (insert n (glue M A B)) :=
            funext fun B ↦ by rw [glue_insert_right hn]
          rw [coin_succ, e]
      have e2 : (fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M (insert n A) B)) =
          fun A ↦ coin (split M a' b') (n + 1) fun B ↦ G (glue M A B) := funext fun A ↦ by
        have e : (fun B ↦ G (glue M (insert n A) B)) = fun B ↦ G (glue M A B) :=
          funext fun B ↦ by rw [glue_insert_left_of_le hn]
        rw [e]
      rw [e2, e1, coin_add, coin_mul_left, coin_mul_left, h0, h1, split_right hn, split_right hn,
        split_right hn]
      ring

/-! ### The rise from a start and from the two glued starts -/

/-- The rings of the rule with resting ends commute with minima and with adding a constant. -/
theorem minPlus_run_frozen (n : ℕ) (k : List (Fin (n - 1))) :
    MinPlus fun h ↦ (frozen n).run h k := by
  induction k with
  | nil => exact MinPlus.refl
  | cons i k ih => exact ih.comp (minPlus_raise i)

/-- **The rise from a start is at least the smaller one of the rises from the two glued starts.** -/
theorem min_rise_le {Φ : (ℕ → ℤ) → ℕ → ℤ} (hΦ : MinPlus Φ) (M : ℕ) (A B : Finset ℕ) :
    min (Φ (path (glue M A B)) M - path (glue M A B) M)
      (Φ (path (glue M B A)) M - path (glue M B A) M) ≤ Φ (path A) M - path A M := by
  have h1 : ∀ x ≤ M, path (glue M A B) x = path A x := by
    intro x hx
    refine path_congr fun k hk ↦ ?_
    rw [mem_glue]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 (by omega)
    · exact fun h ↦ Or.inl ⟨h, by omega⟩
  have h2 : ∀ x, M ≤ x →
      path (glue M B A) x - path (glue M B A) M = path A x - path A M := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => rw [sub_self, sub_self]
    | succ x hx ih =>
      have e : x ∈ glue M B A ↔ x ∈ A := by
        rw [mem_glue]
        constructor
        · rintro (h | h)
          · exact absurd h.2 (by omega)
          · exact h.1
        · exact fun h ↦ Or.inr ⟨h, hx⟩
      rw [path_succ, path_succ]
      simp only [e]
      omega
  have h3 : ∀ x, min (path (glue M A B) x)
      (path (glue M B A) x + (path A M - path (glue M B A) M)) ≤ path A x := by
    intro x
    rcases le_total x M with hx | hx
    · exact (min_le_left _ _).trans (h1 x hx).le
    · refine (min_le_right _ _).trans ?_
      have h := h2 x hx
      omega
  have h4 := hΦ.mono h3 M
  rw [hΦ.inf (path (glue M A B))
    (fun x ↦ path (glue M B A) x + (path A M - path (glue M B A) M)) M, hΦ.add] at h4
  have h5 := h1 M le_rfl
  omega

/-- **The lower tail from the minimum of two starts**, for all probabilities `q, r, q', r'`. -/
theorem riseMean_cut {M : ℕ} {q r q' r' s T : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hq' : 0 ≤ q' ∧ q' ≤ 1) (hr' : 0 ≤ r' ∧ r' ≤ 1) (hs : 0 ≤ s) (hT : 0 ≤ T) (d : ℝ) :
    riseMean M q r (frozen (2 * M)) T (fun u ↦ Real.exp (-s * (u - d))) ≤
      riseMean M q r' (frozen (2 * M)) T (fun u ↦ Real.exp (-s * (u - d))) +
        riseMean M q' r (frozen (2 * M)) T (fun u ↦ Real.exp (-s * (u - d))) := by
  have hR := steady_frozen M
  have hE := mild_exp (-s) d
  -- the mean over the rings alone
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ → ℝ, S = fun A ↦ (frozen (2 * M)).semi T
      (fun h ↦ Real.exp (-s * (((h M - path A M : ℤ) : ℝ) - d))) (path A) := ⟨_, rfl⟩
  have hsum : ∀ A, HasSum (fun k ↦ (frozen (2 * M)).weight T k *
      Real.exp (-s * ((((frozen (2 * M)).run (path A) k M - path A M : ℤ) : ℝ) - d))) (S A) := by
    intro A
    rw [hS]
    exact ((hR.tame_shift hE (path A M)).summable T (path A)).hasSum
  have h1 : ∀ A B, S A ≤ S (glue M A B) + S (glue M B A) := by
    intro A B
    refine hasSum_le (fun k ↦ ?_) (hsum A) ((hsum (glue M A B)).add (hsum (glue M B A)))
    have h2 := min_rise_le (minPlus_run_frozen (2 * M) k) M A B
    have h5 : Real.exp (-s * ((((frozen (2 * M)).run (path A) k M - path A M : ℤ) : ℝ) - d)) ≤
        Real.exp (-s * ((((frozen (2 * M)).run (path (glue M A B)) k M -
          path (glue M A B) M : ℤ) : ℝ) - d)) +
        Real.exp (-s * ((((frozen (2 * M)).run (path (glue M B A)) k M -
          path (glue M B A) M : ℤ) : ℝ) - d)) := by
      rcases min_le_iff.1 h2 with h | h
      · have h3 : (((frozen (2 * M)).run (path (glue M A B)) k M - path (glue M A B) M : ℤ) : ℝ) ≤
            (((frozen (2 * M)).run (path A) k M - path A M : ℤ) : ℝ) := Int.cast_le.2 h
        refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have h4 := mul_le_mul_of_nonneg_left h3 hs
        linarith
      · have h3 : (((frozen (2 * M)).run (path (glue M B A)) k M - path (glue M B A) M : ℤ) : ℝ) ≤
            (((frozen (2 * M)).run (path A) k M - path A M : ℤ) : ℝ) := Int.cast_le.2 h
        refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
        have h4 := mul_le_mul_of_nonneg_left h3 hs
        linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (weight_nonneg hR.nonneg hT k)
    rw [mul_add] at h6
    exact h6
  -- the mean over two independent starts
  have h2 : coin (split M q r) (2 * M) S ≤ coin (split M q r) (2 * M) fun A ↦
      coin (split M q' r') (2 * M) (fun B ↦ S (glue M A B)) +
        coin (split M q' r') (2 * M) fun B ↦ S (glue M B A) := by
    refine coin_mono (fun k _ ↦ split_mem hq hr k) fun A _ ↦ ?_
    rw [← coin_add]
    have h3 := coin_mono (p := split M q' r') (n := 2 * M) (f := fun _ ↦ S A)
      (g := fun B ↦ S (glue M A B) + S (glue M B A)) (fun k _ ↦ split_mem hq' hr' k)
      fun B _ ↦ h1 A B
    rw [coin_const] at h3
    exact h3
  rw [coin_add, coin_glue, coin_comm (split M q r) (split M q' r') (2 * M) (2 * M)
    fun A B ↦ S (glue M B A), coin_glue] at h2
  rw [hS] at h2
  exact h2

end FiniteRangeExclusion.Growth.Variance
