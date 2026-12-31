/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Shuffle

/-!
# Arrangements with quiet ends

Part (a) of Lemma 5 of the paper on surfaces. An arrangement is a permutation `σ`, read as the map
from places to letters. The letters in `S` are the defects; the ends are the first and the last
`l` places, and they may carry no defect. The variance of a function of a uniformly random such
arrangement is at most `72 n^7` times the sum of its mean squared changes under the allowed
exchanges of adjacent places.
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace ColdIsing.Words

variable {n : ℕ}

/-- The places away from the two ends. -/
def inner (n l : ℕ) : Finset (Fin n) := univ.filter fun k ↦ l ≤ (k : ℕ) ∧ (k : ℕ) + l < n

/-- The arrangements with no defect in the two ends. -/
def quiet (S : Finset (Fin n)) (l : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun σ ↦ ∀ k, σ k ∈ S → k ∈ inner n l

/-- The squared changes of `f` under the right multiplication by `ρ`, inside `O`. -/
noncomputable def changeIn (f : Perm (Fin n) → ℝ) (O : Finset (Perm (Fin n)))
    (ρ : Perm (Fin n)) : ℝ :=
  ∑ σ ∈ O with σ * ρ ∈ O, (f σ - f (σ * ρ)) ^ 2

theorem changeIn_nonneg (f : Perm (Fin n) → ℝ) (O : Finset (Perm (Fin n))) (ρ : Perm (Fin n)) :
    0 ≤ changeIn f O ρ :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The word `w`, started at `σ`, stays in `O`. -/
def Stays (O : Finset (Perm (Fin n))) : Perm (Fin n) → List (Perm (Fin n)) → Prop
  | σ, [] => σ ∈ O
  | σ, ρ :: w => σ ∈ O ∧ Stays O (σ * ρ) w

theorem Stays.mem {O : Finset (Perm (Fin n))} {σ : Perm (Fin n)} {w : List (Perm (Fin n))}
    (h : Stays O σ w) : σ ∈ O := by
  cases w with
  | nil => exact h
  | cons ρ w => exact h.1

theorem stays_append {O : Finset (Perm (Fin n))} {σ : Perm (Fin n)}
    {w w' : List (Perm (Fin n))} (h : Stays O σ w) (h' : Stays O (σ * w.prod) w') :
    Stays O σ (w ++ w') := by
  induction w generalizing σ with
  | nil => simpa using h'
  | cons ρ w ih =>
    refine ⟨h.1, ih h.2 ?_⟩
    rwa [List.prod_cons, ← mul_assoc] at h'

/-- **Paths.** Changes along a word that stays in `O`. -/
theorem sum_sq_le_path (f : Perm (Fin n) → ℝ) (O : Finset (Perm (Fin n)))
    (w : List (Perm (Fin n))) (Y : Finset (Perm (Fin n))) (hY : ∀ σ ∈ Y, Stays O σ w) :
    ∑ σ ∈ Y, (f σ - f (σ * w.prod)) ^ 2 ≤ w.length * (w.map (changeIn f O)).sum := by
  induction w generalizing Y with
  | nil => simp
  | cons ρ w ih =>
    have h1 : ∑ σ ∈ Y, (f σ - f (σ * ρ)) ^ 2 ≤ changeIn f O ρ := by
      refine sum_le_sum_of_subset_of_nonneg (fun σ hσ ↦ ?_) fun _ _ _ ↦ sq_nonneg _
      exact mem_filter.2 ⟨(hY σ hσ).1, (hY σ hσ).2.mem⟩
    have h2 : ∑ σ ∈ Y, (f (σ * ρ) - f (σ * ρ * w.prod)) ^ 2 ≤
        w.length * (w.map (changeIn f O)).sum := by
      have h := ih (Y.image (· * ρ)) fun τ hτ ↦ by
        obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
        exact (hY σ hσ).2
      rwa [sum_image fun a _ b _ e ↦ mul_right_cancel e] at h
    rcases eq_or_ne w [] with rfl | hw
    · simpa using h1
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (w.length : ℝ) := ⟨_, rfl⟩
    have hm0 : 0 < m := by
      rw [hm]
      exact_mod_cast List.length_pos_iff.2 hw
    have hpt : ∀ a c : ℝ, (a + c) ^ 2 ≤ (m + 1) * a ^ 2 + (m + 1) / m * c ^ 2 := by
      intro a c
      have key : (m + 1) * a ^ 2 + (m + 1) / m * c ^ 2 - (a + c) ^ 2 = (m * a - c) ^ 2 / m := by
        field_simp
        ring
      have : 0 ≤ (m * a - c) ^ 2 / m := div_nonneg (sq_nonneg _) hm0.le
      linarith
    rw [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one, ← hm]
    rw [← hm] at h2
    have h3 : ∑ σ ∈ Y, (f σ - f (σ * (ρ * w.prod))) ^ 2 ≤
        (m + 1) * ∑ σ ∈ Y, (f σ - f (σ * ρ)) ^ 2 +
          (m + 1) / m * ∑ σ ∈ Y, (f (σ * ρ) - f (σ * ρ * w.prod)) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun σ _ ↦ ?_
      have := hpt (f σ - f (σ * ρ)) (f (σ * ρ) - f (σ * ρ * w.prod))
      rwa [sub_add_sub_cancel, mul_assoc] at this
    refine h3.trans ?_
    calc (m + 1) * ∑ σ ∈ Y, (f σ - f (σ * ρ)) ^ 2 +
          (m + 1) / m * ∑ σ ∈ Y, (f (σ * ρ) - f (σ * ρ * w.prod)) ^ 2
        ≤ (m + 1) * changeIn f O ρ + (m + 1) / m * (m * (w.map (changeIn f O)).sum) := by
          gcongr
      _ = (m + 1) * (changeIn f O ρ + (w.map (changeIn f O)).sum) := by
          field_simp

/-- A word whose letters have changes at most `B`. -/
theorem sum_sq_le_word (f : Perm (Fin n) → ℝ) (O : Finset (Perm (Fin n)))
    (w : List (Perm (Fin n))) (Y : Finset (Perm (Fin n))) (hY : ∀ σ ∈ Y, Stays O σ w)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ ρ ∈ w, changeIn f O ρ ≤ B) {m : ℕ} (hm : w.length ≤ m) :
    ∑ σ ∈ Y, (f σ - f (σ * w.prod)) ^ 2 ≤ (m : ℝ) ^ 2 * B := by
  refine (sum_sq_le_path f O w Y hY).trans ?_
  have h : (w.map (changeIn f O)).sum ≤ w.length * B := by
    have := List.sum_le_length_nsmul (w.map (changeIn f O)) B fun x hx ↦ by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
      exact hw ρ hρ
    simpa using this
  have hm' : (w.length : ℝ) ≤ m := by exact_mod_cast hm
  calc (w.length : ℝ) * (w.map (changeIn f O)).sum ≤ w.length * (w.length * B) := by gcongr
    _ = (w.length : ℝ) ^ 2 * B := by ring
    _ ≤ (m : ℝ) ^ 2 * B := by gcongr

/-- A permutation is a product of at most as many exchanges of places that it moves. -/
theorem perm_eq_prod_support (ρ : Perm (Fin n)) :
    ∃ w : List (Perm (Fin n)), w.length ≤ n ∧ w.prod = ρ ∧
      ∀ τ ∈ w, ∃ i j, ρ i ≠ i ∧ ρ j ≠ j ∧ τ = swap i j := by
  have key : ∀ m, ∀ ρ : Perm (Fin n), ρ.supportFinset.card = m →
      ∃ w : List (Perm (Fin n)), w.length ≤ m ∧ w.prod = ρ ∧
        ∀ τ ∈ w, ∃ i j, ρ i ≠ i ∧ ρ j ≠ j ∧ τ = swap i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro ρ hρ
      by_cases h1 : ρ = 1
      · exact ⟨[], by simp, by simp [h1], by simp⟩
      obtain ⟨x, hx⟩ : ∃ x, ρ x ≠ x := by
        by_contra h
        push Not at h
        exact h1 (Equiv.ext h)
      have hlt := Perm.card_supportFinset_swap_mul hx
      rw [hρ] at hlt
      obtain ⟨w, hw, hp, hm⟩ := ih _ hlt (swap x (ρ x) * ρ) rfl
      have hx' : ρ (ρ x) ≠ ρ x := fun e ↦ hx (ρ.injective e)
      have hsub : ∀ i, (swap x (ρ x) * ρ) i ≠ i → ρ i ≠ i := by
        intro i hi e
        apply hi
        have h2 : i ≠ x := fun c ↦ hx (c ▸ e)
        have h3 : i ≠ ρ x := fun c ↦ hx' (c ▸ e)
        rw [Perm.mul_apply, e, swap_apply_of_ne_of_ne h2 h3]
      refine ⟨swap x (ρ x) :: w, by simp; omega, ?_, fun τ hτ ↦ ?_⟩
      · rw [List.prod_cons, hp, swap_mul_self_mul]
      · rcases List.mem_cons.1 hτ with rfl | h
        · exact ⟨_, _, hx, hx', rfl⟩
        · obtain ⟨i, j, hi, hj, e⟩ := hm τ h
          exact ⟨i, j, hsub i hi, hsub j hj, e⟩
  obtain ⟨w, hw, hp, hm⟩ := key _ ρ rfl
  exact ⟨w, hw.trans (by simpa using ρ.supportFinset.card_le_univ), hp, hm⟩

/-- The variance on a finite set is at most the mean squared difference of two points. -/
theorem sum_sq_sub_mean_le {β : Type*} (F : Finset β) (g : β → ℝ) :
    ∑ x ∈ F, (g x - (∑ y ∈ F, g y) / F.card) ^ 2 ≤
      (∑ x ∈ F, ∑ y ∈ F, (g x - g y) ^ 2) / F.card := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  have hN : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  conv_rhs => rw [sum_div]
  refine sum_le_sum fun x _ ↦ ?_
  have h := sq_sum_le_card_mul_sum_sq (s := F) (f := fun y ↦ g x - g y)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  have e : (F.card : ℝ) * g x - ∑ y ∈ F, g y =
      F.card * (g x - (∑ y ∈ F, g y) / F.card) := by
    field_simp
  rw [e, mul_pow, sq (F.card : ℝ), mul_assoc] at h
  rw [le_div_iff₀ hN, mul_comm]
  exact le_of_mul_le_mul_left h hN

section

variable {S : Finset (Fin n)} {l : ℕ}

theorem mem_inner {k : Fin n} : k ∈ inner n l ↔ l ≤ (k : ℕ) ∧ (k : ℕ) + l < n := by
  simp [inner]

theorem mem_quiet {σ : Perm (Fin n)} : σ ∈ quiet S l ↔ ∀ k, σ k ∈ S → k ∈ inner n l := by
  simp [quiet]

/-- Exchanging two inner places, or two signs, keeps the ends quiet. -/
theorem mul_swap_mem_quiet {σ : Perm (Fin n)} (hσ : σ ∈ quiet S l) {u v : Fin n}
    (h : (u ∈ inner n l ∧ v ∈ inner n l) ∨ (σ u ∉ S ∧ σ v ∉ S)) :
    σ * swap u v ∈ quiet S l := by
  rw [mem_quiet] at hσ ⊢
  intro k hk
  rw [Perm.mul_apply] at hk
  rcases eq_or_ne k u with rfl | hu
  · rw [swap_apply_left] at hk
    rcases h with h | h
    · exact h.1
    · exact absurd hk h.2
  rcases eq_or_ne k v with rfl | hv
  · rw [swap_apply_right] at hk
    rcases h with h | h
    · exact h.2
    · exact absurd hk h.1
  rw [swap_apply_of_ne_of_ne hu hv] at hk
  exact hσ k hk

/-- The exchange of two places, not one in each end, is a word of exchanges of adjacent places
that keeps the ends quiet. -/
theorem quiet_word (S : Finset (Fin n)) (l d : ℕ) : ∀ a b : Fin n, (b : ℕ) = a + d + 1 →
    ((b : ℕ) + l < n ∨ l ≤ (a : ℕ)) →
    ∃ w : List (Perm (Fin n)), w.length ≤ 2 * d + 1 ∧ w.prod = swap a b ∧
      (∀ ρ ∈ w, ∃ p ∈ adjacent n, ρ = swap p.1 p.2) ∧
      ∀ σ ∈ quiet S l, σ * swap a b ∈ quiet S l → Stays (quiet S l) σ w := by
  have hadj : ∀ u v : Fin n, (v : ℕ) = u + 1 → ∃ p ∈ adjacent n, swap u v = swap p.1 p.2 :=
    fun u v h ↦ ⟨(u, v), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  induction d with
  | zero =>
    intro a b h _
    refine ⟨[swap a b], by simp, by simp, fun ρ hρ ↦ ?_, fun σ hσ hτ ↦ ⟨hσ, hτ⟩⟩
    rw [List.mem_singleton.1 hρ]
    exact hadj a b (by omega)
  | succ d ih =>
    intro a b h hside
    have hb := b.isLt
    -- `u v` is the adjacent exchange made first and last, `c e` the shorter exchange
    have main : ∀ u v c e : Fin n, (v : ℕ) = u + 1 → (e : ℕ) = c + d + 1 →
        ((e : ℕ) + l < n ∨ l ≤ (c : ℕ)) →
        swap u v * swap c e * swap u v = swap a b →
        (∀ τ ∈ quiet S l, τ * swap a b ∈ quiet S l → τ * swap u v ∈ quiet S l) →
        ∃ w : List (Perm (Fin n)), w.length ≤ 2 * (d + 1) + 1 ∧ w.prod = swap a b ∧
          (∀ ρ ∈ w, ∃ p ∈ adjacent n, ρ = swap p.1 p.2) ∧
          ∀ σ ∈ quiet S l, σ * swap a b ∈ quiet S l → Stays (quiet S l) σ w := by
      intro u v c e huv hce hs hconj hstep
      obtain ⟨w, hw, hp, hm, hst⟩ := ih c e hce hs
      refine ⟨swap u v :: (w ++ [swap u v]), by simp; omega, ?_, fun ρ hρ ↦ ?_,
        fun σ hσ hτ ↦ ?_⟩
      · rw [List.prod_cons, List.prod_append, List.prod_singleton, hp, ← mul_assoc]
        exact hconj
      · rcases List.mem_cons.1 hρ with rfl | h'
        · exact hadj u v huv
        rcases List.mem_append.1 h' with h'' | h''
        · exact hm ρ h''
        · rw [List.mem_singleton.1 h'']
          exact hadj u v huv
      have e1 : swap u v * swap c e = swap a b * swap u v := by
        rw [← hconj, mul_swap_mul_self]
      have e2 : σ * swap u v * swap c e = σ * swap a b * swap u v := by
        rw [mul_assoc, e1, mul_assoc]
      have h1 : σ * swap u v ∈ quiet S l := hstep σ hσ hτ
      have h2 : σ * swap u v * swap c e ∈ quiet S l := by
        rw [e2]
        refine hstep _ hτ ?_
        rwa [mul_swap_mul_self]
      refine ⟨hσ, stays_append (hst _ h1 h2) ?_⟩
      rw [hp]
      refine ⟨h2, ?_⟩
      change σ * swap u v * swap c e * swap u v ∈ quiet S l
      rwa [e2, mul_swap_mul_self]
    have hab : a ≠ b := fun c ↦ by
      have := congrArg Fin.val c
      omega
    rcases hside with hr | hl
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = a + d + 1 := ⟨⟨a + d + 1, by omega⟩, rfl⟩
      have hak : a ≠ k := fun c ↦ by
        have := congrArg Fin.val c
        omega
      refine main k b a k (by omega) hk (Or.inl (by omega)) ?_ fun τ hτ hτ' ↦ ?_
      · exact (swap_mul_swap_mul_swap (x := a) (y := k) (z := b) hak hab).trans
          (swap_comm b a)
      refine mul_swap_mem_quiet hτ ?_
      by_cases hkin : k ∈ inner n l ∧ b ∈ inner n l
      · exact Or.inl hkin
      refine Or.inr ?_
      rw [mem_inner, mem_inner] at hkin
      have hkl : (k : ℕ) < l := by omega
      have ha : a ∉ inner n l := by
        rw [mem_inner]
        omega
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
      · have := mem_inner.1 (mem_quiet.1 hτ k c)
        omega
      · refine ha (mem_quiet.1 hτ' a ?_)
        rwa [Perm.mul_apply, swap_apply_left]
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
      have hbk : b ≠ k := fun c ↦ by
        have := congrArg Fin.val c
        omega
      refine main a k k b hk (by omega) (Or.inr (by omega)) ?_ fun τ hτ hτ' ↦ ?_
      · have := swap_mul_swap_mul_swap (x := b) (y := k) (z := a) hbk hab.symm
        rwa [swap_comm k a, swap_comm b k] at this
      refine mul_swap_mem_quiet hτ ?_
      by_cases hkin : a ∈ inner n l ∧ k ∈ inner n l
      · exact Or.inl hkin
      refine Or.inr ?_
      rw [mem_inner, mem_inner] at hkin
      have hkr : n ≤ (k : ℕ) + l := by omega
      have hbn : b ∉ inner n l := by
        rw [mem_inner]
        omega
      refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
      · refine hbn (mem_quiet.1 hτ' b ?_)
        rwa [Perm.mul_apply, swap_apply_right]
      · have := mem_inner.1 (mem_quiet.1 hτ k c)
        omega

set_option maxHeartbeats 1000000 in
/-- The change under any exchange of two places is bounded by the changes under the exchanges of
adjacent places. -/
theorem changeIn_swap_le (hS : S.card < (inner n l).card) (f : Perm (Fin n) → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hadj : ∀ p ∈ adjacent n, changeIn f (quiet S l) (swap p.1 p.2) ≤ A)
    (a b : Fin n) : changeIn f (quiet S l) (swap a b) ≤ 36 * (n : ℝ) ^ 3 * A := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := a.isLt; omega)
  have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn (by norm_num)
  have h0 : 0 ≤ 36 * (n : ℝ) ^ 3 * A := by positivity
  wlog hab : (a : ℕ) ≤ b generalizing a b
  · rw [swap_comm]
    exact this b a (by omega)
  rcases eq_or_lt_of_le hab with e | hlt
  · have : a = b := Fin.ext e
    subst this
    refine le_of_eq_of_le (sum_eq_zero fun σ _ ↦ ?_) h0
    rw [swap_self, ← Perm.one_def, mul_one, sub_self, zero_pow two_ne_zero]
  have hbn := b.isLt
  have hword : ∀ a b : Fin n, (a : ℕ) < b → ((b : ℕ) + l < n ∨ l ≤ (a : ℕ)) →
      ∃ w : List (Perm (Fin n)), w.length ≤ 2 * n ∧ w.prod = swap a b ∧
        (∀ ρ ∈ w, changeIn f (quiet S l) ρ ≤ A) ∧
        ∀ σ ∈ quiet S l, σ * swap a b ∈ quiet S l → Stays (quiet S l) σ w := by
    intro a b h1 h2
    have := b.isLt
    obtain ⟨w, hw, hp, hm, hst⟩ := quiet_word S l ((b : ℕ) - a - 1) a b (by omega) h2
    refine ⟨w, by omega, hp, fun ρ hρ ↦ ?_, hst⟩
    obtain ⟨p, hp', rfl⟩ := hm ρ hρ
    exact hadj p hp'
  unfold changeIn
  by_cases hside : (b : ℕ) + l < n ∨ l ≤ (a : ℕ)
  · obtain ⟨w, hw, hp, hm, hst⟩ := hword a b hlt hside
    have h := sum_sq_le_word f (quiet S l) w
      {σ ∈ quiet S l | σ * swap a b ∈ quiet S l} (fun σ hσ ↦ by
        rw [mem_filter] at hσ
        exact hst σ hσ.1 hσ.2) hA hm hw
    rw [hp] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hA)
    push_cast
    nlinarith
  -- one place in each end: go through an inner place that carries a sign
  have hal : (a : ℕ) < l := by omega
  have hbr : n ≤ (b : ℕ) + l := by omega
  have hk : ∀ k ∈ inner n l,
      ∑ σ ∈ {σ ∈ quiet S l | σ * swap a b ∈ quiet S l} with σ k ∉ S,
        (f σ - f (σ * swap a b)) ^ 2 ≤ 36 * (n : ℝ) ^ 2 * A := by
    intro k hk
    have hk' := mem_inner.1 hk
    have hak : (a : ℕ) < k := by omega
    have hkb : (k : ℕ) < b := by omega
    obtain ⟨w, hw, hp, hm, hst⟩ := hword a k hak (Or.inl hk'.2)
    obtain ⟨w', hw', hp', hm', hst'⟩ := hword k b hkb (Or.inr hk'.1)
    have hprod : swap a k * swap k b * swap a k = swap a b := by
      have h1 : b ≠ k := fun c ↦ by
        have := congrArg Fin.val c
        omega
      have h2 : b ≠ a := fun c ↦ by
        have := congrArg Fin.val c
        omega
      have := swap_mul_swap_mul_swap (x := b) (y := k) (z := a) h1 h2
      rwa [swap_comm k a, swap_comm b k] at this
    have e : (w ++ w' ++ w).prod = swap a b := by
      rw [List.prod_append, List.prod_append, hp, hp', hprod]
    have h := sum_sq_le_word (m := 6 * n) f (quiet S l) (w ++ w' ++ w)
      {σ ∈ {σ ∈ quiet S l | σ * swap a b ∈ quiet S l} | σ k ∉ S} (fun σ hσ ↦ by
        rw [mem_filter, mem_filter] at hσ
        obtain ⟨⟨hσ, hτ⟩, hsk⟩ := hσ
        have hsa : σ a ∉ S := fun c ↦ by
          have := mem_inner.1 (mem_quiet.1 hσ a c)
          omega
        have hsb : σ b ∉ S := fun c ↦ by
          have := mem_inner.1 (mem_quiet.1 hσ b c)
          omega
        have hka : k ≠ a := fun c ↦ by
          have := congrArg Fin.val c
          omega
        have hkb' : k ≠ b := fun c ↦ by
          have := congrArg Fin.val c
          omega
        have hab' : a ≠ b := fun c ↦ by
          have := congrArg Fin.val c
          omega
        have h1 : σ * swap a k ∈ quiet S l := mul_swap_mem_quiet hσ (Or.inr ⟨hsa, hsk⟩)
        have h2 : σ * swap a k * swap k b ∈ quiet S l := by
          refine mul_swap_mem_quiet h1 (Or.inr ⟨?_, ?_⟩)
          · rwa [Perm.mul_apply, swap_apply_right]
          · rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hab'.symm hkb'.symm]
        have h3 : σ * swap a k * swap k b * swap a k ∈ quiet S l := by
          have : σ * swap a k * swap k b * swap a k = σ * swap a b := by
            rw [← hprod]
            simp only [mul_assoc]
          rwa [this]
        refine stays_append (stays_append (hst σ hσ h1) ?_) ?_
        · rw [hp]
          exact hst' _ h1 h2
        · rw [List.prod_append, hp, hp', ← mul_assoc]
          exact hst _ h2 h3) hA (fun ρ hρ ↦ by
        rcases List.mem_append.1 hρ with h | h
        · rcases List.mem_append.1 h with h | h
          · exact hm ρ h
          · exact hm' ρ h
        · exact hm ρ h) (by simp only [List.length_append]; omega)
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  have hcover : ∑ σ ∈ quiet S l with σ * swap a b ∈ quiet S l, (f σ - f (σ * swap a b)) ^ 2 ≤
      ∑ k ∈ inner n l, ∑ σ ∈ {σ ∈ quiet S l | σ * swap a b ∈ quiet S l} with σ k ∉ S,
        (f σ - f (σ * swap a b)) ^ 2 := by
    simp only [sum_filter (fun σ : Perm (Fin n) ↦ σ _ ∉ S)]
    rw [sum_comm]
    refine sum_le_sum fun σ _ ↦ ?_
    obtain ⟨k, hk1, hk2⟩ : ∃ k ∈ inner n l, σ k ∉ S := by
      by_contra h
      push Not at h
      have := card_le_card_of_injOn σ h σ.injective.injOn
      omega
    refine le_trans (le_of_eq (if_pos hk2).symm)
      (single_le_sum (f := fun k ↦ if σ k ∉ S then (f σ - f (σ * swap a b)) ^ 2 else 0)
        (fun _ _ ↦ ?_) hk1)
    split_ifs <;> positivity
  refine hcover.trans ((sum_le_sum hk).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc : ((inner n l).card : ℝ) ≤ n := by
    exact_mod_cast le_trans (inner n l).card_le_univ (by simp)
  calc ((inner n l).card : ℝ) * (36 * (n : ℝ) ^ 2 * A)
      ≤ n * (36 * (n : ℝ) ^ 2 * A) := by gcongr
    _ = 36 * (n : ℝ) ^ 3 * A := by ring

/-- The places of the defects. -/
def places (S : Finset (Fin n)) (σ : Perm (Fin n)) : S → Fin n := fun s ↦ σ.symm s

/-- The arrangements with quiet ends and given places of the defects. -/
def fibre (S : Finset (Fin n)) (l : ℕ) (q : S → Fin n) : Finset (Perm (Fin n)) :=
  {σ ∈ quiet S l | places S σ = q}

theorem places_mul (σ π : Perm (Fin n)) :
    places S (σ * π) = fun s ↦ π.symm (places S σ s) := rfl

theorem mem_fibre {q : S → Fin n} {σ : Perm (Fin n)} :
    σ ∈ fibre S l q ↔ σ ∈ quiet S l ∧ places S σ = q :=
  mem_filter

theorem apply_of_mem_fibre {q : S → Fin n} {σ : Perm (Fin n)} (h : σ ∈ fibre S l q) (s : S) :
    σ (q s) = s := by
  rw [← (mem_fibre.1 h).2]
  exact σ.apply_symm_apply _

/-- One exchange is at most the sum over all of them. -/
theorem changeIn_le_sum_swaps (f : Perm (Fin n) → ℝ) (F : Finset (Perm (Fin n))) (i j : Fin n) :
    changeIn f F (swap i j) ≤ ∑ p : Fin n × Fin n, changeIn f F (swap p.1 p.2) := by
  have key : ∀ g : Fin n → Fin n → ℝ, (∀ a b, 0 ≤ g a b) →
      g i j ≤ ∑ p : Fin n × Fin n, g p.1 p.2 := fun g hg ↦
    single_le_sum (f := fun p : Fin n × Fin n ↦ g p.1 p.2) (fun p _ ↦ hg _ _) (mem_univ (i, j))
  exact key (fun a b ↦ changeIn f F (swap a b)) fun a b ↦ changeIn_nonneg f F _

set_option maxHeartbeats 1000000 in
/-- The variance inside a fibre: only signs move. -/
theorem fibre_variance_le (f : Perm (Fin n) → ℝ) (q : S → Fin n) :
    ∑ σ ∈ fibre S l q, (f σ - (∑ τ ∈ fibre S l q, f τ) / (fibre S l q).card) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ p : Fin n × Fin n, changeIn f (fibre S l q) (swap p.1 p.2) := by
  obtain ⟨F, hF⟩ : ∃ F, F = fibre S l q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ p : Fin n × Fin n, changeIn f F (swap p.1 p.2) := ⟨_, rfl⟩
  rw [← hF, ← hW]
  have hW0 : 0 ≤ W := hW ▸ sum_nonneg fun _ _ ↦ changeIn_nonneg _ _ _
  rcases F.eq_empty_or_nonempty with h | ⟨σ₀, hσ₀⟩
  · rw [h, sum_empty]
    positivity
  have hN : (0 : ℝ) < F.card := by exact_mod_cast card_pos.2 ⟨σ₀, hσ₀⟩
  set K : Finset (Perm (Fin n)) := {π | ∀ s, π (q s) = q s} with hK
  have hmul : ∀ σ ∈ F, ∀ π ∈ K, σ * π ∈ F := by
    intro σ hσ π hπ
    have hπ' : ∀ s, π (q s) = q s := (mem_filter.1 hπ).2
    have hσF : σ ∈ fibre S l q := hF ▸ hσ
    rw [hF]
    refine mem_fibre.2 ⟨mem_quiet.2 fun k hk ↦ ?_, ?_⟩
    · rw [Perm.mul_apply] at hk
      have e : π k = q ⟨_, hk⟩ := by
        refine σ.injective ?_
        rw [apply_of_mem_fibre hσF]
      have e' : k = q ⟨_, hk⟩ := π.injective (e.trans (hπ' _).symm)
      refine mem_quiet.1 (mem_fibre.1 hσF).1 k ?_
      have h3 := apply_of_mem_fibre hσF ⟨_, hk⟩
      rw [← e'] at h3
      rw [h3]
      exact hk
    · rw [places_mul, (mem_fibre.1 hσF).2]
      funext s
      rw [Equiv.symm_apply_eq]
      exact (hπ' s).symm
  have hdiv : ∀ σ ∈ F, ∀ τ ∈ F, σ⁻¹ * τ ∈ K := by
    intro σ hσ τ hτ
    refine mem_filter.2 ⟨mem_univ _, fun s ↦ ?_⟩
    rw [Perm.mul_apply, apply_of_mem_fibre (hF ▸ hτ), Perm.inv_eq_iff_eq, apply_of_mem_fibre (hF ▸ hσ)]
  have himg : ∀ σ ∈ F, K.image (σ * ·) = F := by
    intro σ hσ
    ext τ
    rw [mem_image]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact hmul σ hσ π hπ
    · exact fun hτ ↦ ⟨_, hdiv σ hσ τ hτ, mul_inv_cancel_left σ τ⟩
  have hcard : K.card = F.card := by
    conv_rhs => rw [← himg σ₀ hσ₀]
    rw [card_image_of_injective _ (mul_right_injective σ₀)]
  have hpairs : ∑ σ ∈ F, ∑ τ ∈ F, (f σ - f τ) ^ 2 =
      ∑ π ∈ K, ∑ σ ∈ F, (f σ - f (σ * π)) ^ 2 := by
    rw [sum_comm (s := K)]
    refine sum_congr rfl fun σ hσ ↦ ?_
    conv_lhs => rw [← himg σ hσ]
    rw [sum_image fun a _ b _ e ↦ mul_left_cancel e]
  have hπ : ∀ π ∈ K, ∑ σ ∈ F, (f σ - f (σ * π)) ^ 2 ≤ (n : ℝ) ^ 2 * W := by
    intro π hπ
    obtain ⟨w, hw, hp, hm⟩ := perm_eq_prod_support π
    have hwK : ∀ ρ ∈ w, ρ ∈ K := by
      intro ρ hρ
      obtain ⟨i, j, hi, hj, rfl⟩ := hm ρ hρ
      refine mem_filter.2 ⟨mem_univ _, fun s ↦ swap_apply_of_ne_of_ne ?_ ?_⟩
      · rintro rfl
        exact hi ((mem_filter.1 hπ).2 s)
      · rintro rfl
        exact hj ((mem_filter.1 hπ).2 s)
    have hstay : ∀ w' : List (Perm (Fin n)), (∀ ρ ∈ w', ρ ∈ K) → ∀ σ ∈ F, Stays F σ w' := by
      intro w'
      induction w' with
      | nil => exact fun _ σ hσ ↦ hσ
      | cons ρ w' ih =>
        intro h σ hσ
        exact ⟨hσ, ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)) _
          (hmul σ hσ ρ (h ρ List.mem_cons_self))⟩
    have hmv : ∀ ρ ∈ w, changeIn f F ρ ≤ W := by
      intro ρ hρ
      obtain ⟨i, j, -, -, e⟩ := hm ρ hρ
      rw [e, hW]
      exact changeIn_le_sum_swaps f F i j
    have h : ∑ σ ∈ F, (f σ - f (σ * w.prod)) ^ 2 ≤ (n : ℝ) ^ 2 * W :=
      sum_sq_le_word f F w F (hstay w hwK) hW0 hmv hw
    rwa [hp] at h
  refine (sum_sq_sub_mean_le F f).trans ?_
  rw [div_le_iff₀ hN, hpairs]
  refine (sum_le_sum hπ).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- Any injective choice of inner places is taken to any other by a permutation of the inner
places. -/
theorem exists_perm_inner (q q' : S → Fin n) (hq : Function.Injective q)
    (hq' : Function.Injective q') (h : ∀ s, q s ∈ inner n l) (h' : ∀ s, q' s ∈ inner n l) :
    ∃ π : Perm (Fin n), (∀ k ∉ inner n l, π k = k) ∧ ∀ s, π (q' s) = q s := by
  classical
  let r : S → {k // k ∈ inner n l} := fun s ↦ ⟨q s, h s⟩
  let r' : S → {k // k ∈ inner n l} := fun s ↦ ⟨q' s, h' s⟩
  have hr : Function.Injective r := fun a b e ↦ hq (congrArg Subtype.val e)
  have hr' : Function.Injective r' := fun a b e ↦ hq' (congrArg Subtype.val e)
  let e : {x // x ∈ Set.range r'} ≃ {x // x ∈ Set.range r} :=
    (Equiv.ofInjective r' hr').symm.trans (Equiv.ofInjective r hr)
  refine ⟨Perm.ofSubtype e.extendSubtype, fun k hk ↦
    Perm.ofSubtype_apply_of_not_mem _ hk, fun s ↦ ?_⟩
  have hmem : r' s ∈ Set.range r' := ⟨s, rfl⟩
  have h1 : e.extendSubtype (r' s) = r s := by
    rw [e.extendSubtype_apply_of_mem _ hmem]
    have : (Equiv.ofInjective r' hr').symm ⟨r' s, hmem⟩ = s :=
      Equiv.ofInjective_symm_apply hr' s
    simp [e, this]
  rw [show q' s = ((r' s : {k // k ∈ inner n l}) : Fin n) from rfl,
    Perm.ofSubtype_apply_coe, h1]

set_option maxHeartbeats 2000000 in
/-- **Arrangements with quiet ends.** -/
theorem variance_le_quiet (hS : S.card < (inner n l).card) (f : Perm (Fin n) → ℝ) :
    ∑ σ ∈ quiet S l, (f σ - (∑ τ ∈ quiet S l, f τ) / (quiet S l).card) ^ 2 ≤
      72 * (n : ℝ) ^ 7 * ∑ p ∈ adjacent n, changeIn f (quiet S l) (swap p.1 p.2) := by
  set O := quiet S l with hO
  set A := ∑ p ∈ adjacent n, changeIn f O (swap p.1 p.2) with hAdef
  have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ changeIn_nonneg _ _ _
  set B := 36 * (n : ℝ) ^ 3 * A with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ a b : Fin n, changeIn f O (swap a b) ≤ B := fun a b ↦
    changeIn_swap_le hS f hA (fun p hp ↦ single_le_sum
      (f := fun p : Fin n × Fin n ↦ changeIn f O (swap p.1 p.2))
      (fun _ _ ↦ changeIn_nonneg _ _ _) hp) a b
  rcases O.eq_empty_or_nonempty with h | ⟨σ₀, hσ₀⟩
  · rw [h, sum_empty]
    positivity
  have hn : (1 : ℝ) ≤ n := by
    have : 0 < (inner n l).card := by omega
    obtain ⟨k, _⟩ := card_pos.1 this
    exact_mod_cast (show 1 ≤ n by have := k.isLt; omega)
  have hOcard : (0 : ℝ) < O.card := by exact_mod_cast card_pos.2 ⟨σ₀, hσ₀⟩
  set M := (∑ τ ∈ O, f τ) / O.card with hM
  set X := O.image (places S) with hX
  set m : (S → Fin n) → ℝ := fun q ↦ (∑ τ ∈ fibre S l q, f τ) / (fibre S l q).card with hm
  have hsplit : ∀ g : Perm (Fin n) → ℝ, ∑ q ∈ X, ∑ σ ∈ fibre S l q, g σ = ∑ σ ∈ O, g σ :=
    fun g ↦ sum_fiberwise_of_maps_to (fun σ hσ ↦ mem_image_of_mem _ hσ) g
  set G : Finset (Perm (Fin n)) := {π | ∀ k ∉ inner n l, π k = k} with hG
  have hGin : ∀ π ∈ G, ∀ k, π k ∈ inner n l ↔ k ∈ inner n l := by
    intro π hπ k
    have hfix := (mem_filter.1 hπ).2
    constructor
    · intro h
      by_contra hk
      exact hk (hfix k hk ▸ h)
    · intro h
      by_contra hk
      have e := π.injective (hfix _ hk)
      exact hk (e.symm ▸ h)
  have hGO : ∀ π ∈ G, ∀ σ ∈ O, σ * π ∈ O := by
    intro π hπ σ hσ
    refine mem_quiet.2 fun k hk ↦ (hGin π hπ k).1 (mem_quiet.1 hσ _ ?_)
    rwa [Perm.mul_apply] at hk
  have hGinv : ∀ π ∈ G, π⁻¹ ∈ G := by
    intro π hπ
    refine mem_filter.2 ⟨mem_univ _, fun k hk ↦ ?_⟩
    rw [Perm.inv_eq_iff_eq]
    exact ((mem_filter.1 hπ).2 k hk).symm
  have hGmul : ∀ π ∈ G, ∀ π' ∈ G, π * π' ∈ G := by
    intro π hπ π' hπ'
    refine mem_filter.2 ⟨mem_univ _, fun k hk ↦ ?_⟩
    rw [Perm.mul_apply, (mem_filter.1 hπ').2 k hk, (mem_filter.1 hπ).2 k hk]
  have hG1 : (1 : Perm (Fin n)) ∈ G := mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩
  have hGcard : (0 : ℝ) < G.card := by exact_mod_cast card_pos.2 ⟨1, hG1⟩
  -- the action on the places
  set act : Perm (Fin n) → (S → Fin n) → (S → Fin n) := fun π q s ↦ π.symm (q s) with hact
  have hfib : ∀ π ∈ G, ∀ q, (fibre S l q).image (· * π) = fibre S l (act π q) := by
    intro π hπ q
    ext τ
    rw [mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine mem_fibre.2 ⟨hGO π hπ σ (mem_fibre.1 hσ).1, ?_⟩
      rw [places_mul, (mem_fibre.1 hσ).2]
    · intro hτ
      refine ⟨τ * π⁻¹, mem_fibre.2 ⟨hGO _ (hGinv π hπ) τ (mem_fibre.1 hτ).1, ?_⟩,
        inv_mul_cancel_right τ π⟩
      rw [places_mul, (mem_fibre.1 hτ).2]
      funext s
      rw [Equiv.symm_apply_eq]
      rfl
  have hXmem : ∀ q ∈ X, Function.Injective q ∧ ∀ s, q s ∈ inner n l := by
    intro q hq
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hq
    refine ⟨fun a b e ↦ Subtype.ext (σ.symm.injective e), fun s ↦ ?_⟩
    refine mem_quiet.1 hσ _ ?_
    unfold places
    rw [σ.apply_symm_apply]
    exact s.2
  have htrans : ∀ q ∈ X, ∀ q' ∈ X, ∃ π ∈ G, act π q = q' := by
    intro q hq q' hq'
    obtain ⟨π, h1, h2⟩ := exists_perm_inner q q' (hXmem q hq).1 (hXmem q' hq').1
      (hXmem q hq).2 (hXmem q' hq').2
    refine ⟨π, mem_filter.2 ⟨mem_univ _, h1⟩, funext fun s ↦ ?_⟩
    change π.symm (q s) = q' s
    rw [Equiv.symm_apply_eq, h2]
  have hactX : ∀ π ∈ G, ∀ q ∈ X, act π q ∈ X := by
    intro π hπ q hq
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hq
    exact mem_image.2 ⟨σ * π, hGO π hπ σ hσ, places_mul σ π⟩
  have hcardfib : ∀ q ∈ X, ∀ q' ∈ X, (fibre S l q').card = (fibre S l q).card := by
    intro q hq q' hq'
    obtain ⟨π, hπ, rfl⟩ := htrans q hq q' hq'
    rw [← hfib π hπ q, card_image_of_injective _ (mul_left_injective π)]
  have hq0 : places S σ₀ ∈ X := mem_image_of_mem _ hσ₀
  set c := (fibre S l (places S σ₀)).card with hc
  have hcpos : (0 : ℝ) < c := by
    exact_mod_cast card_pos.2 ⟨σ₀, mem_fibre.2 ⟨hσ₀, rfl⟩⟩
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast card_pos.2 ⟨_, hq0⟩
  have hfc : ∀ q ∈ X, (fibre S l q).card = c := fun q hq ↦ hcardfib _ hq0 q hq
  have hsumf : ∀ q ∈ X, ∑ τ ∈ fibre S l q, f τ = c * m q := by
    intro q hq
    simp only [hm, hfc q hq]
    field_simp
  have hOX : (O.card : ℝ) = X.card * c := by
    have h := hsplit fun _ ↦ (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h, sum_congr rfl fun q hq ↦ by rw [hfc q hq], sum_const, nsmul_eq_mul]
  have hMm : M = (∑ q ∈ X, m q) / X.card := by
    rw [hM, ← hsplit f, sum_congr rfl hsumf, ← mul_sum, hOX]
    field_simp
  -- split the variance
  have hdecomp : ∑ σ ∈ O, (f σ - M) ^ 2 =
      ∑ q ∈ X, ∑ σ ∈ fibre S l q, (f σ - m q) ^ 2 + c * ∑ q ∈ X, (m q - M) ^ 2 := by
    rw [← hsplit, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    have h0 : ∑ σ ∈ fibre S l q, (f σ - m q) = 0 := by
      rw [sum_sub_distrib, hsumf q hq, sum_const, hfc q hq, nsmul_eq_mul, sub_self]
    have e : ∀ σ, (f σ - M) ^ 2 =
        (f σ - m q) ^ 2 + 2 * (m q - M) * (f σ - m q) + (m q - M) ^ 2 := fun σ ↦ by ring
    rw [sum_congr rfl fun σ _ ↦ e σ, sum_add_distrib, sum_add_distrib, ← mul_sum, h0,
      sum_const, hfc q hq, nsmul_eq_mul]
    ring
  -- first part
  have h1 : ∑ q ∈ X, ∑ σ ∈ fibre S l q, (f σ - m q) ^ 2 ≤ (n : ℝ) ^ 4 * B := by
    refine (sum_le_sum fun q _ ↦ fibre_variance_le f q).trans ?_
    rw [← mul_sum, sum_comm]
    have h : ∀ p : Fin n × Fin n,
        ∑ q ∈ X, changeIn f (fibre S l q) (swap p.1 p.2) ≤ B := by
      intro p
      refine le_trans ?_ (hB p.1 p.2)
      unfold changeIn
      rw [sum_filter, ← hsplit]
      refine sum_le_sum fun q _ ↦ ?_
      rw [sum_filter]
      refine sum_le_sum fun σ _ ↦ ?_
      split_ifs with a b
      · exact le_rfl
      · exact absurd (mem_fibre.1 a).1 b
      · exact sq_nonneg _
      · exact le_rfl
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ h p) (by positivity)).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- second part: the means of the fibres
  have h2 : c * ∑ q ∈ X, (m q - M) ^ 2 ≤ (n : ℝ) ^ 2 * B := by
    have hcount : ∀ q ∈ X, ∀ g : (S → Fin n) → ℝ,
        ∑ π ∈ G, g (act π q) = (G.card : ℝ) / X.card * ∑ q' ∈ X, g q' := by
      intro q hq g
      set N : (S → Fin n) → ℕ := fun q' ↦ {π ∈ G | act π q = q'}.card with hN
      have hle : ∀ q' ∈ X, ∀ q'' ∈ X, N q' ≤ N q'' := by
        intro q' hq' q'' hq''
        obtain ⟨π₁, hπ₁, e⟩ := htrans q' hq' q'' hq''
        refine card_le_card_of_injOn (· * π₁) (fun π hπ ↦ ?_)
          (mul_left_injective π₁).injOn
        rw [mem_coe, mem_filter] at hπ ⊢
        refine ⟨hGmul _ hπ.1 _ hπ₁, ?_⟩
        rw [← e, ← hπ.2]
        rfl
      have hfibsum : ∀ g : (S → Fin n) → ℝ,
          ∑ π ∈ G, g (act π q) = ∑ q' ∈ X, (N q' : ℝ) * g q' := by
        intro g
        rw [← sum_fiberwise_of_maps_to (g := fun π ↦ act π q) (t := X)
          fun π hπ ↦ hactX π hπ q hq]
        refine sum_congr rfl fun q' _ ↦ ?_
        rw [sum_congr rfl fun π hπ ↦ by rw [(mem_filter.1 hπ).2], sum_const, nsmul_eq_mul]
      have hconst : ∀ q' ∈ X, (N q' : ℝ) = G.card / X.card := by
        intro q' hq'
        have h := hfibsum fun _ ↦ 1
        simp only [sum_const, nsmul_eq_mul, mul_one] at h
        rw [sum_congr rfl fun q'' hq'' ↦ by
          rw [le_antisymm (hle q'' hq'' q' hq') (hle q' hq' q'' hq'')], sum_const,
          nsmul_eq_mul] at h
        rw [h]
        field_simp
      rw [hfibsum, mul_sum]
      exact sum_congr rfl fun q' hq' ↦ by rw [hconst q' hq']
    have hpair : ∑ q ∈ X, (m q - M) ^ 2 ≤
        (∑ π ∈ G, ∑ q ∈ X, (m q - m (act π q)) ^ 2) / G.card := by
      have h := sum_sq_sub_mean_le X m
      rw [← hMm] at h
      refine h.trans (le_of_eq ?_)
      rw [sum_comm (s := G), sum_congr rfl fun q hq ↦ hcount q hq fun q' ↦ (m q - m q') ^ 2,
        ← mul_sum]
      field_simp
    have hπ : ∀ π ∈ G, c * ∑ q ∈ X, (m q - m (act π q)) ^ 2 ≤ (n : ℝ) ^ 2 * B := by
      intro π hπ
      have hq : ∀ q ∈ X, c * (m q - m (act π q)) ^ 2 ≤
          ∑ σ ∈ fibre S l q, (f σ - f (σ * π)) ^ 2 := by
        intro q hq
        have e : ∑ σ ∈ fibre S l q, (f σ - f (σ * π)) = c * (m q - m (act π q)) := by
          have h' : ∑ σ ∈ fibre S l q, f (σ * π) = ∑ τ ∈ fibre S l (act π q), f τ := by
            rw [← hfib π hπ q, sum_image fun a _ b _ e ↦ mul_right_cancel e]
          rw [sum_sub_distrib, h', hsumf q hq, hsumf _ (hactX π hπ q hq), mul_sub]
        have h := sq_sum_le_card_mul_sum_sq (s := fibre S l q)
          (f := fun σ ↦ f σ - f (σ * π))
        rw [e, hfc q hq, mul_pow, sq (c : ℝ), mul_assoc] at h
        exact le_of_mul_le_mul_left h hcpos
      rw [mul_sum]
      refine (sum_le_sum hq).trans ?_
      rw [hsplit fun σ ↦ (f σ - f (σ * π)) ^ 2]
      obtain ⟨w, hw, hp, hmw⟩ := perm_eq_prod_support π
      have hfix := (mem_filter.1 hπ).2
      have hin : ∀ k, π k ≠ k → k ∈ inner n l := fun k hk ↦ by
        by_contra c
        exact hk (hfix k c)
      have hwG : ∀ ρ ∈ w, ρ ∈ G := by
        intro ρ hρ
        obtain ⟨i, j, hi, hj, rfl⟩ := hmw ρ hρ
        refine mem_filter.2 ⟨mem_univ _, fun k hk ↦ swap_apply_of_ne_of_ne ?_ ?_⟩
        · rintro rfl
          exact hk (hin _ hi)
        · rintro rfl
          exact hk (hin _ hj)
      have hstay : ∀ w' : List (Perm (Fin n)), (∀ ρ ∈ w', ρ ∈ G) → ∀ σ ∈ O, Stays O σ w' := by
        intro w'
        induction w' with
        | nil => exact fun _ σ hσ ↦ hσ
        | cons ρ w' ih =>
          intro h σ hσ
          exact ⟨hσ, ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)) _
            (hGO ρ (h ρ List.mem_cons_self) σ hσ)⟩
      have h := sum_sq_le_word f O w O (hstay w hwG) hB0 (fun ρ hρ ↦ by
        obtain ⟨i, j, _, _, rfl⟩ := hmw ρ hρ
        exact hB i j) hw
      rwa [hp] at h
    refine (mul_le_mul_of_nonneg_left hpair hcpos.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hGcard, mul_sum]
    refine (sum_le_sum hπ).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hdecomp]
  refine (add_le_add h1 h2).trans ?_
  have h24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  calc (n : ℝ) ^ 4 * B + (n : ℝ) ^ 2 * B ≤ (n : ℝ) ^ 4 * B + (n : ℝ) ^ 4 * B := by
        gcongr
    _ = 72 * (n : ℝ) ^ 7 * A := by
        rw [hBdef]
        ring

end

end ColdIsing.Words
