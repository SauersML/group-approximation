/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Common beginnings in a free group

`gp u v` is the length of the longest common beginning of the reduced words `u` and `v`. All that is
used about free groups later on is in this file: the formula
`|u⁻¹ v| + 2 gp u v = |u| + |v|` and the inequality `min (gp u v) (gp v w) ≤ gp u w`.
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

/-- The free group on two generators. -/
abbrev F := FreeGroup Bool

section Lists

variable {α : Type*} [DecidableEq α]

/-- The length of the longest common beginning of two lists. -/
def cpl : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: l, b :: m => if a = b then cpl l m + 1 else 0

lemma cpl_nil_left (m : List α) : cpl [] m = 0 := by
  cases m <;> rfl

lemma cpl_nil_right (l : List α) : cpl l [] = 0 := by
  cases l <;> rfl

lemma cpl_cons_cons (a b : α) (l m : List α) :
    cpl (a :: l) (b :: m) = if a = b then cpl l m + 1 else 0 := rfl

lemma cpl_comm : ∀ l m : List α, cpl l m = cpl m l
  | [], m => by rw [cpl_nil_left, cpl_nil_right]
  | a :: l, [] => by rw [cpl_nil_left, cpl_nil_right]
  | a :: l, b :: m => by
    rw [cpl_cons_cons, cpl_cons_cons, cpl_comm l m]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma cpl_le_length_left : ∀ l m : List α, cpl l m ≤ l.length
  | [], m => by rw [cpl_nil_left]; exact Nat.zero_le _
  | a :: l, [] => by rw [cpl_nil_right]; exact Nat.zero_le _
  | a :: l, b :: m => by
    have h := cpl_le_length_left l m
    rw [cpl_cons_cons, List.length_cons]
    split_ifs <;> omega

lemma min_cpl_le : ∀ l m n : List α, min (cpl l m) (cpl m n) ≤ cpl l n
  | [], m, n => by rw [cpl_nil_left, Nat.zero_min]; exact Nat.zero_le _
  | a :: l, [], n => by rw [cpl_nil_right, Nat.zero_min]; exact Nat.zero_le _
  | a :: l, b :: m, [] => by rw [cpl_nil_right, Nat.min_zero]; exact Nat.zero_le _
  | a :: l, b :: m, c :: n => by
    have h := min_cpl_le l m n
    rw [cpl_cons_cons, cpl_cons_cons, cpl_cons_cons]
    by_cases h1 : a = b
    · by_cases h2 : b = c
      · rw [if_pos h1, if_pos h2, if_pos (h1.trans h2)]
        omega
      · rw [if_neg h2, Nat.min_zero]
        exact Nat.zero_le _
    · rw [if_neg h1, Nat.zero_min]
      exact Nat.zero_le _

lemma cpl_append_append (p l m : List α) : cpl (p ++ l) (p ++ m) = p.length + cpl l m := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.cons_append, List.cons_append, cpl_cons_cons, if_pos rfl, ih, List.length_cons]
    omega

lemma cpl_append_self (p m : List α) : cpl p (p ++ m) = p.length := by
  have h := cpl_append_append p [] m
  rwa [List.append_nil, cpl_nil_left, Nat.add_zero] at h

/-- Two lists that differ at the place `n` have a common beginning of length at most `n`. -/
lemma cpl_le_of_getElem?_ne : ∀ (l m : List α) (n : ℕ), l[n]? ≠ m[n]? → cpl l m ≤ n
  | [], m, n, _ => by rw [cpl_nil_left]; exact Nat.zero_le _
  | a :: l, [], n, _ => by rw [cpl_nil_right]; exact Nat.zero_le _
  | a :: l, b :: m, 0, h => by
    have hab : a ≠ b := by
      intro hab
      exact h (by simp [hab])
    rw [cpl_cons_cons, if_neg hab]
  | a :: l, b :: m, n + 1, h => by
    have h1 := cpl_le_of_getElem?_ne l m n (by simpa using h)
    rw [cpl_cons_cons]
    split_ifs <;> omega

lemma exists_split : ∀ l m : List α, ∃ p l' m', l = p ++ l' ∧ m = p ++ m' ∧ p.length = cpl l m ∧
    ∀ x ∈ l'.head?, ∀ y ∈ m'.head?, x ≠ y
  | [], m => ⟨[], [], m, rfl, rfl, by simp [cpl_nil_left], by simp⟩
  | a :: l, [] => ⟨[], a :: l, [], rfl, rfl, by simp [cpl_nil_right], by simp⟩
  | a :: l, b :: m => by
    by_cases h : a = b
    · obtain ⟨p, l', m', h1, h2, h3, h4⟩ := exists_split l m
      refine ⟨a :: p, l', m', ?_, ?_, ?_, h4⟩
      · rw [List.cons_append, ← h1]
      · rw [List.cons_append, ← h2, h]
      · rw [List.length_cons, h3, cpl_cons_cons, if_pos h]
    · refine ⟨[], a :: l, b :: m, rfl, rfl, ?_, ?_⟩
      · simp [cpl_cons_cons, h]
      · intro x hx y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        rw [← hx, ← hy]
        exact h

end Lists

/-- The length of the longest common beginning of the reduced words of `u` and `v`. -/
def gp (u v : F) : ℕ := cpl u.toWord v.toWord

lemma norm_def (u : F) : u.norm = u.toWord.length := rfl

lemma gp_comm (u v : F) : gp u v = gp v u := cpl_comm _ _

lemma gp_le_left (u v : F) : gp u v ≤ u.norm := cpl_le_length_left _ _

lemma gp_le_right (u v : F) : gp u v ≤ v.norm := by
  rw [gp_comm]
  exact gp_le_left v u

lemma gp_self (u : F) : gp u u = u.norm := by
  have h := cpl_append_self u.toWord []
  rw [List.append_nil] at h
  exact h

lemma min_gp_le (u v w : F) : min (gp u v) (gp v w) ≤ gp u w := min_cpl_le _ _ _

lemma gp_one_left (u : F) : gp 1 u = 0 := by
  have h := gp_le_left 1 u
  rw [FreeGroup.norm_one] at h
  omega

lemma isReduced_invRev {L : List (Bool × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isReduced_iff_reduce_eq] at h ⊢
  rw [FreeGroup.reduce_invRev, h]

lemma norm_mk {L : List (Bool × Bool)} (h : FreeGroup.IsReduced L) :
    (FreeGroup.mk L : F).norm = L.length := by
  rw [norm_def, FreeGroup.toWord_mk, h.reduce_eq]

lemma toWord_mk_of_isReduced {L : List (Bool × Bool)} (h : FreeGroup.IsReduced L) :
    (FreeGroup.mk L : F).toWord = L := by
  rw [FreeGroup.toWord_mk, h.reduce_eq]

/-- The distance of `u` and `v` in the tree of the free group. -/
lemma norm_inv_mul (u v : F) : (u⁻¹ * v).norm + 2 * gp u v = u.norm + v.norm := by
  obtain ⟨p, l, m, hl, hm, hp, hne⟩ := exists_split u.toWord v.toWord
  have hu : u = FreeGroup.mk (p ++ l) := by rw [← hl, FreeGroup.mk_toWord]
  have hv : v = FreeGroup.mk (p ++ m) := by rw [← hm, FreeGroup.mk_toWord]
  have h1 : u⁻¹ * v = FreeGroup.mk (FreeGroup.invRev l ++ m) := by
    have e1 : (FreeGroup.mk (p ++ l) : F) = FreeGroup.mk p * FreeGroup.mk l :=
      FreeGroup.mul_mk.symm
    have e2 : (FreeGroup.mk (p ++ m) : F) = FreeGroup.mk p * FreeGroup.mk m :=
      FreeGroup.mul_mk.symm
    have e3 : (FreeGroup.mk (FreeGroup.invRev l ++ m) : F) =
        (FreeGroup.mk l)⁻¹ * FreeGroup.mk m := by
      rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
    rw [e3, hu, hv, e1, e2]
    group
  have hrl : FreeGroup.IsReduced l := by
    have h : FreeGroup.IsReduced u.toWord := FreeGroup.isReduced_toWord
    rw [hl] at h
    exact h.infix (List.suffix_append p l).isInfix
  have hrm : FreeGroup.IsReduced m := by
    have h : FreeGroup.IsReduced v.toWord := FreeGroup.isReduced_toWord
    rw [hm] at h
    exact h.infix (List.suffix_append p m).isInfix
  have h2 : FreeGroup.IsReduced (FreeGroup.invRev l ++ m) := by
    refine List.IsChain.append (isReduced_invRev hrl) hrm ?_
    intro x hx y hy h
    cases l with
    | nil => simp [FreeGroup.invRev] at hx
    | cons a l' =>
      cases m with
      | nil => simp at hy
      | cons b m' =>
        have hab : a ≠ b := hne a (by simp) b (by simp)
        have hx' : (a.1, !a.2) = x := by simpa [FreeGroup.invRev] using hx
        have hy' : b = y := by simpa using hy
        subst hx' hy'
        rcases a with ⟨i, s⟩
        rcases b with ⟨j, t⟩
        have hij : i = j := h
        subst hij
        revert hab
        cases s <;> cases t <;> simp
  have h3 : (u⁻¹ * v).norm = l.length + m.length := by
    rw [h1, norm_mk h2, List.length_append, FreeGroup.invRev_length]
  have h4 : u.norm = p.length + l.length := by rw [norm_def, hl, List.length_append]
  have h5 : v.norm = p.length + m.length := by rw [norm_def, hm, List.length_append]
  have h6 : gp u v = p.length := hp.symm
  omega

/-- Each element has a beginning of each smaller length. -/
lemma exists_prefix (h : F) (k : ℕ) (hk : k ≤ h.norm) : ∃ u : F, u.norm = k ∧ gp u h = k := by
  have hr : FreeGroup.IsReduced (h.toWord.take k) :=
    FreeGroup.isReduced_toWord.infix (List.take_prefix k h.toWord).isInfix
  have hlen : (h.toWord.take k).length = k := by
    rw [List.length_take]
    exact min_eq_left hk
  refine ⟨FreeGroup.mk (h.toWord.take k), by rw [norm_mk hr, hlen], ?_⟩
  have h1 := cpl_append_self (h.toWord.take k) (h.toWord.drop k)
  rw [List.take_append_drop, hlen] at h1
  rw [gp, toWord_mk_of_isReduced hr, h1]

/-- `canc g p` letters of `p` are cancelled in the product `g * p`. -/
def canc (g p : F) : ℕ := gp g⁻¹ p

lemma norm_mul (g p : F) : (g * p).norm + 2 * canc g p = g.norm + p.norm := by
  have h := norm_inv_mul g⁻¹ p
  rwa [inv_inv, FreeGroup.norm_inv_eq] at h

lemma norm_mul' (g p : F) : p.norm + 2 * gp g (g * p) = g.norm + (g * p).norm := by
  have h := norm_inv_mul g (g * p)
  rwa [inv_mul_cancel_left] at h

/-- The part of `p` that is not cancelled in `g * p` is the common end of `g * p` and `p`. -/
lemma gp_inv_add_canc (g p : F) : gp (g * p)⁻¹ p⁻¹ + canc g p = p.norm := by
  have h1 := norm_inv_mul (g * p)⁻¹ p⁻¹
  have h2 := norm_mul g p
  have h3 : ((g * p)⁻¹)⁻¹ * p⁻¹ = g := by group
  rw [h3, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at h1
  omega

lemma canc_one_left (p : F) : canc 1 p = 0 := by
  rw [canc, inv_one, gp_one_left]

/-- There are finitely many elements of bounded length. -/
lemma finite_norm_le (n : ℕ) : {g : F | g.norm ≤ n}.Finite := by
  have h : {l : List (Bool × Bool) | l.length ≤ n}.Finite := List.finite_length_le _ n
  have h2 := Set.Finite.preimage (f := FreeGroup.toWord) FreeGroup.toWord_injective.injOn h
  exact h2

instance : Countable F := FreeGroup.toWord_injective.countable

instance : Infinite F := Infinite.of_surjective _ (FreeGroup.norm_surjective (α := Bool))

end NeverBoundedRetreatDepth
