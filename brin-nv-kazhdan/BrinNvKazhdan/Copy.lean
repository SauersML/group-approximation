/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Cells
public import BrinNvKazhdan.Words

/-!
# Cheap copies: running an element behind all addresses at once

From here on there are at least two tapes, `Cube (n + 2)`. Tape `0` carries addresses, tape `1` is the store, and all
other tapes go along.

* `shift` moves the first letter of tape `0` to the front of tape `1`;
* `deep m s` runs `s` behind all `2 ^ m` words of length `m` on tape `0` at once;
* `prod_behind`: it is the product of the copies of `s` behind the single words, in any order;
* `exists_copy`: `deep m s = a ^ m * b ^ m * s * c ^ m * d ^ m` for all `m`, with four elements that depend on `s`
  alone and are built from copies of `shift`.

So `deep m s`, a product of `2 ^ m` commuting copies, is a word of length `O(m + 1)` in any generators
(`exists_deep_wordLE`). The identity is checked on addresses. Take a brick `p` on which `s` replaces `p` by `a`, a
word `c` such that `a c` has a fixed length `L` on tape `0`, and a word `i` of length `m`. On the brick with `i p c`
on tape `0` the five factors do the following: put `i`, reversed, behind `p` on tape `1`; bring it back behind `p c`
on tape `0`; apply `s`; move it from behind the `L` letters `a c` to the front of tape `1`; bring it to the front of
tape `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

noncomputable section

variable {n : ℕ}

/-! ### The two distinguished tapes -/

/-- The address with the word `w` on tape `0` and nothing on the others. -/
def first (w : List Bool) : Address (n + 2) := one 0 w

/-- The address with the word `w` on tape `1` and nothing on the others. -/
def second (w : List Bool) : Address (n + 2) := one 1 w

theorem first_zero (w : List Bool) : (first w : Address (n + 2)) 0 = w := one_self 0 w

theorem first_of_ne {j : Fin (n + 2)} (h : j ≠ 0) (w : List Bool) : first w j = [] := one_of_ne h w

theorem second_one (w : List Bool) : (second w : Address (n + 2)) 1 = w := one_self 1 w

theorem second_of_ne {j : Fin (n + 2)} (h : j ≠ 1) (w : List Bool) : second w j = [] := one_of_ne h w

theorem tape_one_ne_zero : (1 : Fin (n + 2)) ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  simp at h1

theorem tape_zero_ne_one : (0 : Fin (n + 2)) ≠ 1 := tape_one_ne_zero.symm

theorem first_append (v w : List Bool) : (first v ++ first w : Address (n + 2)) = first (v ++ w) :=
  one_append 0 v w

theorem length_first (w : List Bool) (j : Fin (n + 2)) :
    (first w j).length = if j = 0 then w.length else 0 := length_one 0 w j

theorem disjoint_first {v w : List Bool} (h : Apart v w) :
    Disjoint (brick (first v : Address (n + 2))) (brick (first w)) := disjoint_one 0 h

/-- Two addresses are equal when they agree on tape `0`, on tape `1` and on all others. -/
theorem address_ext {p q : Address (n + 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h : ∀ j, j ≠ 0 → j ≠ 1 → p j = q j) : p = q := by
  funext j
  by_cases hj0 : j = 0
  · rw [hj0, h0]
  · by_cases hj1 : j = 1
    · rw [hj1, h1]
    · exact h j hj0 hj1

/-- Words on different tapes can be written in either order. -/
theorem second_append_first (v w : List Bool) :
    (second v ++ first w : Address (n + 2)) = first w ++ second v := by
  refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
  · rw [append_apply, append_apply, first_zero, second_of_ne tape_zero_ne_one, List.nil_append,
      List.append_nil]
  · rw [append_apply, append_apply, second_one, first_of_ne tape_one_ne_zero, List.nil_append,
      List.append_nil]
  · rw [append_apply, append_apply, first_of_ne h0, second_of_ne h1]

/-! ### The shift -/

/-- Move the first letter of tape `0` to the front of tape `1`. -/
def shiftFun (x : Cube (n + 2)) : Cube (n + 2) := fun j ↦
  if j = 0 then fun k ↦ x 0 (k + 1) else if j = 1 then prepend [x 0 0] (x 1) else x j

/-- Move the first letter of tape `1` to the front of tape `0`. -/
def unshiftFun (x : Cube (n + 2)) : Cube (n + 2) := fun j ↦
  if j = 0 then prepend [x 1 0] (x 0) else if j = 1 then fun k ↦ x 1 (k + 1) else x j

theorem shiftFun_zero (x : Cube (n + 2)) : shiftFun x 0 = fun k ↦ x 0 (k + 1) := ite_eq_left rfl

theorem shiftFun_one (x : Cube (n + 2)) : shiftFun x 1 = prepend [x 0 0] (x 1) :=
  (ite_eq_right tape_one_ne_zero).trans (ite_eq_left rfl)

theorem shiftFun_of_ne {j : Fin (n + 2)} (h0 : j ≠ 0) (h1 : j ≠ 1) (x : Cube (n + 2)) :
    shiftFun x j = x j :=
  (ite_eq_right h0).trans (ite_eq_right h1)

theorem unshiftFun_zero (x : Cube (n + 2)) : unshiftFun x 0 = prepend [x 1 0] (x 0) := ite_eq_left rfl

theorem unshiftFun_one (x : Cube (n + 2)) : unshiftFun x 1 = fun k ↦ x 1 (k + 1) :=
  (ite_eq_right tape_one_ne_zero).trans (ite_eq_left rfl)

theorem unshiftFun_of_ne {j : Fin (n + 2)} (h0 : j ≠ 0) (h1 : j ≠ 1) (x : Cube (n + 2)) :
    unshiftFun x j = x j :=
  (ite_eq_right h0).trans (ite_eq_right h1)

theorem prepend_singleton_zero (c : Bool) (x : Tape) : prepend [c] x 0 = c := by
  have h : 0 < [c].length := by
    rw [List.length_singleton]
    exact Nat.zero_lt_one
  exact (prepend_of_lt [c] x h).trans rfl

theorem prepend_singleton_succ (c : Bool) (x : Tape) (k : ℕ) : prepend [c] x (k + 1) = x k := by
  have h : ¬ k + 1 < [c].length := by
    rw [List.length_singleton]
    omega
  rw [prepend_of_not_lt [c] x h, List.length_singleton, Nat.add_sub_cancel]

theorem shiftFun_fill (c : Bool) (u : Cube (n + 2)) :
    shiftFun (fill (first [c]) u) = fill (second [c]) u := by
  have e0 : fill (first [c]) u 0 = prepend [c] (u 0) := fill_one_self 0 [c] u
  have e : ∀ j, j ≠ 0 → fill (first [c]) u j = u j := fun j h ↦ fill_one_of_ne h [c] u
  have f1 : fill (second [c]) u 1 = prepend [c] (u 1) := fill_one_self 1 [c] u
  have f : ∀ j, j ≠ 1 → fill (second [c]) u j = u j := fun j h ↦ fill_one_of_ne h [c] u
  funext j
  by_cases h0 : j = 0
  · rw [h0, shiftFun_zero, f 0 tape_zero_ne_one]
    funext k
    rw [e0]
    exact prepend_singleton_succ c (u 0) k
  · by_cases h1 : j = 1
    · rw [h1, shiftFun_one, e0, e 1 tape_one_ne_zero, prepend_singleton_zero, f1]
    · rw [shiftFun_of_ne h0 h1, e j h0, f j h1]

theorem unshiftFun_fill (c : Bool) (u : Cube (n + 2)) :
    unshiftFun (fill (second [c]) u) = fill (first [c]) u := by
  have e0 : fill (first [c]) u 0 = prepend [c] (u 0) := fill_one_self 0 [c] u
  have e : ∀ j, j ≠ 0 → fill (first [c]) u j = u j := fun j h ↦ fill_one_of_ne h [c] u
  have f1 : fill (second [c]) u 1 = prepend [c] (u 1) := fill_one_self 1 [c] u
  have f : ∀ j, j ≠ 1 → fill (second [c]) u j = u j := fun j h ↦ fill_one_of_ne h [c] u
  funext j
  by_cases h0 : j = 0
  · rw [h0, unshiftFun_zero, f1, f 0 tape_zero_ne_one, prepend_singleton_zero, e0]
  · by_cases h1 : j = 1
    · rw [h1, unshiftFun_one, e 1 tape_one_ne_zero]
      funext k
      rw [f1]
      exact prepend_singleton_succ c (u 1) k
    · rw [unshiftFun_of_ne h0 h1, e j h0, f j h1]

theorem exists_fill_letter (i : Fin n) (x : Cube n) :
    ∃ (c : Bool) (u : Cube n), x = fill (one i [c]) u := by
  obtain ⟨w, u, hw, hx⟩ := exists_fill_one i 1 x
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
  exact ⟨c, u, hx⟩

/-- The shift as a permutation. -/
def shiftPerm : Equiv.Perm (Cube (n + 2)) where
  toFun := shiftFun
  invFun := unshiftFun
  left_inv x := by
    obtain ⟨c, u, hx⟩ := exists_fill_letter 0 x
    rw [hx]
    exact (congrArg unshiftFun (shiftFun_fill c u)).trans (unshiftFun_fill c u)
  right_inv x := by
    obtain ⟨c, u, hx⟩ := exists_fill_letter 1 x
    rw [hx]
    exact (congrArg shiftFun (unshiftFun_fill c u)).trans (shiftFun_fill c u)

theorem shiftPerm_mem : (shiftPerm : Equiv.Perm (Cube (n + 2))) ∈ brinV (n + 2) := by
  refine mem_brinV_of_local fun x ↦ ?_
  obtain ⟨c, u, hx⟩ := exists_fill_letter 0 x
  exact ⟨first [c], second [c], ⟨u, hx.symm⟩, fun v ↦ shiftFun_fill c v⟩

/-- **The shift** transfers the first letter of tape `0` to the front of tape `1`. -/
def shift : brinV (n + 2) := ⟨shiftPerm, shiftPerm_mem⟩

theorem shift_spec (c : Bool) :
    ReplacesPrefixes (shift : brinV (n + 2)).1 (first [c]) (second [c]) :=
  fun v ↦ shiftFun_fill c v

/-- Transferring a whole word reverses it. -/
theorem shift_pow_spec (i : List Bool) :
    ReplacesPrefixes (shift ^ i.length : brinV (n + 2)).1 (first i) (second i.reverse) := by
  induction i with
  | nil =>
    intro u
    have h : (first [] : Address (n + 2)) = second [].reverse := by
      refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
      · rw [first_zero, second_of_ne tape_zero_ne_one]
      · rw [first_of_ne tape_one_ne_zero, second_one, List.reverse_nil]
      · rw [first_of_ne h0, second_of_ne h1]
    rw [← h, List.length_nil, pow_zero]
    rfl
  | cons c i ih =>
    have e1 : (first [c] ++ first i : Address (n + 2)) = first (c :: i) := first_append [c] i
    have e3 : (second i.reverse ++ second [c] : Address (n + 2)) = second (c :: i).reverse := by
      rw [List.reverse_cons]
      exact one_append 1 i.reverse [c]
    have h1 := (shift_spec (n := n) c).append (first i)
    rw [e1, second_append_first] at h1
    have h2 := ih.append (second [c])
    rw [e3] at h2
    rw [List.length_cons, pow_succ]
    exact h1.comp h2

/-! ### Copying behind all addresses -/

/-- **Run `s` behind every word of length `m` on tape `0`.** -/
def deep (m : ℕ) : brinV (n + 2) →* brinV (n + 2) :=
  (cellwise (n := n + 2) fun j ↦ if j = 0 then m else 0).comp
    (Pi.constMonoidHom (Address (n + 2)) (brinV (n + 2)))

theorem deep_eq (m : ℕ) (s : brinV (n + 2)) :
    deep m s = cellwise (n := n + 2) (fun j ↦ if j = 0 then m else 0) fun _ ↦ s := rfl

theorem length_first_of {m : ℕ} {i : List Bool} (hi : i.length = m) (j : Fin (n + 2)) :
    (first i j).length = if j = 0 then m else 0 := by
  rw [length_first, hi]

theorem deep_replaces {m : ℕ} {i : List Bool} (hi : i.length = m) {s : brinV (n + 2)}
    {c a : Address (n + 2)} (h : ReplacesPrefixes s.1 c a) :
    ReplacesPrefixes (deep m s).1 (first i ++ c) (first i ++ a) := by
  rw [deep_eq]
  exact cellwise_replaces (φ := fun _ ↦ s) (length_first_of hi) h

theorem deep_pow_replaces {m k : ℕ} {i : List Bool} (hi : i.length = m) {s : brinV (n + 2)}
    {c a : Address (n + 2)} (h : ReplacesPrefixes (s ^ k).1 c a) :
    ReplacesPrefixes (deep m s ^ k).1 (first i ++ c) (first i ++ a) := by
  rw [← map_pow]
  exact deep_replaces hi h

/-- **`deep m s` is the product of the copies of `s` behind the single words of length `m`**, in any order `l`. -/
theorem prod_behind {m : ℕ} (l : List (Fin m → Bool)) (hnd : l.Nodup) (hall : ∀ f, f ∈ l)
    (s : brinV (n + 2)) : (l.map fun f ↦ inside (first (List.ofFn f)) s).prod = deep m s := by
  have hinj : Function.Injective fun f : Fin m → Bool ↦ (first (List.ofFn f) : Address (n + 2)) := by
    intro f g h
    have h1 := congrFun h 0
    exact List.ofFn_injective ((first_zero _).symm.trans (h1.trans (first_zero _)))
  have h1 := prod_inside (M := fun j : Fin (n + 2) ↦ if j = 0 then m else 0) (fun _ ↦ s)
    (l.map fun f ↦ (first (List.ofFn f) : Address (n + 2)))
    (fun p hp j ↦ by
      obtain ⟨f, _, rfl⟩ := List.mem_map.1 hp
      exact length_first_of List.length_ofFn j)
    (hnd.map hinj)
  rw [List.map_map] at h1
  rw [deep_eq]
  refine h1.trans (cellwise_congr fun p hp ↦ ite_eq_left ?_)
  have hp0 : (p 0).length = m := (hp 0).trans (ite_eq_left rfl)
  obtain ⟨f, hf⟩ : ∃ f : Fin m → Bool, List.ofFn f = p 0 := by
    subst hp0
    exact ⟨(p 0).get, List.ofFn_get _⟩
  have h2 : (first (List.ofFn f) : Address (n + 2)) = p := by
    rw [hf]
    funext j
    by_cases hj : j = 0
    · rw [hj, first_zero]
    · rw [first_of_ne hj]
      exact (List.eq_nil_of_length_eq_zero ((hp j).trans (ite_eq_right hj))).symm
  exact List.mem_map.2 ⟨f, hall f, h2⟩

/-! ### The copying identity -/

/-- **The copying identity.** For each `s` there are four elements such that the simultaneous copy of `s` behind all
words of length `m` is `a ^ m * b ^ m * s * c ^ m * d ^ m`, for every `m`. The four elements lie in every subgroup
that contains all copies of `shift` inside bricks. -/
theorem exists_copy (s : brinV (n + 2)) :
    ∃ a b c d : brinV (n + 2), (∀ m, deep m s = a ^ m * b ^ m * s * c ^ m * d ^ m) ∧
      ∀ K : Subgroup (brinV (n + 2)), shift ∈ K → (∀ p, inside p shift ∈ K) →
        a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ d ∈ K := by
  obtain ⟨N, hN⟩ := exists_depth s
  have hN' : ∀ p : Address (n + 2), ∃ a, (∀ i, (p i).length = N) → ReplacesPrefixes s.1 p a := by
    intro p
    by_cases hp : ∀ i, (p i).length = N
    · obtain ⟨a, ha⟩ := hN p fun i ↦ (hp i).ge
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨p, fun h ↦ (hp h).elim⟩
  choose a ha using hN'
  -- a bound for the words on tape `0` of the images
  obtain ⟨L, hL⟩ : ∃ L, ∀ p : Address (n + 2), (∀ i, (p i).length = N) → (a p 0).length ≤ L :=
    ⟨(cells (n := n + 2) fun _ ↦ N).sup fun p ↦ (a p 0).length, fun p hp ↦
      Finset.le_sup (f := fun p ↦ (a p 0).length) (mem_cells.2 hp)⟩
  let Y : brinV (n + 2) := cellwise (n := n + 2) (fun j ↦ if j = 1 then N else 0) fun _ ↦ shift
  let P : brinV (n + 2) := cellwise (fun _ ↦ N) fun p ↦ deep (L - (a p 0).length) shift
  refine ⟨shift⁻¹, deep L shift, P⁻¹, Y, fun m ↦ brinV_ext fun x ↦ ?_, fun K h1 h2 ↦
    ⟨K.inv_mem h1, by rw [deep_eq]; exact cellwise_mem fun p ↦ h2 p, K.inv_mem (cellwise_mem fun p ↦ ?_),
      cellwise_mem fun p ↦ h2 p⟩⟩
  swap
  · -- the copies of `shift` inside bricks inside bricks
    have h3 : deep (L - (a p 0).length) shift ∈ K.comap (inside p) := by
      rw [deep_eq]
      refine cellwise_mem fun q ↦ ?_
      rw [Subgroup.mem_comap, inside_inside]
      exact h2 (p ++ q)
    exact h3
  obtain ⟨i, y, rfl, rfl⟩ := exists_fill_one 0 m x
  obtain ⟨p, z, hp, rfl⟩ := exists_fill (fun _ ↦ N) y
  obtain ⟨c, w, hc, rfl⟩ := exists_fill_one 0 (L - (a p 0).length) z
  have hs : ReplacesPrefixes s.1 p (a p) := ha p hp
  have hac : (a p 0 ++ c).length = L := by
    rw [List.length_append, hc]
    exact Nat.add_sub_of_le (hL p hp)
  refine ⟨first i ++ (p ++ first c), first i ++ (a p ++ first c), ?_, deep_replaces rfl (hs.append _), ?_⟩
  · exact ⟨w, (fill_append (first i) (p ++ first c) w).trans
      (congrArg (fill (first i)) (fill_append p (first c) w))⟩
  -- the addresses after each of the five steps
  let rest : Address (n + 2) := fun j ↦ if j = 1 then [] else (p ++ first c : Address (n + 2)) j
  let rest' : Address (n + 2) := fun j ↦ if j = 0 then [] else a p j
  have r1 : rest 1 = [] := ite_eq_left rfl
  have r2 : ∀ j, j ≠ 1 → rest j = p j ++ first c j := fun j hj ↦ ite_eq_right hj
  have r3 : rest' 0 = [] := ite_eq_left rfl
  have r4 : ∀ j, j ≠ 0 → rest' j = a p j := fun j hj ↦ ite_eq_right hj
  have z1 : (0 : Fin (n + 2)) ≠ 1 := tape_zero_ne_one
  have z2 : (1 : Fin (n + 2)) ≠ 0 := tape_one_ne_zero
  have e0 : (first i ++ (p ++ first c) : Address (n + 2)) = second (p 1) ++ (first i ++ rest) := by
    refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
    · simp only [append_apply, first_zero, second_of_ne z1, r2 0 z1, List.nil_append]
    · simp only [append_apply, first_of_ne z2, second_one, r1, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne h0, second_of_ne h1, r2 j h1, List.nil_append]
  have e1 : (second (p 1) ++ (second i.reverse ++ rest) : Address (n + 2)) =
      p ++ (first c ++ second i.reverse) := by
    refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
    · simp only [append_apply, first_zero, second_of_ne z1, r2 0 z1, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne z2, second_one, r1, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne h0, second_of_ne h1, r2 j h1, List.nil_append]
  have e3 : (a p ++ (first c ++ first i) : Address (n + 2)) =
      first (a p 0 ++ c) ++ (first i ++ rest') := by
    refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
    · simp only [append_apply, first_zero, r3, List.append_nil, List.append_assoc]
    · simp only [append_apply, first_of_ne z2, r4 1 z2, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne h0, r4 j h0, List.nil_append, List.append_nil]
  have e4 : (first (a p 0 ++ c) ++ (second i.reverse ++ rest') : Address (n + 2)) =
      second i.reverse ++ (a p ++ first c) := by
    refine address_ext ?_ ?_ fun j h0 h1 ↦ ?_
    · simp only [append_apply, first_zero, second_of_ne z1, r3, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne z2, second_one, r4 1 z2, List.nil_append, List.append_nil]
    · simp only [append_apply, first_of_ne h0, second_of_ne h1, r4 j h0, List.nil_append,
        List.append_nil]
  have hσ := shift_pow_spec (n := n) i
  have s1 : ReplacesPrefixes (Y ^ i.length).1 (second (p 1) ++ (first i ++ rest))
      (second (p 1) ++ (second i.reverse ++ rest)) :=
    cellwise_pow_replaces (φ := fun _ ↦ shift)
      (fun j ↦ by rw [second, length_one, hp 1]) (hσ.append rest)
  have s2 : ReplacesPrefixes (P ^ i.length).1 (p ++ (first c ++ first i))
      (p ++ (first c ++ second i.reverse)) :=
    cellwise_pow_replaces (φ := fun p ↦ deep (L - (a p 0).length) shift) hp (deep_pow_replaces hc hσ)
  have s4 : ReplacesPrefixes (deep L shift ^ i.length).1 (first (a p 0 ++ c) ++ (first i ++ rest'))
      (first (a p 0 ++ c) ++ (second i.reverse ++ rest')) :=
    deep_pow_replaces hac (hσ.append rest')
  have s2' : ReplacesPrefixes (P⁻¹ ^ i.length).1 (p ++ (first c ++ second i.reverse))
      (p ++ (first c ++ first i)) := by
    rw [inv_pow]
    exact s2.inv
  have s5 : ReplacesPrefixes ((shift : brinV (n + 2))⁻¹ ^ i.length).1
      (second i.reverse ++ (a p ++ first c)) (first i ++ (a p ++ first c)) := by
    rw [inv_pow]
    exact hσ.inv.append _
  rw [e0]
  rw [e1] at s1
  rw [← e3, e4] at s4
  exact s1.mul (s2'.mul ((hs.append _).mul (s4.mul s5)))

/-! ### The price of a simultaneous copy -/

/-- For any family of generators and any fixed `s`, running `s` behind all `2 ^ m` words of length `m` costs at most
`C * (m + 1)` letters, with `C` independent of `m`. -/
theorem exists_deep_wordLE {ι : Type*} {gen : ι → brinV (n + 2)} (hgen : ∀ g, ∃ k, WordLE gen k g)
    (s : brinV (n + 2)) : ∃ C, ∀ m, WordLE gen (C * (m + 1)) (deep m s) := by
  obtain ⟨a, b, c, d, h, -⟩ := exists_copy s
  obtain ⟨na, ha⟩ := hgen a
  obtain ⟨nb, hb⟩ := hgen b
  obtain ⟨ns, hs⟩ := hgen s
  obtain ⟨nc, hc⟩ := hgen c
  obtain ⟨nd, hd⟩ := hgen d
  refine ⟨na + nb + ns + nc + nd, fun m ↦ ?_⟩
  rw [h m]
  refine ((((ha.pow m).mul (hb.pow m)).mul hs).mul (hc.pow m)).mul (hd.pow m) |>.mono ?_
  have hC : (na + nb + ns + nc + nd) * (m + 1) =
      (na * m + nb * m + ns + nc * m + nd * m) + (na + nb + nc + nd + ns * m) := by ring
  rw [hC]
  exact Nat.le_add_right _ _

end

end BrinNvKazhdan
