/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Contracting/Halving.lean` in the repository
SauersML/group-approximation.
-/
module

public import MultispinalGroup.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Generators that halve words

Let `S` be a set of permutations of the words over an alphabet `X`. Suppose that `S` contains `1` and the inverses of
its elements, that its elements fix the empty word, and that the product of two elements of `S` does, behind every
first letter, the work of *one* element of `S` (`IsHalving`). Then a product of `m` elements of `S` does behind every
first letter the work of a product of at most `(m + 1) / 2` of them (`IsHalving.prod_letter`). So the group that `S`
generates is contracting, in both senses of `Defs.lean`, if `S` is finite: `IsHalving.isContracting` and
`IsHalving.isLengthContracting`.

`Sections.lean` contains this argument for one family of groups. Here it is for any such set `S`.
-/


@[expose] public section

set_option autoImplicit false

open Equiv

namespace MultispinalGroup

variable {X : Type}

/-- The product of two elements of `S` does behind every first letter the work of one element of `S`. -/
structure IsHalving (S : Set (Perm (List X))) : Prop where
  one_mem : 1 ∈ S
  inv_mem : ∀ s ∈ S, s⁻¹ ∈ S
  nil : ∀ s ∈ S, s [] = []
  pair : ∀ s ∈ S, ∀ t ∈ S, ∀ x : X, ∃ y : X, ∃ h ∈ S, ∀ w : List X, s (t (x :: w)) = y :: h w

theorem isSection_cons {g h k : Perm (List X)} {x y : X} {v : List X} (H : ∀ w, g (x :: w) = y :: h w)
    (H' : IsSection h v k) : IsSection g (x :: v) k := fun w => by
  rw [List.cons_append, H, H, H' w, List.cons_append]

namespace IsHalving

variable {S : Set (Perm (List X))}

theorem single (hS : IsHalving S) {s : Perm (List X)} (hs : s ∈ S) (x : X) :
    ∃ y : X, ∃ h ∈ S, ∀ w : List X, s (x :: w) = y :: h w := hS.pair s hs 1 hS.one_mem x

/-- **Halving.** -/
theorem prod_letter (hS : IsHalving S) (x : X) : ∀ l : List (Perm (List X)), (∀ s ∈ l, s ∈ S) →
    ∃ y : X, ∃ l' : List (Perm (List X)), 2 * l'.length ≤ l.length + 1 ∧ (∀ s ∈ l', s ∈ S) ∧
      ∀ w : List X, l.prod (x :: w) = y :: l'.prod w
  | [], _ => ⟨x, [], (by decide : 2 * 0 ≤ 0 + 1), fun s hs => absurd hs List.not_mem_nil, fun _ => rfl⟩
  | [s], hl => by
    obtain ⟨y, h, h1, h2⟩ := hS.single (hl s List.mem_cons_self) x
    refine ⟨y, [h], (by decide : 2 * 1 ≤ 1 + 1), fun t ht => ?_, fun w => ?_⟩
    · rwa [List.mem_singleton.1 ht]
    · rw [List.prod_singleton, List.prod_singleton, h2]
  | s :: t :: l, hl => by
    have hl' := List.forall_mem_cons.1 hl
    have hl'' := List.forall_mem_cons.1 hl'.2
    obtain ⟨y, l', h1, h2, h3⟩ := prod_letter hS x l hl''.2
    obtain ⟨z, h, h4, h5⟩ := hS.pair s hl'.1 t hl''.1 y
    refine ⟨z, h :: l', ?_, List.forall_mem_cons.2 ⟨h4, h2⟩, fun w => ?_⟩
    · rw [List.length_cons, List.length_cons, List.length_cons]
      omega
    · have h6 : (s :: t :: l).prod (x :: w) = s (t (l.prod (x :: w))) := by
        rw [List.prod_cons, List.prod_cons, Perm.mul_apply, Perm.mul_apply]
      rw [h6, h3, h5, List.prod_cons, Perm.mul_apply]

theorem prod_nil (hS : IsHalving S) : ∀ l : List (Perm (List X)), (∀ s ∈ l, s ∈ S) → l.prod [] = []
  | [], _ => rfl
  | s :: l, hl => by
    rw [List.prod_cons, Perm.mul_apply, prod_nil hS l fun s hs => hl s (List.mem_cons_of_mem _ hs),
      hS.nil s (hl s List.mem_cons_self)]

theorem length_prod (hS : IsHalving S) : ∀ (w : List X) (l : List (Perm (List X))), (∀ s ∈ l, s ∈ S) →
    (l.prod w).length = w.length
  | [], l, hl => by rw [hS.prod_nil l hl]
  | x :: w, l, hl => by
    obtain ⟨_, l', _, h1, h2⟩ := hS.prod_letter x l hl
    rw [h2, List.length_cons, List.length_cons, length_prod hS w l' h1]

theorem prod_word (hS : IsHalving S) : ∀ (v : List X) (l : List (Perm (List X))), (∀ s ∈ l, s ∈ S) →
    ∃ l' : List (Perm (List X)), (∀ s ∈ l', s ∈ S) ∧ IsSection l.prod v l'.prod
  | [], l, hl => ⟨l, hl, isSection_nil (hS.prod_nil l hl)⟩
  | x :: v, l, hl => by
    obtain ⟨_, l', _, h1, h2⟩ := hS.prod_letter x l hl
    obtain ⟨k, hk, h3⟩ := prod_word hS v l' h1
    exact ⟨k, hk, isSection_cons h2 h3⟩

/-- The section of an element of `S` at any word is an element of `S`. -/
theorem single_word (hS : IsHalving S) : ∀ (v : List X) {s : Perm (List X)}, s ∈ S → ∃ h ∈ S, IsSection s v h
  | [], s, hs => ⟨s, hs, isSection_nil (hS.nil s hs)⟩
  | x :: v, _, hs => by
    obtain ⟨_, h, hh, h1⟩ := hS.single hs x
    obtain ⟨k, hk, h2⟩ := single_word hS v hh
    exact ⟨k, hk, isSection_cons h1 h2⟩

/-- A product of at most `n + 1` elements of `S` has sections at all words of length at least `n` that are in `S`. -/
theorem prod_deep (hS : IsHalving S) : ∀ (n : ℕ) (l : List (Perm (List X))), (∀ s ∈ l, s ∈ S) → l.length ≤ n + 1 →
    ∀ v : List X, n ≤ v.length → ∃ h ∈ S, IsSection l.prod v h
  | 0, [], _, _, v, _ => hS.single_word v hS.one_mem
  | 0, [s], hl, _, v, _ => by
    rw [List.prod_singleton]
    exact hS.single_word v (hl s List.mem_cons_self)
  | 0, _ :: _ :: _, _, hn, _, _ => absurd (Nat.le_of_succ_le_succ hn) (Nat.not_succ_le_zero _)
  | _ + 1, _, _, _, [], hv => absurd hv (Nat.not_succ_le_zero _)
  | n + 1, l, hl, hn, x :: v, hv => by
    obtain ⟨_, l', h1, h2, h3⟩ := hS.prod_letter x l hl
    obtain ⟨h, hh, h4⟩ := prod_deep hS n l' h2 (by omega) v (Nat.le_of_succ_le_succ hv)
    exact ⟨h, hh, isSection_cons h3 h4⟩

theorem prod_mem_closure {l : List (Perm (List X))} (hl : ∀ s ∈ l, s ∈ S) : l.prod ∈ Subgroup.closure S :=
  Subgroup.list_prod_mem _ fun s hs => Subgroup.subset_closure (hl s hs)

theorem exists_list (hS : IsHalving S) {g : Perm (List X)} (hg : g ∈ Subgroup.closure S) :
    ∃ l : List (Perm (List X)), (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ l : List (Perm (List X)), (∀ s ∈ l, s ∈ S) ∧ l.prod = g)
    ?_ ?_ ?_ ?_ hg
  · exact fun s hs => ⟨[s], fun t ht => by rwa [List.mem_singleton.1 ht], List.prod_singleton⟩
  · exact ⟨[], fun s hs => absurd hs List.not_mem_nil, List.prod_nil⟩
  · rintro _ _ _ _ ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨l ++ k, fun s hs => (List.mem_append.1 hs).elim (hl s) (hk s), List.prod_append⟩
  · rintro _ _ ⟨l, hl, rfl⟩
    refine ⟨(l.map fun s => s⁻¹).reverse, fun s hs => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hs)
    exact hS.inv_mem t (hl t ht)

/-- **The group is contracting**: at long words the sections of every element are in `S`. -/
theorem isContracting (hS : IsHalving S) (hfin : S.Finite) : IsContracting (Subgroup.closure S) := by
  refine ⟨fun g hg => ?_, S, hfin, Subgroup.subset_closure, fun g hg => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := hS.exists_list hg
    refine ⟨fun v => hS.length_prod v l hl, fun v => ?_⟩
    obtain ⟨l', h1, h2⟩ := hS.prod_word v l hl
    exact ⟨l'.prod, prod_mem_closure h1, h2⟩
  · obtain ⟨l, hl, rfl⟩ := hS.exists_list hg
    exact ⟨l.length, fun v hv => hS.prod_deep l.length l hl (Nat.le_succ _) v hv.le⟩

/-- A product of elements of `S` that is as short as possible. -/
theorem exists_short_list (hS : IsHalving S) {g : Perm (List X)} (hg : g ∈ Subgroup.closure S) :
    ∃ l : List (Perm (List X)), l.length = wordLength S g ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  obtain ⟨k, hk, hkg⟩ := hS.exists_list hg
  have h : {n : ℕ | ∃ l : List (Perm (List X)), l.length = n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}.Nonempty :=
    ⟨k.length, k, rfl, fun s hs => Or.inl (hk s hs), hkg⟩
  obtain ⟨l, h1, h2, h3⟩ := Nat.sInf_mem h
  refine ⟨l, h1, fun s hs => (h2 s hs).elim id fun h4 => ?_, h3⟩
  have h5 := hS.inv_mem _ h4
  rwa [inv_inv] at h5

/-- **The group is contracting in the sense of the word length**, with the numbers `1 / 2` and `1`. -/
theorem isLengthContracting (hS : IsHalving S) : IsLengthContracting S := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, one_pos, fun g hg x => ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := hS.exists_short_list hg
  obtain ⟨y, l', h4, h5, h6⟩ := hS.prod_letter x l h2
  refine ⟨l'.prod, prod_mem_closure h5, y, ?_, fun w => ?_⟩
  · have h7 : (2 : ℝ) * l'.length ≤ l.length + 1 := by exact_mod_cast h4
    have h8 : (wordLength S l'.prod : ℝ) ≤ l'.length :=
      Nat.cast_le.2 (Nat.sInf_le ⟨l', rfl, fun s hs => Or.inl (h5 s hs), rfl⟩)
    rw [← h1]
    linarith
  · rw [← h3]
    exact h6 w

end IsHalving

end MultispinalGroup
