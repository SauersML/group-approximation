/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Words in a family of elements

`WordLE gen n g`, defined in `Defs.lean`, says that `g` is a product of at most `n` of the elements `gen i`. Here are its
simple properties, and the fact that a family which is closed under inverses and generates the group reaches every element
by such words (`exists_wordLE_of_closure`).
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

variable {ι G : Type*}

section Monoid

variable [Monoid G] {gen : ι → G}

theorem WordLE.mono {n k : ℕ} {g : G} (h : WordLE gen n g) (hnk : n ≤ k) : WordLE gen k g := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw.trans hnk, rfl⟩

theorem wordLE_one (gen : ι → G) (n : ℕ) : WordLE gen n 1 := ⟨[], Nat.zero_le n, rfl⟩

theorem wordLE_gen (gen : ι → G) (i : ι) : WordLE gen 1 (gen i) :=
  ⟨[i], le_refl 1, by rw [List.map_singleton, List.prod_singleton]⟩

theorem WordLE.mul {n k : ℕ} {g h : G} (hg : WordLE gen n g) (hh : WordLE gen k h) :
    WordLE gen (n + k) (g * h) := by
  obtain ⟨w, hw, rfl⟩ := hg
  obtain ⟨z, hz, rfl⟩ := hh
  refine ⟨w ++ z, ?_, by rw [List.map_append, List.prod_append]⟩
  rw [List.length_append]
  exact Nat.add_le_add hw hz

theorem WordLE.pow {n : ℕ} {g : G} (hg : WordLE gen n g) (m : ℕ) : WordLE gen (n * m) (g ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact wordLE_one gen _
  | succ m ih => rw [pow_succ]; exact ih.mul hg

end Monoid

/-- For involutions the reversed word is inverse to the word. -/
theorem prod_reverse_mul_prod [Monoid G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1) (w : List ι) :
    (w.reverse.map gen).prod * (w.map gen).prod = 1 := by
  induction w with
  | nil => rw [List.reverse_nil, List.map_nil, List.prod_nil, one_mul]
  | cons i w ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (gen i),
      hinv i, one_mul]
    exact ih

/-- When a family is closed under inverses and generates a group, every element is a word in it. -/
theorem exists_wordLE_of_closure [Group G] {gen : ι → G} (hinv : ∀ i, ∃ j, gen j = (gen i)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (g : G) : ∃ n, WordLE gen n g := by
  have hw : ∀ w : List ι, ∃ n, WordLE gen n ((w.map gen).prod)⁻¹ := by
    intro w
    induction w with
    | nil =>
      refine ⟨0, ?_⟩
      rw [List.map_nil, List.prod_nil, inv_one]
      exact wordLE_one gen 0
    | cons i w ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨j, hj⟩ := hinv i
      refine ⟨n + 1, ?_⟩
      rw [List.map_cons, List.prod_cons, mul_inv_rev, ← hj]
      exact hn.mul (wordLE_gen gen j)
  have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, wordLE_gen gen i⟩
  | one => exact ⟨0, wordLE_one gen 0⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, hn.mul hk⟩
  | inv x _ hx =>
    obtain ⟨n, w, _, rfl⟩ := hx
    exact hw w

/-- When involutions generate a group, every element is a word in them. -/
theorem exists_wordLE_of_involutions [Group G] {gen : ι → G} (hinv : ∀ i, gen i * gen i = 1)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) (g : G) : ∃ n, WordLE gen n g :=
  exists_wordLE_of_closure (fun i ↦ ⟨i, eq_inv_of_mul_eq_one_left (hinv i)⟩) hgen g

end Brin2vKazhdan
