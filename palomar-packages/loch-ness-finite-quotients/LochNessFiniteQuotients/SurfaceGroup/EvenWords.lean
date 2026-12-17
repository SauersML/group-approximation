/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.PingPong

/-!
# Words with an even number of letters

For letters that play ping-pong, the parity of the number of letters depends only on the group
element. Here we suppose that some point lies outside all regions. The elements with an even number
of letters form the subgroup `evenGroup`.

* `even_of_word_one`: if a product of `n` letters is `1`, then `n` is even.
* `exists_zpow_of_mem`: if `γ` has an odd number of letters, then the powers of `γ` in `evenGroup`
  are the powers of `γ * γ`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

variable {G X ι : Type*} [Group G] [MulAction G X] (L : Letters G X ι)

/-- `Word n γ`: the element `γ` is a product of `n` letters. -/
inductive Word : ℕ → G → Prop
  | nil : Word 0 1
  | cons (i : ι) (n : ℕ) (γ : G) (h : Word n γ) : Word (n + 1) (L.g i * γ)

/-- `RedLen i n γ`: the element `γ` is a reduced word with `n` letters, the first one is `i`. -/
inductive RedLen : ι → ℕ → G → Prop
  | one (i : ι) : RedLen i 1 (L.g i)
  | cons (i j : ι) (n : ℕ) (γ : G) (h : RedLen j n γ) (hij : j ≠ L.inv i) :
      RedLen i (n + 1) (L.g i * γ)

variable {L}

theorem Word.mul {m n : ℕ} {γ δ : G} (h : Word L m γ) (h' : Word L n δ) :
    Word L (m + n) (γ * δ) := by
  induction h with
  | nil =>
    rw [zero_add, one_mul]
    exact h'
  | cons i m γ _ ih =>
    rw [Nat.add_right_comm, mul_assoc]
    exact Word.cons i _ _ ih

variable (L) in
theorem word_letter (i : ι) : Word L 1 (L.g i) := by
  have h := Word.cons i 0 1 (Word.nil (L := L))
  rw [mul_one] at h
  exact h

theorem Word.inv {n : ℕ} {γ : G} (h : Word L n γ) : Word L n γ⁻¹ := by
  induction h with
  | nil =>
    rw [inv_one]
    exact Word.nil
  | cons i n γ _ ih =>
    rw [mul_inv_rev, ← L.g_inv]
    exact ih.mul (word_letter L _)

theorem Word.mem_closure {n : ℕ} {γ : G} (h : Word L n γ) :
    γ ∈ Subgroup.closure (Set.range L.g) := by
  induction h with
  | nil => exact Subgroup.one_mem _
  | cons i n γ _ ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) ih

/-- Cancelling neighbours keeps the parity. -/
theorem Word.red {n : ℕ} {γ : G} (h : Word L n γ) :
    (γ = 1 ∧ Even n) ∨ ∃ i m, RedLen L i m γ ∧ Even (n + m) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, 0, rfl⟩
  | cons i n γ _ ih =>
    rcases ih with ⟨h1, r, hr⟩ | ⟨j, m, hj, r, hr⟩
    · refine Or.inr ⟨i, 1, ?_, r + 1, by omega⟩
      rw [h1, mul_one]
      exact RedLen.one i
    · by_cases hij : j = L.inv i
      · subst hij
        cases hj with
        | one => exact Or.inl ⟨by rw [L.g_inv, mul_inv_cancel], r, by omega⟩
        | cons _ j' m' _ h' _ =>
          refine Or.inr ⟨j', m', ?_, r, by omega⟩
          rw [L.g_inv, mul_inv_cancel_left]
          exact h'
      · exact Or.inr ⟨i, m + 1, RedLen.cons i j m γ hj hij, r + 1, by omega⟩

/-- A reduced word carries a point outside all regions into the region of its first letter. -/
theorem RedLen.smul_mem {i : ι} {n : ℕ} {γ : G} (h : RedLen L i n γ) {x : X}
    (hx : ∀ i, x ∉ L.H i) : γ • x ∈ L.H i := by
  induction h with
  | one i => exact L.maps i x (hx _)
  | cons i j n γ _ hij ih =>
    rw [mul_smul]
    exact L.maps i _ fun h => hij (L.disj _ _ _ ih h)

theorem even_of_word_one {x : X} (hx : ∀ i, x ∉ L.H i) {n : ℕ} (h : Word L n (1 : G)) :
    Even n := by
  rcases h.red with ⟨-, h1⟩ | ⟨i, m, h1, -⟩
  · exact h1
  · have h2 := h1.smul_mem hx
    rw [one_smul] at h2
    exact absurd h2 (hx i)

variable (L) in
/-- The products of an even number of letters. -/
def evenGroup : Subgroup G where
  carrier := {γ | ∃ n, Word L (n + n) γ}
  one_mem' := ⟨0, Word.nil⟩
  mul_mem' := by
    rintro γ δ ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have h := hm.mul hn
    rwa [show m + m + (n + n) = m + n + (m + n) by omega] at h
  inv_mem' := by
    rintro γ ⟨n, hn⟩
    exact ⟨n, hn.inv⟩

theorem evenGroup_le : evenGroup L ≤ Subgroup.closure (Set.range L.g) := by
  rintro γ ⟨n, hn⟩
  exact hn.mem_closure

theorem Word.mul_self_mem {n : ℕ} {γ : G} (h : Word L n γ) : γ * γ ∈ evenGroup L := ⟨n, h.mul h⟩

theorem Word.not_mem_evenGroup {x : X} (hx : ∀ i, x ∉ L.H i) {n : ℕ} {γ : G} (h : Word L n γ)
    (hn : ¬ Even n) : γ ∉ evenGroup L := by
  rintro ⟨m, hm⟩
  have h1 := h.mul hm.inv
  rw [mul_inv_cancel] at h1
  obtain ⟨r, hr⟩ := even_of_word_one hx h1
  exact hn ⟨r - m, by omega⟩

theorem Word.exists_zpow_of_mem {x : X} (hx : ∀ i, x ∉ L.H i) {n : ℕ} {γ : G} (h : Word L n γ)
    (hn : ¬ Even n) {t : ℤ} (ht : γ ^ t ∈ evenGroup L) : ∃ s : ℤ, γ ^ t = (γ * γ) ^ s := by
  have e : ∀ s : ℤ, γ ^ (2 * s) = (γ * γ) ^ s := fun s => by rw [zpow_mul, zpow_two]
  rcases Int.even_or_odd' t with ⟨s, hs | hs⟩
  · exact ⟨s, by rw [hs, e]⟩
  · exfalso
    apply h.not_mem_evenGroup hx hn
    have h1 : γ ^ t = (γ * γ) ^ s * γ := by rw [hs, zpow_add_one, e]
    have h2 : γ = ((γ * γ) ^ s)⁻¹ * γ ^ t := by rw [h1, inv_mul_cancel_left]
    rw [h2]
    exact (evenGroup L).mul_mem
      ((evenGroup L).inv_mem ((evenGroup L).zpow_mem h.mul_self_mem s)) ht

end LochNessFiniteQuotients.PingPong
