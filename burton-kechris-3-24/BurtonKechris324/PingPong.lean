/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/PingPong.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import Mathlib

/-!
# Ping-pong with degrees of polynomials

Let `R = 𝔽₂[t]` and `A = R³`, with elements `(n, x, y)`. A function `k : C → A` with finite support
has coordinates `n c, x c, y c`. The line `line₁` consists of the elements `(n, 0, 0)`. The
functions with some value outside this line are divided into two sets:

* `two`: some `x c` has a larger degree than all `y c'`;
* `one`: the others.

Adding `p` times `y` to `x`, for a polynomial `p` that is not constant, maps `one` into `two`
(`shear_one`). Adding `p` times `x` to `y` maps `two` into `one` (`shear_two`).
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open Polynomial

/-- The ring of polynomials over the field with two elements. -/
abbrev R : Type := Polynomial (ZMod 2)

/-- Triples of polynomials. -/
abbrev A : Type := Fin 3 → R

/-! ### Three lines -/

/-- The triples `(n, 0, 0)`. -/
def line₁ : AddSubgroup A where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun {v w} hv hw => by
    refine ⟨?_, ?_⟩
    · change v 1 + w 1 = 0
      rw [hv.1, hw.1, add_zero]
    · change v 2 + w 2 = 0
      rw [hv.2, hw.2, add_zero]
  neg_mem' := fun {v} hv => by
    refine ⟨?_, ?_⟩
    · change -v 1 = 0
      rw [hv.1, neg_zero]
    · change -v 2 = 0
      rw [hv.2, neg_zero]

/-- The triples `(0, n, 0)`. -/
def line₂ : AddSubgroup A where
  carrier := {v | v 0 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun {v w} hv hw => by
    refine ⟨?_, ?_⟩
    · change v 0 + w 0 = 0
      rw [hv.1, hw.1, add_zero]
    · change v 2 + w 2 = 0
      rw [hv.2, hw.2, add_zero]
  neg_mem' := fun {v} hv => by
    refine ⟨?_, ?_⟩
    · change -v 0 = 0
      rw [hv.1, neg_zero]
    · change -v 2 = 0
      rw [hv.2, neg_zero]

/-- The triples `(n, n, 0)`. -/
def line₃ : AddSubgroup A where
  carrier := {v | v 0 = v 1 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun {v w} hv hw => by
    refine ⟨?_, ?_⟩
    · change v 0 + w 0 = v 1 + w 1
      rw [hv.1, hw.1]
    · change v 2 + w 2 = 0
      rw [hv.2, hw.2, add_zero]
  neg_mem' := fun {v} hv => by
    refine ⟨?_, ?_⟩
    · change -v 0 = -v 1
      rw [hv.1]
    · change -v 2 = 0
      rw [hv.2, neg_zero]

theorem mem_line₁ {v : A} : v ∈ line₁ ↔ v 1 = 0 ∧ v 2 = 0 := Iff.rfl

theorem mem_line₂ {v : A} : v ∈ line₂ ↔ v 0 = 0 ∧ v 2 = 0 := Iff.rfl

theorem mem_line₃ {v : A} : v ∈ line₃ ↔ v 0 = v 1 ∧ v 2 = 0 := Iff.rfl

/-- Two triples are equal if their coordinates are. -/
theorem ext_three {v w : A} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem line₁₂ {v : A} (h1 : v ∈ line₁) (h2 : v ∈ line₂) : v = 0 :=
  ext_three (mem_line₂.mp h2).1 (mem_line₁.mp h1).1 (mem_line₁.mp h1).2

theorem line₁₃ {v : A} (h1 : v ∈ line₁) (h3 : v ∈ line₃) : v = 0 :=
  ext_three ((mem_line₃.mp h3).1.trans (mem_line₁.mp h1).1) (mem_line₁.mp h1).1 (mem_line₁.mp h1).2

theorem line₂₃ {v : A} (h2 : v ∈ line₂) (h3 : v ∈ line₃) : v = 0 :=
  ext_three (mem_line₂.mp h2).1 ((mem_line₃.mp h3).1.symm.trans (mem_line₂.mp h2).1)
    (mem_line₂.mp h2).2

section Functions

variable {C : Type}

/-- The functions with all values in a subgroup. -/
def valuesIn (L : AddSubgroup A) : AddSubgroup (C →₀ A) where
  carrier := {k | ∀ c, k c ∈ L}
  zero_mem' := fun _ => L.zero_mem
  add_mem' := fun hk hl c => L.add_mem (hk c) (hl c)
  neg_mem' := fun hk c => L.neg_mem (hk c)

theorem mem_valuesIn {L : AddSubgroup A} {k : C →₀ A} : k ∈ valuesIn L ↔ ∀ c, k c ∈ L := Iff.rfl

/-- Some `x c` has a larger degree than all `y c'`. -/
def two : Set (C →₀ A) := {k | ∃ c, ∀ c', (k c' 2).degree < (k c 1).degree}

/-- The other functions with some value outside the first line. -/
def one : Set (C →₀ A) := {k | k ∉ valuesIn line₁ ∧ k ∉ two}

theorem degree_lt_mul {p y : R} (hp : 0 < p.natDegree) (hy : y ≠ 0) :
    y.degree < (p * y).degree := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hp
    exact lt_irrefl 0 hp
  refine degree_lt_degree ?_
  rw [natDegree_mul hp0 hy]
  exact Nat.lt_add_of_pos_left hp

/-- A coordinate of maximal degree. -/
theorem exists_max_degree {k : C →₀ A} (hk : k ≠ 0) (i : Fin 3) :
    ∃ c, ∀ c', (k c' i).degree ≤ (k c i).degree := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image k.support (fun c => (k c i).degree)
    (Finsupp.support_nonempty_iff.mpr hk)
  refine ⟨c, fun c' => ?_⟩
  by_cases h : c' ∈ k.support
  · exact hc c' h
  · rw [Finsupp.notMem_support_iff.mp h]
    change (0 : R).degree ≤ _
    rw [degree_zero]
    exact bot_le

/-- Adding a multiple of `y` to `x` maps `one` into `two`. -/
theorem shear_one {p : R} (hp : 0 < p.natDegree) {k k' : C →₀ A} (hk : k ∈ one)
    (h1 : ∀ c, k' c 1 = k c 1 + p * k c 2) (h2 : ∀ c, k' c 2 = k c 2) : k' ∈ two := by
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk1 (valuesIn line₁).zero_mem
  obtain ⟨c, hc⟩ := exists_max_degree hk0 2
  -- all degrees of the first coordinate are bounded by the largest one of the second coordinate
  have hx : ∀ c', (k c' 1).degree ≤ (k c 2).degree := by
    intro c'
    by_contra h
    exact hk2 ⟨c', fun c'' => (hc c'').trans_lt (not_le.mp h)⟩
  have hy : k c 2 ≠ 0 := by
    intro h
    refine hk1 (mem_valuesIn.mpr fun c' => mem_line₁.mpr ⟨?_, ?_⟩)
    · have h3 := hx c'
      rw [h, degree_zero, le_bot_iff, degree_eq_bot] at h3
      exact h3
    · have h3 := hc c'
      rw [h, degree_zero, le_bot_iff, degree_eq_bot] at h3
      exact h3
  have hlt := degree_lt_mul hp hy
  refine ⟨c, fun c' => ?_⟩
  rw [h1, h2, degree_add_eq_right_of_degree_lt ((hx c).trans_lt hlt)]
  exact (hc c').trans_lt hlt

/-- Adding a multiple of `x` to `y` maps `two` into `one`. -/
theorem shear_two {p : R} (hp : 0 < p.natDegree) {k k' : C →₀ A} (hk : k ∈ two)
    (h1 : ∀ c, k' c 1 = k c 1) (h2 : ∀ c, k' c 2 = k c 2 + p * k c 1) : k' ∈ one := by
  obtain ⟨c₀, hc₀⟩ := hk
  have hx₀ : k c₀ 1 ≠ 0 := by
    intro h
    have h3 := hc₀ c₀
    rw [h, degree_zero] at h3
    exact not_lt_bot h3
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hx₀ rfl
  obtain ⟨c, hc⟩ := exists_max_degree hk0 1
  have hy : ∀ c', (k c' 2).degree < (k c 1).degree := fun c' => (hc₀ c').trans_le (hc c₀)
  have hx : k c 1 ≠ 0 := by
    intro h
    have h3 := hy c
    rw [h, degree_zero] at h3
    exact not_lt_bot h3
  have hlt := degree_lt_mul hp hx
  have hy' : (k' c 2).degree = (p * k c 1).degree := by
    rw [h2, degree_add_eq_right_of_degree_lt ((hy c).trans hlt)]
  refine ⟨fun h => hx ?_, ?_⟩
  · rw [← h1]
    exact (mem_line₁.mp (mem_valuesIn.mp h c)).1
  · rintro ⟨c₁, hc₁⟩
    have h3 := hc₁ c
    rw [hy', h1] at h3
    exact lt_irrefl _ ((hlt.trans h3).trans_le (hc c₁))

end Functions

/-! ### Two polynomials -/

theorem natDegree_t : 0 < (-X : R).natDegree := by
  rw [natDegree_neg, natDegree_X]
  exact zero_lt_one

theorem natDegree_t2 : 0 < (-X ^ 2 : R).natDegree := by
  rw [natDegree_neg, natDegree_X_pow]
  exact zero_lt_two

theorem natDegree_diff : 0 < (X ^ 2 - X : R).natDegree := by
  have h : (X : R).natDegree < (X ^ 2 : R).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    exact one_lt_two
  rw [natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]
  exact zero_lt_two

end BurtonKechris324
