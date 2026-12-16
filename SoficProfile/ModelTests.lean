/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SoficProfile.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is
known, at least one where it holds and one where it fails, so that a definition
that is accidentally always true or always false is caught. For `IsLEF` and
`IsSofic` only positive cases are given, because a negative case would need a
long proof. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace SoficProfile

/-- The ball contains the identity. -/
example : (1 : Multiplicative ℤ) ∈ wordBall (∅ : Set (Multiplicative ℤ)) 5 :=
  one_mem_wordBall 5

/-- With no generators the ball contains nothing else. -/
example (g : Multiplicative ℤ) (hg : g ≠ 1) (n : ℕ) :
    g ∉ wordBall (∅ : Set (Multiplicative ℤ)) n := by
  intro h
  obtain ⟨l, -, hl, rfl⟩ := mem_wordBall.1 h
  cases l with
  | nil => exact hg List.prod_nil
  | cons x l =>
    rcases hl x (by simp) with h | h
    · exact h.elim
    · exact h.elim

/-- The inverse of a generator is in the ball of radius one. -/
example : (Multiplicative.ofAdd (-1) : Multiplicative ℤ) ∈
    wordBall ({Multiplicative.ofAdd 1} : Set (Multiplicative ℤ)) 1 :=
  wordBall_inv (mem_wordBall_one (Set.mem_singleton _))

/-- A transposition of two points is at distance one from the identity. -/
example : hammingDistance (Equiv.swap (0 : Fin 2) 1) 1 = 1 := by
  have h : (Finset.univ.filter fun i : Fin 2 =>
      (Equiv.swap (0 : Fin 2) 1) i ≠ (1 : Equiv.Perm (Fin 2)) i).card = 2 := by decide
  unfold hammingDistance
  rw [h]
  norm_num

/-- A constant map is not an approximation when the ball has two elements. -/
example {G : Type} [Group G] (S : Set G) (s : G) (hs : s ∈ S) (h1 : s ≠ 1) (k : ℕ) :
    ¬ IsSoficApproximation S 1 (fun _ : G => (1 : Equiv.Perm (Fin k))) := by
  intro h
  have h₁ := h.2 s (mem_wordBall_one hs) 1 (one_mem_wordBall 1) h1
  rw [hammingDistance_self] at h₁
  norm_num at h₁

/-- The group of the theorems is sofic. -/
example : IsSofic generators := growth_not_le_sofic_profile.1

/-- The sofic profile of a group with a finite local model is finite. -/
example (n : ℕ) (hn : 1 ≤ n) : soficProfile generators n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (soficProfile_generators_le hn)

/-- `GrowthLE` is reflexive. -/
example (D : ℕ → ℕ∞) : GrowthLE D D :=
  ⟨1, fun n _ => by simp⟩

/-- A function that is not zero is not bounded by the zero function. -/
example : ¬ GrowthLE (fun _ => 1) (fun _ => 0) := by
  rintro ⟨C, h⟩
  have h₁ := h 1 le_rfl
  simp at h₁

/-- The identity is a local embedding of every set. -/
example {G : Type} [Group G] (F : Set G) : IsLocalEmbedding F (id : G → G) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩

/-- A constant map is not a local embedding of a set with two elements. -/
example {G : Type} [Group G] (F : Set G) (g h : G) (hg : g ∈ F) (hh : h ∈ F) (hgh : g ≠ h) :
    ¬ IsLocalEmbedding F (fun _ : G => (1 : G)) :=
  fun H => hgh (H.1 g hg h hh rfl)

/-- A finite group is LEF. -/
example (G : Type) [Group G] [Finite G] : IsLEF G :=
  fun _ _ => ⟨G, inferInstance, inferInstance, id, fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩

/-- `RescaledLE` is reflexive. -/
example (f : ℕ → ℕ∞) : RescaledLE f f :=
  ⟨1, one_pos, fun x _ => by rw [one_mul]⟩

/-- An unbounded function is not bounded by a constant one after rescaling. -/
example : ¬ RescaledLE (fun n => (n : ℕ∞)) (fun _ => 1) := by
  rintro ⟨C, -, h⟩
  have h₁ := h ((2 : ℕ) : ℝ) (by norm_num)
  simp only [Nat.ceil_natCast] at h₁
  have h₂ : 2 ≤ 1 := by exact_mod_cast h₁
  omega

/-- `scale` is a generator. -/
example : scaleG ∈ generators := mem_generators.2 (Or.inl rfl)

/-- The identity is not a generator: its exponent and its translation part are both
zero. -/
example : (1 : LinearGroup) ∉ generators := by
  intro h
  rcases mem_generators.1 h with h | h
  · rw [Subgroup.coe_one] at h
    have h₁ := IsForm.one
    rw [h] at h₁
    exact absurd (h₁.unique scale_form).1 (by norm_num)
  · rw [Subgroup.coe_one] at h
    have h₁ := IsForm.one
    rw [h] at h₁
    exact absurd (h₁.unique shift_form).2 zero_ne_one

end SoficProfile
