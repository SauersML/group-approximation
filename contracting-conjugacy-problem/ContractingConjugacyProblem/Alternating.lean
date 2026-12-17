/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Common

/-!
# Even permutations of five points

Every even permutation of five points is a commutator of two even permutations (`exists_comm_alt5`). This is a theorem of
O. Ore. Here it is a finite check. There are also two different even permutations that are conjugate by an even
permutation (`exists_alt5_pair`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingConjugacyProblem

/-! ### Commutators -/

section Comm

variable {P R : Type*} [Group P] [Group R]

/-- The commutator. -/
def comm (a b : P) : P := a * b * a⁻¹ * b⁻¹

theorem map_comm (f : P →* R) (a b : P) : f (comm a b) = comm (f a) (f b) := by
  simp only [comm, map_mul, map_inv]

theorem comm_one (a : P) : comm a 1 = 1 := by
  rw [comm, mul_one, mul_inv_cancel, one_mul, inv_one]

theorem one_comm (b : P) : comm 1 b = 1 := by
  rw [comm, one_mul, inv_one, mul_one, mul_inv_cancel]

end Comm

/-! ### Even permutations of five points -/

/-- The even permutations of five points. -/
abbrev Alt5 : Type := alternatingGroup (Fin 5)

/-- A product of two transpositions. -/
def two (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Perm (Fin 5) := swap p.1 p.2.1 * swap p.2.2.1 p.2.2.2

/-- Six products of two transpositions. -/
def leftList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 4, 1, 3), (0, 1, 3, 4), (0, 1, 1, 3), (1, 2, 1, 4), (0, 3, 0, 4), (0, 3, 1, 4)]

/-- Fourteen products of two transpositions. -/
def rightList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 3, 1, 2), (2, 3, 3, 4), (1, 2, 2, 3), (2, 3, 2, 4), (0, 1, 1, 2), (0, 2, 1, 4), (0, 2, 0, 4), (1, 2, 2, 4),
    (0, 1, 1, 3), (1, 3, 2, 4), (0, 2, 2, 3), (1, 2, 3, 4), (0, 4, 1, 2), (1, 2, 1, 4)]

theorem sign_leftList : ∀ a ∈ leftList, Perm.sign (two a) = 1 := by decide +kernel

theorem sign_rightList : ∀ b ∈ rightList, Perm.sign (two b) = 1 := by decide +kernel

/-- The commutators of the 6 and the 14 permutations are all 60 even permutations. -/
theorem comm_table : ∀ k : Perm (Fin 5), Perm.sign k = 1 →
    ∃ a ∈ leftList, ∃ b ∈ rightList, two a * two b * (two a)⁻¹ * (two b)⁻¹ = k := by decide +kernel

/-- Every even permutation of five points is a commutator of two even permutations. -/
theorem exists_comm_alt5 (k : Alt5) : ∃ a b : Alt5, comm a b = k := by
  obtain ⟨a, ha, b, hb, h⟩ := comm_table k (Perm.mem_alternatingGroup.1 k.2)
  exact ⟨⟨two a, Perm.mem_alternatingGroup.2 (sign_leftList a ha)⟩,
    ⟨two b, Perm.mem_alternatingGroup.2 (sign_rightList b hb)⟩, Subtype.ext h⟩

/-- The 3-cycle `1 → 2 → 3 → 1`. -/
def turn : Alt5 := ⟨two (1, 2, 2, 3), Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

/-- The 3-cycle `0 → 2 → 1 → 0`. -/
def turnTwo : Alt5 := ⟨two (0, 2, 2, 1), Perm.mem_alternatingGroup.2 (by decide +kernel)⟩

theorem alt5_faithful (b b' : Alt5) (h : ∀ f : Fin 5, b • f = b' • f) : b = b' :=
  Subtype.ext (Equiv.ext fun f => h f)

theorem exists_alt5_pair : ∃ a b : Alt5, b ≠ a * b * a⁻¹ :=
  ⟨turnTwo, turn, fun h => by
    have h1 : (turn : Perm (Fin 5)) = (turnTwo : Perm (Fin 5)) * (turn : Perm (Fin 5)) * (turnTwo : Perm (Fin 5))⁻¹ :=
      congrArg (fun y : Alt5 => (y : Perm (Fin 5))) h
    exact absurd h1 (by decide +kernel)⟩

end ContractingConjugacyProblem
