/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import UnstableRigid.Solution
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Tests of the definitions

The definitions are tried on objects where the answer is known. Nothing here is part of the compared
statements.
-/

set_option autoImplicit false

namespace UnstableRigid

open Filter Topology

/-- The exchange of two points is at distance `1` from the identity of `Fin 2`. -/
theorem permDist_swap : permDist (Equiv.swap (0 : Fin 2) 1) 1 = 1 := by
  have h : {x : Fin 2 | Equiv.swap (0 : Fin 2) 1 x ≠ (1 : Equiv.Perm (Fin 2)) x} = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    change Equiv.swap (0 : Fin 2) 1 x ≠ x
    fin_cases x <;> first | decide | simp
  unfold permDist
  rw [h, Set.ncard_univ, Nat.card_fin]
  norm_num

/-- There are far tuples: for the single relator `x` on one generator `x`, the exchange of two points is
at distance `1` from the only solution. -/
theorem isFar_swap :
    IsFar ({FreeGroup.of 0} : Set (FreeGroup (Fin 1))) 1 (fun _ => Equiv.swap (0 : Fin 2) 1) := by
  intro τ hτ
  have h : τ 0 = 1 := by
    have h1 := hτ (FreeGroup.of 0) (Set.mem_singleton _)
    rwa [FreeGroup.lift_apply_of] at h1
  have h2 : ∑ i : Fin 1, permDist (Equiv.swap (0 : Fin 2) 1) (τ i) =
      permDist (Equiv.swap (0 : Fin 2) 1) (τ 0) := Fin.sum_univ_one _
  change 1 ≤ ∑ i : Fin 1, permDist (Equiv.swap (0 : Fin 2) 1) (τ i)
  rw [h2, h, permDist_swap]

/-- The trivial group is stable, so the notion is not empty. -/
theorem isPermutationStable_unit : IsPermutationStable Unit := by
  intro n f _ hf
  refine ⟨fun _ => 1, fun a => ?_⟩
  have h1 := hf a a
  have h2 : (fun l => permDist (f l (a * a)) (f l a * f l a)) = fun l => permDist (f l a) 1 := by
    funext l
    have h3 := permDist_mul_right (f l a) 1 (f l a)
    rw [one_mul] at h3
    exact h3.trans (permDist_comm _ _)
  rw [h2] at h1
  exact h1

/-- The local statistics of a tuple on the empty word set are the point mass at the empty set. -/
theorem localStatistics_empty {k n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) (hn : 0 < n) :
    localStatistics ∅ σ ∅ = 1 := by
  have h : {x : Fin n | HasLocalType ∅ σ ∅ x} = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ w hw => absurd hw (Finset.notMem_empty w)⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold localStatistics
  rw [h, Set.ncard_univ, Nat.card_fin, div_self hn']

end UnstableRigid
