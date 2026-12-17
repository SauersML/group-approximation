/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Criterion.Criterion

/-!
# Enumerating the blocks of a finite partition
-/

@[expose] public section

namespace GroupApproximation
namespace BlockStructure

variable {Y : FiniteModel} (P : BlockStructure Y)

/-- The finset of distinct blocks of `P`. -/
noncomputable def blocksFinset : Finset (Finset Y) :=
  Finset.univ.image P.block

@[simp] theorem mem_blocksFinset (C : Finset Y) :
    C ∈ P.blocksFinset ↔ ∃ y, C = P.block y := by
  classical
  simp [blocksFinset, eq_comm]

theorem block_mem_blocksFinset (y : Y) : P.block y ∈ P.blocksFinset :=
  P.mem_blocksFinset (P.block y) |>.2 ⟨y, rfl⟩

theorem blocksFinset_pairwise_disjoint :
    (P.blocksFinset : Set (Finset Y)).PairwiseDisjoint id := by
  intro C hC D hD hne
  obtain ⟨x, rfl⟩ := (P.mem_blocksFinset C).1 hC
  obtain ⟨y, rfl⟩ := (P.mem_blocksFinset D).1 hD
  exact P.block_disjoint hne

end BlockStructure
end GroupApproximation
