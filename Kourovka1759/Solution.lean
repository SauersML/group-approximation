/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kourovka1759.Defs
import Kourovka1759.Factorization

/-!
# Proofs of the two statements in `Kourovka1759/Challenge.lean`

The definitions come from `Kourovka1759/Defs.lean`, which repeats the Challenge's definitions byte
for byte. The proof is in the other files, in this order:

* `Box`, `Swap`: residue classes ("boxes") `r + mℤ` with `0 ≤ r < m`, the canonical map
  `r + k m ↦ s + k n` between two of them, and class transpositions as swaps of disjoint boxes.
* `PC`: a residue-class-wise affine permutation that preserves signs is *piecewise canonical*: it
  maps every class modulo some `L` canonically onto a box (`isPC_of_rcwa`). Conversely every
  element of `CT(ℤ)` is piecewise canonical (`ct_le_pc`).
* `Equi`, `Tree`, `Meq`, `Chain`, `Graft`, `Base`: partitions of `ℤ` obtained by repeated
  splitting. Two of them with the same number of pieces are related by an element of `CT(ℤ)` that
  is canonical on every piece (`STree.Ty.meq_of_card`).
* `Main`: hence every piecewise-canonical permutation lies in `CT(ℤ)` (`mem_ct_of_isPC`).
* `Factorization`: class reflections make a residue-class-wise affine permutation increasing on
  every class, and powers of class shifts then make it piecewise canonical.
-/

@[expose] public section

set_option autoImplicit false

namespace Kourovka1759

/-- **Kourovka Notebook, Problem 17.59, answered yes.** `CT(ℤ)` is the group of all
residue-class-wise affine permutations of `ℤ` which fix the nonnegative integers setwise. -/
theorem kourovka_17_59 :
    (classTranspositionGroup : Set (Equiv.Perm ℤ)) =
      {g | IsResidueClassWiseAffine g ∧ g '' {n : ℤ | 0 ≤ n} = {n : ℤ | 0 ≤ n}} := by
  ext g
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, image_nonneg_iff, mem_ct_iff]

/-- **Kohl's factorization conjecture** (RCWA manual, section 2.2). The residue-class-wise affine
permutations of `ℤ` are exactly the products of class shifts, class reflections, class
transpositions and their inverses. -/
theorem kohl_factorization_conjecture :
    {g : Equiv.Perm ℤ | IsResidueClassWiseAffine g} =
      (Subgroup.closure {g | IsClassShift g ∨ IsClassReflection g ∨ IsClassTransposition g} :
        Set (Equiv.Perm ℤ)) := by
  ext g
  exact ⟨fun hg => mem_cscrctGroup_of_rcwa hg, fun hg => cscrctGroup_le_rcwaGroup hg⟩

end Kourovka1759
