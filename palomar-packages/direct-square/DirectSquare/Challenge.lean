/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# A nontrivial finitely presented group isomorphic to its direct square

World of Groups, list of open problems, section "Finitely presented groups",
Problem FP2 (https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html):

> Can a non-trivial finitely presented group be isomorphic to its direct square?

The theorem below answers it: yes.

## Vocabulary

Every notion is Mathlib's; this file makes no definition.

* `Group.IsFinitelyPresented G`: for some `n` there is a surjective homomorphism
  from the free group on `n` letters to `G` whose kernel is the normal closure
  of a finite set.
* `Nontrivial G`: `G` has two different elements.
* `G × G` is the direct product with the componentwise multiplication, and
  `G ≃* G × G` is the type of group isomorphisms. `Nonempty` says that there is
  one.

## Scope, mismatches and limitations

* The group lives in `Type`. This is no restriction: a finitely presented group
  is countable.
* The theorem says that such a group exists. It does not say which one; the
  proof takes a Steinberg group `St_5(R)`.
* The proof goes through a finitely presented ring `R`, not zero, that is
  isomorphic to `R × R`. That statement is not part of this file.
* Two weaker questions follow, and neither is stated here. Problem 21.47 of the
  Kourovka Notebook asks for a finitely presented `G` isomorphic to `G × H` for
  some nontrivial `H`: take `H = G`. Problem 2 of D. Kołodziejczyk
  (arXiv:1411.1032) asks for a finitely presented group that is not weakly
  Hopfian, that is, `G = K ⋊ H` with `H` isomorphic to `G` and `K` not trivial:
  take the two factors of `G × G`. That question was answered before, by another
  group; see `README.md`. Problem 3 there, which also asks for a finite
  aspherical presentation, is not answered, and a group isomorphic to its square
  cannot answer it.
* This file makes no claim to be first. `README.md` names the nearest earlier
  work, and an announcement of 1986 about the weaker questions.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `DirectSquare/Challenge.lean` and `DirectSquare/Solution.lean`)

set_option autoImplicit false

namespace DirectSquare

-- END SHARED BLOCK

/-- There is a finitely presented group, not trivial, that is isomorphic to its
direct square. This answers Problem FP2 of the World of Groups list. -/
theorem exists_group_iso_square :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧ Nontrivial G ∧ Nonempty (G ≃* G × G) := by
  sorry

end DirectSquare
