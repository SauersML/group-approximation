/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# An infinite shift-similar group that is not strongly shift-similar

B. Mallery and M. C. B. Zaremsky, *Houghton-like groups from "shift-similar" groups*,
arXiv:2202.00822v2 (24 October 2024), Question 3.18, p. 16:

> Does there exist an infinite shift-similar group that is not strongly shift-similar?

The theorem below answers it: yes. The sentence before the question says of the germ shifting map
that "it is not clear to us whether it is always surjective. We see no reason why it should always
be the case, but we do not know of an example where it is not."

## Vocabulary

`Equiv.Perm ℕ`, `Subgroup` and `Infinite` are Mathlib's. The definitions below are transcribed from
Definitions 3.1, 3.14 and 3.17 of the paper; each names its place.

## Scope, mismatches and limitations

* The paper numbers `ℕ` from `1`, Mathlib from `0`. The definitions use only the order of `ℕ`, so
  this is a renumbering; the paper's `ψ_1` is `shiftingMap 0`.
* A shift-similar group is read as a subgroup of `Sym(ℕ)`, as in Definitions 3.1 and 3.17. Remark 3.2
  of the paper also calls an abstract group shift-similar if it has some shift-similar embedding.
  Nothing is claimed here about all embeddings of one abstract group.
* The example that proves the theorem is not finitely generated. The question does not ask for
  finite generation; for finitely generated groups it is not answered here.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `ShiftSimilar/Challenge.lean` and `ShiftSimilar/Solution.lean`)

set_option autoImplicit false

namespace ShiftSimilar

/-- The bijection `s_j : ℕ → ℕ ∖ {j}` of Definition 3.1: it sends `i` to `i` for `i < j` and to
`i + 1` for `i ≥ j`. -/
def skipAt (j i : ℕ) : ℕ :=
  if i < j then i else i + 1

/-- The inverse of `skipAt j` on `ℕ ∖ {j}`. Its value at `j` itself is never used. -/
def unskipAt (j i : ℕ) : ℕ :=
  if i ≤ j then i else i - 1

theorem skipAt_ne (j i : ℕ) : skipAt j i ≠ j := by
  unfold skipAt
  split_ifs <;> omega

theorem unskipAt_skipAt (j i : ℕ) : unskipAt j (skipAt j i) = i := by
  unfold unskipAt skipAt
  split_ifs <;> omega

theorem skipAt_unskipAt {j i : ℕ} (h : i ≠ j) : skipAt j (unskipAt j i) = i := by
  unfold unskipAt skipAt
  split_ifs <;> omega

/-- The shifting map `ψ_j` of Definition 3.1: `ψ_j(g) = s_{g(j)}⁻¹ ∘ g ∘ s_j`. Delete `j` from the
domain and `g j` from the range, and number both sets by `ℕ` again. -/
def shiftingMap (j : ℕ) (g : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun i := unskipAt (g j) (g (skipAt j i))
  invFun i := unskipAt j (g.symm (skipAt (g j) i))
  left_inv i := by
    have h : g (skipAt j i) ≠ g j := fun e => skipAt_ne j i (g.injective e)
    change unskipAt j (g.symm (skipAt (g j) (unskipAt (g j) (g (skipAt j i))))) = i
    rw [skipAt_unskipAt h, Equiv.symm_apply_apply, unskipAt_skipAt]
  right_inv i := by
    have h : g.symm (skipAt (g j) i) ≠ j := fun e =>
      skipAt_ne (g j) i ((Equiv.symm_apply_eq g).mp e)
    change unskipAt (g j) (g (skipAt j (unskipAt j (g.symm (skipAt (g j) i))))) = i
    rw [skipAt_unskipAt h, Equiv.apply_symm_apply, unskipAt_skipAt]

/-- Definition 3.1: a group `G` of permutations of `ℕ` is shift-similar if `ψ_j(g) ∈ G` for all
`g ∈ G` and all `j`. -/
def IsShiftSimilar (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ g ∈ G, ∀ j : ℕ, shiftingMap j g ∈ G

/-- Two permutations of `ℕ` have the same germ at infinity: they agree from some point on, that is,
outside a finite set (Definition 3.14 and the sentence after it). -/
def SameGerm (g h : Equiv.Perm ℕ) : Prop :=
  ∃ m : ℕ, ∀ i : ℕ, m ≤ i → g i = h i

/-- Definition 3.17: an infinite shift-similar group `G` is strongly shift-similar if the germ
shifting map `ψ_∞`, which sends the germ of `h` to the germ of `ψ_j(h)`, is surjective: every element
of `G` has the germ of some `ψ_j(h)` with `h ∈ G`. The germ of `ψ_j(h)` does not depend on `j`
(Lemma 3.15), so the first shifting map is used. -/
def IsStronglyShiftSimilar (G : Subgroup (Equiv.Perm ℕ)) : Prop :=
  Infinite G ∧ IsShiftSimilar G ∧ ∀ g ∈ G, ∃ h ∈ G, SameGerm (shiftingMap 0 h) g

-- END SHARED BLOCK

/-- **Mallery and Zaremsky, Question 3.18.** There is an infinite shift-similar group that is not
strongly shift-similar. -/
theorem mallery_zaremsky_question_3_18 :
    ∃ G : Subgroup (Equiv.Perm ℕ),
      Infinite G ∧ IsShiftSimilar G ∧ ¬ IsStronglyShiftSimilar G := by
  sorry

end ShiftSimilar
