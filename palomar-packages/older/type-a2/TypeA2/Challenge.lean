/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# A type [A₂] action whose image is not finitely presented

F. Fournier-Facio, X. Wu and M. C. B. Zaremsky, "Abstract twisted Brin–Thompson groups",
arXiv:2603.24687v2, ask as Question 5.8 (p. 27):

> Does there exist an example of a group action G ↷ S that is of type [A₂] such that
> G/ker(G ↷ S) is not finitely presented? (This is equivalent to the induced action of this
> quotient on S being not of type (A₂).)

The theorem below states that the answer is **yes**. This file only states it, with a deliberate
`sorry`; the proof is in `TypeA2/Solution.lean`.

## Why it was asked

The paper attaches to an action `G ↷ S` on a non-empty set an abstract twisted Brin–Thompson group,
which is finitely presented exactly when the action is of type [A₂] (Theorem B). In that case its
simple quotient is finitely presented exactly when `G/ker(G ↷ S)` is (Corollary 4.2). On p. 25 the
authors say that a priori this simple quotient need not be finitely presented, but that they "do not
know an explicit example where it fails".

## Vocabulary

The two definitions in the shared block are the only notions not taken from Mathlib.

* A group action `G ↷ S` is a `MulAction G S`, a left action.
* `actionKernel G S` is `ker(G ↷ S)`, the kernel of the permutation representation
  `MulAction.toPermHom G S : G →* Equiv.Perm S`. It consists of the elements of `G` that fix every
  point of `S`.
* Finite presentation is Mathlib's `Group.IsFinitelyPresented`: some surjection from a free group of
  finite rank has a finitely normally generated kernel.
* Finite generation of a stabilizer is Mathlib's `Subgroup.FG`.
* `IsTypeA2 G S` is Definition 1.3 of the paper with `n = 2` (pp. 2–3). There `G` acts on a non-empty
  set `S`, and the action is of type [A₂] when:
  (i) `G` is of type `F₂`;
  (ii) `Stab_G(T)` is of type `F_{2-|T|}` for every finite `T ⊆ S`;
  (iii) the diagonal action of `G` on `S²` has finitely many orbits.
  Every group is of type `F₀`, type `F₁` is finite generation, and type `F₂` is finite presentability
  (§1.2 of the paper). So:
  * (i) says that `G` is finitely presented;
  * in (ii), `T = ∅` repeats (i), a singleton `{s}` asks that `Stab_G(s)` be finitely generated, and
    `|T| ≥ 2` asks nothing, as the paper notes on p. 3;
  * (iii) says that the orbit space of `G` on `S × S` is finite.
  The paper does not say whether `Stab_G(T)` is the pointwise or the setwise stabilizer; for `n = 2`
  this makes no difference. The action need not be faithful, and an example for the question cannot
  be, because `G` itself is finitely presented. A faithful action of type [A₂] is called of type (A₂).

## Scope and limitations

* The theorem is an existence statement. The example, built from Thompson's group `F`, is described
  in `README.md` and in `TypeA2/Witness.lean`.
* Questions 5.7 and 5.9 of the paper are not treated. The equivalence in the parenthesis of
  Question 5.8 and the consequences for twisted Brin–Thompson groups are the paper's and are not
  formalized.
* Groups and sets are in `Type`. This loses nothing: for an action of type [A₂], `G` is finitely
  presented, hence countable, and `S` has finitely many orbits, hence is countable.
* The proof in `TypeA2/Solution.lean` may use only the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made. The prose of this file was written by Claude (Anthropic).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `TypeA2/Challenge.lean` and `TypeA2/Solution.lean`)

set_option autoImplicit false

namespace TypeA2

/-- An action of `G` on `S` of **type [A₂]** (Definition 1.3 of the paper, `n = 2`): `S` is
non-empty, `G` is finitely presented, every point stabilizer is finitely generated,
and the diagonal action of `G` on `S × S` has finitely many orbits.  The action need
not be faithful. -/
def IsTypeA2 (G S : Type) [Group G] [MulAction G S] : Prop :=
  Nonempty S ∧ Group.IsFinitelyPresented G ∧ (∀ s : S, (MulAction.stabilizer G s).FG) ∧
    Finite (MulAction.orbitRel.Quotient G (S × S))

/-- The kernel `ker(G ↷ S)` of an action: the kernel of `G →* Equiv.Perm S`, that is,
the elements of `G` that fix every point of `S`. -/
abbrev actionKernel (G S : Type) [Group G] [MulAction G S] : Subgroup G :=
  (MulAction.toPermHom G S).ker

-- END SHARED BLOCK

/-- **Question 5.8 has a positive answer**: some group action `G ↷ S` of type [A₂]
has a quotient `G ⧸ ker(G ↷ S)` that is not finitely presented. -/
theorem exists_isTypeA2_quotient_not_isFinitelyPresented :
    ∃ (G : Type) (_ : Group G) (S : Type) (_ : MulAction G S),
      IsTypeA2 G S ∧ ¬ Group.IsFinitelyPresented (G ⧸ actionKernel G S) := by
  sorry

end TypeA2
