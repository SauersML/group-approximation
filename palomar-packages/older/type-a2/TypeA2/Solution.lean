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
public import TypeA2.Statement
public import TypeA2.Answer

/-!
# Fournier-Facio–Wu–Zaremsky Question 5.8: solution

This module proves the theorem that `TypeA2/Challenge.lean` states and `comparator-type-a2.json`
selects.

The module repeats the Challenge's shared block byte for byte.  The development module
`GroupApproximation.TypeA2.Statement` gives the same two definitions the same bodies
under `GroupApproximation.TypeA2`, so the bridges hold by `rfl`:
* `isTypeA2_iff`: `TypeA2.IsTypeA2 G S ↔ GroupApproximation.TypeA2.IsTypeA2 G S`;
* `actionKernel_eq`: `TypeA2.actionKernel G S = GroupApproximation.TypeA2.actionKernel G S`;
* `exists_isTypeA2_quotient_not_isFinitelyPresented_of`: the development's `Question58`
  gives the Challenge statement.

The Challenge theorem `exists_isTypeA2_quotient_not_isFinitelyPresented` applies the last
bridge to `GroupApproximation.TypeA2.question58` from `GroupApproximation.TypeA2.Answer`.
That module builds the witness from Thompson's group `F` acting on the positive dyadic
rationals.

The prose of this module was written by Claude (Anthropic).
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

/-- The Challenge's `IsTypeA2` is the development's `GroupApproximation.TypeA2.IsTypeA2`. -/
theorem isTypeA2_iff {G S : Type} [Group G] [MulAction G S] :
    IsTypeA2 G S ↔ GroupApproximation.TypeA2.IsTypeA2 G S :=
  Iff.rfl

/-- The Challenge's `actionKernel` is the development's
`GroupApproximation.TypeA2.actionKernel`. -/
theorem actionKernel_eq {G S : Type} [Group G] [MulAction G S] :
    actionKernel G S = GroupApproximation.TypeA2.actionKernel G S :=
  rfl

/-- The development's `GroupApproximation.TypeA2.Question58` gives the Challenge
statement: some group action `G ↷ S` of type [A₂] has a quotient `G ⧸ ker(G ↷ S)` that
is not finitely presented. -/
theorem exists_isTypeA2_quotient_not_isFinitelyPresented_of
    (h : GroupApproximation.TypeA2.Question58) :
    ∃ (G : Type) (_ : Group G) (S : Type) (_ : MulAction G S),
      IsTypeA2 G S ∧ ¬ Group.IsFinitelyPresented (G ⧸ actionKernel G S) :=
  h

/-- **Question 5.8 has a positive answer**: some group action `G ↷ S` of type [A₂]
has a quotient `G ⧸ ker(G ↷ S)` that is not finitely presented. -/
theorem exists_isTypeA2_quotient_not_isFinitelyPresented :
    ∃ (G : Type) (_ : Group G) (S : Type) (_ : MulAction G S),
      IsTypeA2 G S ∧ ¬ Group.IsFinitelyPresented (G ⧸ actionKernel G S) :=
  exists_isTypeA2_quotient_not_isFinitelyPresented_of GroupApproximation.TypeA2.question58

end TypeA2
