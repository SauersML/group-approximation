/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Cat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Chain complexes with a basis, and the category of such a complex: the definitions

`DirCx` is a finite augmented directed complex with a basis, `Cell` is an arrow of the category
`νK`, both after R. Steiner, *Omega-categories and chain complexes*, arXiv:math/0403237, Definitions
2.8 and 3.1. `Good` says that the basis is unital and strongly loop-free (Definitions 3.4 and 3.6).

Two remarks on the comparison with the printed definitions. The augmentation is 1 on every basis
element of dimension 0; for a unital basis this holds anyway. And the condition `pos` of `Good` is
not in Steiner's text; it follows from `unital`, because an empty half of a boundary would make all
halves below it empty.

This file contains definitions only.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

/-- A finite augmented directed complex with a basis. `bd true b a`, `bd false b a` say how often
`a` occurs in the target and in the source half of the boundary of `b`. -/
structure DirCx where
  B : Type
  [fin : Fintype B]
  [dec : DecidableEq B]
  dim : B → ℕ
  bd : Bool → B → B → ℕ
  bd_dim : ∀ e b a, bd e b a ≠ 0 → dim a + 1 = dim b
  bd_disj : ∀ b a, bd false b a = 0 ∨ bd true b a = 0
  bd_bd : ∀ c a, ∑ b, ((bd true c b : ℤ) - bd false c b) * ((bd true b a : ℤ) - bd false b a) = 0
  aug : ∀ b, dim b = 1 → ∑ a, bd true b a = ∑ a, bd false b a

attribute [instance] DirCx.fin DirCx.dec

namespace DirCx

variable (K : DirCx)

/-- The boundary, as an integer matrix. -/
def d (b a : K.B) : ℤ := (K.bd true b a : ℤ) - K.bd false b a

/-- The arrows of Steiner's category `νK` (Definition 2.8). `x false`, `x true` are the source
and the target halves in all dimensions at once. -/
@[ext] structure Cell where
  x : Bool → K.B → ℕ
  aug : ∀ e, ∑ b with K.dim b = 0, x e b = 1
  bdry : ∀ e a, ∑ b, (x e b : ℤ) * K.d b a = (x true a : ℤ) - x false a

/-- One step down: the source or the target half of the boundary of a chain (Definition 3.1). -/
def half (e : Bool) (c : K.B → ℕ) : K.B → ℕ := fun a =>
  (if e then ∑ b, (c b : ℤ) * K.d b a else -∑ b, (c b : ℤ) * K.d b a).toNat

/-- What we need of a complex: both halves of every boundary are there (no identities), the basis
is strongly loop-free (Definition 3.6, the order is given by the numbers `r`) and unital
(Definition 3.4). -/
structure Good : Prop where
  pos : ∀ e b, 0 < K.dim b → ∃ a, K.bd e b a ≠ 0
  order : ∃ r : K.B → ℕ, ∀ a b,
    (K.bd false b a ≠ 0 → r a < r b) ∧ (K.bd true b a ≠ 0 → r b < r a)
  unital : ∀ e b, ∑ a with K.dim a = 0, (K.half e)^[K.dim b] (Pi.single b 1) a = 1

end DirCx

end HenryConjecture641.Lib
