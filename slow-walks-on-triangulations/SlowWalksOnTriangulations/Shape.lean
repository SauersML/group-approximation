/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoMove
public import SlowWalksOnTriangulations.Profile

/-!
# The plane tree of a cladogram

A cladogram has no order of the two branches at a node. `shape S T` is a plane binary tree that is
obtained from the clusters of `T` inside `S` by choosing an order at every node. Another choice gives a
tree that differs by exchanges of branches (`Swap`), so `ψ (shape S T)` does not depend on the choices
if `ψ` does not change under `Swap`. This file has only the definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open scoped BinaryTree

/-- `ψ` does not change when the two branches at one node are exchanged. -/
def SwapInvariant (ψ : BinaryTree Unit → ℝ) : Prop := ∀ t t', Swap t t' → ψ t = ψ t'

open Classical in
/-- The plane tree of the clusters inside `S`, cut off after `k` steps. -/
noncomputable def shapeAux {α : Type*} [DecidableEq α] :
    ℕ → Finset α → Finset (Finset α) → BinaryTree Unit
  | 0, _, _ => .nil
  | k + 1, S, T =>
    if h : ∃ A, A ∈ T ∧ A ⊆ S ∧ S \ A ∈ T then
      shapeAux k h.choose T △ shapeAux k (S \ h.choose) T
    else .nil

/-- The plane tree of the clusters of `T` inside `S`, for some order of the branches. -/
noncomputable def shape {α : Type*} [DecidableEq α] (S : Finset α) (T : Finset (Finset α)) :
    BinaryTree Unit :=
  shapeAux S.card S T

end SlowWalksOnTriangulations
