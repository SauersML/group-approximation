/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Walls.Compose
public import ColdIsingPlusStart.Ising.Walls.Connected
public import ColdIsingPlusStart.Ising.Walls.Decompose

/-!
# Interfaces are the same as families of standard walls

The three parts of the correspondence together, over the base `ℤ^k` with `k ≥ 2` (dimension `k + 1`)
and with flat boundary condition.  A standard wall is a configuration with exactly one wall.

* `interface_family`: the standard walls of a connected interface are connected interfaces, and
  their sets of vertices are disjoint.
* `existsUnique_interface`: every finite set of standard walls that are connected interfaces, with
  disjoint sets of vertices, is the set of the standard walls of exactly one connected interface.

This description of interfaces is due to R. Dobrushin (1972).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Walls

variable {k : ℕ}

theorem facts_of_two_le (hk : 2 ≤ k) : Facts k := by
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact Decompose.facts

/-- **From an interface to its standard walls.** -/
theorem interface_family (hk : 2 ≤ k) {a : Cell k → Col} (ha : IsConfig 0 a)
    (hi : IsInterface a) :
    (∀ b ∈ family a, IsStandard b ∧ IsInterface b) ∧
      ∀ b ∈ family a, ∀ b' ∈ family a, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b')) := by
  have P : Facts k := facts_of_two_le hk
  have h := (family_of_config P P.tame_zero ha).1
  have h' := (isInterface_iff_of_zero hk P ha).1 hi
  exact ⟨fun b hb ↦ ⟨h.standard b hb, h' b hb⟩, h.apart⟩

/-- **From standard walls to exactly one interface.** -/
theorem existsUnique_interface (hk : 2 ≤ k) {F : Finset (Cell k → Col)}
    (hs : ∀ b ∈ F, IsStandard b ∧ IsInterface b)
    (hd : ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (vset (bad b)) (vset (bad b'))) :
    ∃! a : Cell k → Col, (IsConfig 0 a ∧ IsInterface a) ∧ family a = F := by
  have P : Facts k := facts_of_two_le hk
  obtain ⟨a, ⟨ha, hF⟩, huniq⟩ := existsUnique_config P (fun b hb ↦ (hs b hb).1) hd
  refine ⟨a, ⟨⟨ha, (isInterface_iff_of_zero hk P ha).2 fun b hb ↦ ?_⟩, hF⟩, ?_⟩
  · rw [hF] at hb
    exact (hs b hb).2
  · rintro a' ⟨⟨ha', -⟩, hF'⟩
    exact huniq a' ⟨ha', hF'⟩

end ColdIsing.Walls
