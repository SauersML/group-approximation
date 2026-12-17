/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.GroupCount
public import ColdIsingPlusStart.Ising.PathMass
public import ColdIsingPlusStart.Ising.TypicalInterfaces

/-!
# The loss for an interface

In `Ising/PathMass` the loss of probability on the way is bounded with `loss`, a sum over the
plaquettes of the interface `U` in which those far from a set `Q` of cells count little.  Here this
sum is bounded by what is seen of the interface from `Q`.

* `card_visible_le_card`: a crude bound for the number of all plaquettes that count.
* `loss_le_seen`: the loss is at most what is seen of `U` from `Q`, up to a small term.  Over each
  cell there is one plaquette, and those of the walls.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.PathLoss

open Frame TypicalInterfaces
open Compare (loss visible)
open Contours (Site Bond spins touching near)

/-- The number of the plaquettes that count is at most a constant times the number of the sites. -/
theorem card_visible_le_card {d : ℕ} (Λ : Finset (Site d)) (τ : Site d → ZMod 2) :
    (visible Λ τ).card ≤ 2 * d * Λ.card * (8 * d) :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (8 * d) fun b _ ↦ Contours.card_near_le b).trans
      (Nat.mul_le_mul_right _ (Bubbles.card_touching_le Λ)))

variable {k : ℕ} {Λ U : Finset (Site (k + 1))} {β : ℝ}

/-- The spins of an interface, from its walls. -/
theorem spins_eq_walls (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) :
    spins (ground k) U = Columns.spinsOf (Groups.conf (wallsOf U)) := by
  rw [(walls_of_interface hk hU).2.1]
  exact (Columns.spinsOf_columns (spins (ground k) U)).symm

/-- **The loss is at most what is seen of the interface from `Q`**, up to a small term. -/
theorem loss_le_seen (hk : 2 ≤ k) (hβ : 4 ≤ β) (hU : U ∈ flatInterfaces Λ)
    (D : Finset (Site (k + 1))) (Q : Finset (Site k)) (n : ℕ) : ∃ W : Finset (Site k),
      loss β Q n (visible D (spins (ground k) U)) ≤ seen U Q W +
        (visible D (spins (ground k) U)).card * Real.exp (-β / 4 * n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = visible D (spins (ground k) U) := ⟨_, rfl⟩
  have hN : ∀ v ∈ P.image (fun p ↦ (Fin.tail p.1 : Site k)),
      ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) ≤
        1 + (Groups.load Groups.plaqs (wallsOf U) v : ℝ) := by
    intro v _
    have h := GroupGas.card_visible_le (Λ := D) hk (walls_of_interface hk hU).1 v
    rw [← spins_eq_walls hk hU, ← hP] at h
    exact_mod_cast h
  rw [← hP]
  exact ⟨_, PathMass.loss_le_sum hβ n
    (fun p hp ↦ Finset.mem_image_of_mem (fun p : Bond (k + 1) ↦ (Fin.tail p.1 : Site k)) hp) hN⟩

end ColdIsing.PathLoss
