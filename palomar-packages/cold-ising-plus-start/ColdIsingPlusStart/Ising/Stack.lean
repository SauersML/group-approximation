/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours

/-!
# Surfaces as stacks of columns

The sites of `ℤ^(D+1)` are `up u z` with a cell `u` of the base `ℤ^D` and a height `z`.  A function
on the sites is the same as a family of columns.  Here is what the files on lowering a group of
walls have in common.

* `up`, `stack`: sites, and functions given by their columns.
* `Around`: the cells around a vertex of the base.
* `state`: the columns of a surface at given heights, one of them in part lowered by one.
* `Moved`: one surface arises from another by moving the sites inside their columns.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Stack

open LinkedSets Contours

variable {D : ℕ}

/-! ## 1. Sites over cells -/

section Up

/-- The site over the cell `u` at the height `z`. -/
def up (u : Site D) (z : ℤ) : Site (D + 1) :=
  Fin.cons z u

theorem exists_up (x : Site (D + 1)) : ∃ (u : Site D) (z : ℤ), x = up u z :=
  ⟨Fin.tail x, x 0, (Fin.cons_self_tail x).symm⟩

theorem up_vert (u : Site D) (z m : ℤ) :
    up u z + (Pi.single 0 m : Site (D + 1)) = up u (z + m) := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [Pi.add_apply, Pi.single_eq_same]
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
    rfl

theorem up_hor (u : Site D) (z : ℤ) (i : Fin D) :
    up u z + (Pi.single i.succ 1 : Site (D + 1)) = up (u + (Pi.single i 1 : Site D)) z := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
    rfl
  · change u j + (Pi.single i.succ 1 : Site (D + 1)) j.succ = u j + (Pi.single i 1 : Site D) j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · have h' : j.succ ≠ i.succ := fun h₀ ↦ h (Fin.succ_injective _ h₀)
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- The plaquette `b`, shifted vertically by `m`. -/
def lift (m : ℤ) (b : Bond (D + 1)) : Bond (D + 1) :=
  (b.1 + (Pi.single 0 m : Site (D + 1)), b.2)

theorem lift_square {x : Site (D + 1)} {i j : Fin (D + 1)} {b : Bond (D + 1)} (m : ℤ)
    (h : b ∈ square x i j) : lift m b ∈ square (x + (Pi.single 0 m : Site (D + 1))) i j := by
  have e : ∀ k : Fin (D + 1), x + (Pi.single k 1 : Site (D + 1)) + (Pi.single 0 m : Site (D + 1)) =
      x + (Pi.single 0 m : Site (D + 1)) + (Pi.single k 1 : Site (D + 1)) :=
    fun k ↦ add_right_comm _ _ _
  rcases mem_square.1 h with h | h | h | h
  · rw [h]
    exact mem_square.2 (Or.inl rfl)
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inl (Prod.ext (e i) rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inr (Prod.ext (e j) rfl))))

theorem lift_near {a b : Bond (D + 1)} (m : ℤ) (h : b ∈ near a) : lift m b ∈ near (lift m a) := by
  obtain ⟨x, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  exact mem_near.2 ⟨_, i, j, hij, lift_square m h₁, lift_square m h₂⟩

end Up

/-! ## 2. The cells around a vertex -/

section Around

variable {d : ℕ}

/-- `v` is one of the cells around the vertex `u + (1, …, 1)`. -/
def Around (u v : Site d) : Prop :=
  ∀ j, u j ≤ v j ∧ v j ≤ u j + 1

theorem step_le (i k : Fin d) :
    (0 : ℤ) ≤ (Pi.single i 1 : Site d) k ∧ (Pi.single i 1 : Site d) k ≤ 1 := by
  rw [Pi.single_apply]
  by_cases h : k = i
  · rw [ite_eq_left h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [ite_eq_right h]
    exact ⟨le_rfl, zero_le_one⟩

theorem step_add_le {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ 1 := by
  by_cases h : k = i
  · have h' : k ≠ j := fun e ↦ hij (h.symm.trans e)
    rw [Pi.single_eq_of_ne h', add_zero]
    exact (step_le i k).2
  · rw [Pi.single_eq_of_ne h, zero_add]
    exact (step_le j k).2

end Around

/-! ## 3. Columns -/

section Columns

/-- The surface with the columns `a`. -/
def stack (a : Site D → ℤ → ZMod 2) (x : Site (D + 1)) : ZMod 2 :=
  a (Fin.tail x) (x 0)

/-- Each site `(v, z)` is moved to `(v, θ v z)`. -/
def move (θ : Site D → ℤ → ℤ) (x : Site (D + 1)) : Site (D + 1) :=
  up (Fin.tail x) (θ (Fin.tail x) (x 0))

theorem up_tail (x : Site (D + 1)) : up (Fin.tail x) (x 0) = x :=
  Fin.cons_self_tail x

/-- The column `v` of `a` stands at the height `h v`, and the column `x₀` has already come down by
one at the heights below `z₀`. -/
def state (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ) (v : Site D) (y : ℤ) :
    ZMod 2 :=
  if v = x₀ ∧ y < z₀ then a v (y + 1 - h v) else a v (y - h v)

/-- One step of the sweep changes at most the site `(x₀, z₀)`. -/
theorem state_succ (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ) {v : Site D}
    {y : ℤ} (hne : ¬ (v = x₀ ∧ y = z₀)) : state a h x₀ (z₀ + 1) v y = state a h x₀ z₀ v y := by
  unfold state
  refine if_congr ⟨fun h' ↦ ⟨h'.1, ?_⟩, fun h' ↦ ⟨h'.1, ?_⟩⟩ rfl rfl
  · have h₁ : y ≠ z₀ := fun e ↦ hne ⟨h'.1, e⟩
    have h₂ := h'.2
    omega
  · have h₂ := h'.2
    omega

/-- The surface `t` arises from `s` by moving each site inside its column: the spin of `s` at
`(v, z)` is that of `t` at `(v, θ v z)`.  Around each vertex all sites are moved by the same amount,
with two exceptions.  Around a vertex all of whose cells belong to `C` nothing is said.  Around a
vertex all of whose cells belong to `K` the amounts may differ by one from a common value.  By
`onto`, each site `(v, y)` is reached by `θ v`, or else `(v, y + 1)` is reached and `t` has the same
spin at both. -/
structure Moved (C K : Set (Site D)) (s t : Site D → ℤ → ZMod 2) (θ : Site D → ℤ → ℤ) : Prop where
  bound : ∃ M : ℤ, ∀ v z, |θ v z - z| ≤ M
  onto : ∀ v y, (∃ z, θ v z = y) ∨ t v y = t v (y + 1) ∧ ∃ z, θ v z = y + 1
  around : ∀ u, (∀ v, Around u v → v ∈ C) ∨ (∀ v, Around u v → ∀ z, s v z = t v (θ v z)) ∧
    ∃ m : ℤ, (∀ v, Around u v → ∀ z, θ v z = z + m) ∨
      (∀ v, Around u v → v ∈ K) ∧ ∀ v, Around u v → ∀ z, z + m - 1 ≤ θ v z ∧ θ v z ≤ z + m + 1

end Columns

end ColdIsing.Stack
