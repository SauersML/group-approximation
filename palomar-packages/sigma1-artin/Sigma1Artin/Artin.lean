/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Sigma1Artin.Basic

/-!
# Basic facts about Artin groups

* `LabelledGraph.artin_relation`: the relation of an edge holds in the Artin group. For an even
  label `2 * n` it says `(u * v) ^ n = (v * u) ^ n` (`LabelledGraph.artin_relation_even`).
* `LabelledGraph.exists_character`: if all labels are even, then a character may have any values on
  the vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Sigma1Artin

/-! ### Artin relations -/

theorem map_alternating {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) :
    ∀ (n : ℕ) (x y : M), f (alternating n x y) = alternating n (f x) (f y)
  | 0, _, _ => map_one f
  | n + 1, x, y => by
    change f (x * alternating n y x) = f x * alternating n (f y) (f x)
    rw [map_mul, map_alternating f n y x]

theorem alternating_two_mul {M : Type*} [Monoid M] (x y : M) :
    ∀ n : ℕ, alternating (2 * n) x y = (x * y) ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => by
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h]
    change x * (y * alternating (2 * n) x y) = (x * y) ^ (n + 1)
    rw [alternating_two_mul x y n, pow_succ', mul_assoc]

namespace LabelledGraph

variable {V : Type*} (Γ : LabelledGraph V)

theorem living_adj {χ : Γ.ArtinGroup →* Multiplicative ℝ} {u v : V} :
    (Γ.living χ).Adj u v ↔ Γ.graph.Adj u v ∧ Γ.vertexValue χ u ≠ 0 ∧ Γ.vertexValue χ v ≠ 0 ∧
      ¬ Γ.IsDeadEdge χ u v :=
  Iff.rfl

/-- The relation of an edge holds in the Artin group. -/
theorem artin_relation {u v : V} (h : Γ.graph.Adj u v) :
    alternating (Γ.label s(u, v)) (PresentedGroup.of u : Γ.ArtinGroup) (PresentedGroup.of v) =
      alternating (Γ.label s(u, v)) (PresentedGroup.of v) (PresentedGroup.of u) := by
  have hmem : alternating (Γ.label s(u, v)) (FreeGroup.of u) (FreeGroup.of v) *
      (alternating (Γ.label s(u, v)) (FreeGroup.of v) (FreeGroup.of u))⁻¹ ∈ Γ.relators :=
    ⟨u, v, h, rfl⟩
  have h1 := PresentedGroup.one_of_mem hmem
  rw [map_mul, map_inv, map_alternating, map_alternating, mul_inv_eq_one] at h1
  exact h1

/-- The relation of an edge with the label `2 * n`. -/
theorem artin_relation_even {u v : V} (h : Γ.graph.Adj u v) {n : ℕ}
    (hn : Γ.label s(u, v) = 2 * n) :
    (PresentedGroup.of u * PresentedGroup.of v : Γ.ArtinGroup) ^ n =
      (PresentedGroup.of v * PresentedGroup.of u : Γ.ArtinGroup) ^ n := by
  have h1 := Γ.artin_relation h
  rwa [hn, alternating_two_mul, alternating_two_mul] at h1

/-- An Artin group of a finite graph is finitely generated. -/
theorem fg_artinGroup [Finite V] : Group.FG Γ.ArtinGroup := by
  rw [Group.fg_iff]
  exact ⟨_, PresentedGroup.closure_range_of Γ.relators, Set.finite_range _⟩

/-- A subgroup that contains all vertices is the whole Artin group. -/
theorem eq_top_of_vertices (K : Subgroup Γ.ArtinGroup)
    (h : ∀ v : V, (PresentedGroup.of v : Γ.ArtinGroup) ∈ K) : K = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of Γ.relators, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  exact h v

/-- If all labels are even, then there is a character with any given values on the vertices. -/
theorem exists_character (heven : ∀ u v, Γ.graph.Adj u v → Even (Γ.label s(u, v))) (f : V → ℝ) :
    ∃ χ : Γ.ArtinGroup →* Multiplicative ℝ,
      ∀ v, χ (PresentedGroup.of v) = Multiplicative.ofAdd (f v) := by
  have hrel : ∀ r ∈ Γ.relators, FreeGroup.lift (fun v => Multiplicative.ofAdd (f v)) r = 1 := by
    rintro r ⟨u, v, h, rfl⟩
    obtain ⟨n, hn⟩ := heven u v h
    rw [← two_mul] at hn
    rw [map_mul, map_inv, map_alternating, map_alternating, hn, alternating_two_mul,
      alternating_two_mul, mul_inv_eq_one, mul_comm]
  exact ⟨PresentedGroup.toGroup hrel, fun _ => PresentedGroup.toGroup.of hrel⟩

/-- A nonzero character has a living vertex. -/
theorem exists_vertexValue_ne_zero {χ : Γ.ArtinGroup →* Multiplicative ℝ} (hχ : χ ≠ 1) :
    ∃ v, Γ.vertexValue χ v ≠ 0 := by
  obtain ⟨_, ⟨v, rfl⟩, h⟩ :=
    exists_value_ne_zero (PresentedGroup.closure_range_of Γ.relators) hχ
  exact ⟨v, h⟩

end LabelledGraph

end Sigma1Artin
