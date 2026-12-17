/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Walk

/-!
# The lazy walk on a Cayley graph

Let `S` be a finite set of elements of a group that contains the inverse of each of its elements,
and does not contain the unit. Then in Mathlib's Cayley graph `SimpleGraph.mulCayley S` the
neighbours of `x` are the elements `x * s` with `s` in `S`. So the graph is regular of degree `#S`,
it is transitive, and a step of the walk is the multiplication by a random element of `S`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

open scoped Matrix

universe u

/-! ### Bounds for the diameter -/

section Path

variable {V : Type u} {G : SimpleGraph V}

theorem edist_trans {x y z : V} {a b : ℕ} (h1 : G.edist x y ≤ a) (h2 : G.edist y z ≤ b) :
    G.edist x z ≤ ((a + b : ℕ) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h1 h2)

theorem connected_and_diam_le [Nonempty V] {n : ℕ} (h : ∀ x y, G.edist x y ≤ n) :
    G.Connected ∧ G.diam ≤ n := by
  have h1 : G.ediam ≤ n := SimpleGraph.ediam_le_of_edist_le h
  exact ⟨SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h1),
    ENat.toNat_le_of_le_natCast h1⟩

end Path

/-! ### Cayley graphs -/

variable {Γ : Type u} [Group Γ]

/-- **Cayley graphs are transitive**, by the multiplications from the left. -/
theorem isTransitive_mulCayley (S : Set Γ) : IsTransitive (SimpleGraph.mulCayley S) := by
  intro x y
  refine ⟨⟨Equiv.mulLeft (y * x⁻¹), fun {a b} => ?_⟩, ?_⟩
  · change (SimpleGraph.mulCayley S).Adj (y * x⁻¹ * a) (y * x⁻¹ * b) ↔ _
    exact SimpleGraph.mulCayley_adj_mul_iff_right
  · change y * x⁻¹ * x = y
    exact inv_mul_cancel_right y x

/-- A set that contains the inverse of each of its elements, but not the unit. -/
structure IsSymm (S : Finset Γ) : Prop where
  one_notMem : (1 : Γ) ∉ S
  inv_mem : ∀ s ∈ S, s⁻¹ ∈ S

variable {S : Finset Γ}

theorem IsSymm.adj_iff (hS : IsSymm S) (x y : Γ) :
    (SimpleGraph.mulCayley (S : Set Γ)).Adj x y ↔ x⁻¹ * y ∈ S := by
  rw [SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Finset.mem_coe.mp h
    · have h1 := hS.inv_mem _ (Finset.mem_coe.mp h)
      rwa [mul_inv_rev, inv_inv] at h1
  · intro h
    refine ⟨fun e => hS.one_notMem ?_, Or.inl (Finset.mem_coe.mpr h)⟩
    rwa [e, inv_mul_cancel] at h

theorem IsSymm.neighborFinset_eq (hS : IsSymm S) (x : Γ)
    [Fintype ((SimpleGraph.mulCayley (S : Set Γ)).neighborSet x)] :
    (SimpleGraph.mulCayley (S : Set Γ)).neighborFinset x = S.map (mulLeftEmbedding x) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, hS.adj_iff, Finset.mem_map]
  constructor
  · intro h
    exact ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩
  · rintro ⟨s, hs, rfl⟩
    change x⁻¹ * (x * s) ∈ S
    rwa [inv_mul_cancel_left]

theorem IsSymm.degree_eq (hS : IsSymm S) (x : Γ)
    [Fintype ((SimpleGraph.mulCayley (S : Set Γ)).neighborSet x)] :
    (SimpleGraph.mulCayley (S : Set Γ)).degree x = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hS.neighborFinset_eq, Finset.card_map]

theorem IsSymm.edist_mul_le (hS : IsSymm S) (x : Γ) {s : Γ} (hs : s ∈ S) :
    (SimpleGraph.mulCayley (S : Set Γ)).edist x (x * s) ≤ ((1 : ℕ) : ℕ∞) := by
  rw [Nat.cast_one]
  refine (SimpleGraph.edist_eq_one_iff_adj.mpr ((hS.adj_iff _ _).mpr ?_)).le
  rwa [inv_mul_cancel_left]

/-- **A step of the walk** is the multiplication by a random element of `S`. -/
theorem IsSymm.lazyWalk_mulVec [Fintype Γ] (hS : IsSymm S) (F : Γ → ℝ) (x : Γ) :
    (lazyWalk (SimpleGraph.mulCayley (S : Set Γ)) *ᵥ F) x =
      1 / 2 * F x + 1 / 2 * (1 / (S.card : ℝ) * ∑ s ∈ S, F (x * s)) := by
  have h : ∑ y ∈ S.map (mulLeftEmbedding x), F y = ∑ s ∈ S, F (x * s) :=
    Finset.sum_map S (mulLeftEmbedding x) F
  rw [MixingDiameter.lazyWalk_mulVec, sum_simpleWalk_mul, hS.degree_eq, hS.neighborFinset_eq, h]

end MixingDiameter
