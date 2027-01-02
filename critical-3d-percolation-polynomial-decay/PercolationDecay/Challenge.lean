/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Critical percolation on the cubic lattice: the one-arm probability decays polynomially

Bond percolation on `Z^3`: every edge between nearest neighbours is open with
probability `p`, independently. `bondCritical` is the infimum of the `p` at which
the origin lies in an infinite open cluster with positive probability.

The theorem: at `p = bondCritical` the probability that the origin is joined by
open edges to a point at sup-distance `n` is at most `C * n ^ (-α)` for some
`α > 0`.

A second theorem: for `p >= p_c` the probability that the origin lies in an
infinite open cluster is at most `C * (p - p_c) ^ β` for some `β > 0`.

The theorem is due to D. Demin (Zenodo 25143778, December 2026) and Yu Feng
(arXiv:2612.24674, December 2026). The definitions are those of OpenAI's
formalization that critical percolation on `Z^3` has no infinite cluster
(github.com/openai/math, commit a2bbc6fd79, Apache-2.0).

An edge is a pair of a point `x` and a direction `i`; it joins `x` to `step x i`.
-/

@[expose] public section

namespace OAI

open MeasureTheory ProbabilityTheory

namespace CriticalZ3

abbrev Vertex := Fin 3 → ℤ
abbrev Bond := Vertex × Fin 3
abbrev BondConfig := Bond → Bool

def step (x : Vertex) (i : Fin 3) : Vertex := fun j => x j + if i = j then 1 else 0

def BondOpen (ω : BondConfig) (x y : Vertex) : Prop :=
  (∃ i : Fin 3, y = step x i ∧ ω (x, i) = true) ∨
  (∃ i : Fin 3, x = step y i ∧ ω (y, i) = true)

def BondConnected (ω : BondConfig) (x y : Vertex) : Prop :=
  Relation.ReflTransGen (BondOpen ω) x y

def bondCluster (ω : BondConfig) (x : Vertex) : Set Vertex :=
  {y | BondConnected ω x y}

def bondInfiniteAt (x : Vertex) : Set BondConfig := {ω | (bondCluster ω x).Infinite}
noncomputable def parameter (p : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 p), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

noncomputable def bondLaw (p : ℝ) : Measure BondConfig :=
  Measure.infinitePi (fun _ : Bond => bernoulliMeasure true false (parameter p))

noncomputable def bondCritical : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)}

def cube (c : Vertex) (n : ℕ) : Set Vertex :=
  Set.Icc (fun i => c i - (n : ℤ)) (fun i => c i + (n : ℤ))

def cubeBoundary (c : Vertex) (n : ℕ) : Set Vertex :=
  {x | x ∈ cube c n ∧ ∃ i, x i = c i - (n : ℤ) ∨ x i = c i + (n : ℤ)}

end CriticalZ3

end OAI

namespace PercolationDecay

open MeasureTheory OAI.CriticalZ3

/-- Polynomial decay of the one-arm probability at the critical point of bond
percolation on the cubic lattice. -/
theorem critical_bond_one_arm_polynomial_decay :
    ∃ C α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (bondLaw bondCritical).real {ω | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y}
        ≤ C * (n : ℝ) ^ (-α) := by
  sorry

/-- The percolation probability grows at most like a power of `p - p_c` above the
critical point. In particular it vanishes at `p_c`. -/
theorem critical_bond_percolation_probability_le_power :
    ∃ C β : ℝ, 0 < β ∧ ∀ p ∈ Set.Icc bondCritical 1,
      (bondLaw p).real (bondInfiniteAt 0) ≤ C * (p - bondCritical) ^ β := by
  sorry

/-- The critical point is neither 0 nor 1, so the two theorems above are about a
genuine phase transition. -/
theorem bond_critical_point_nontrivial : 0 < bondCritical ∧ bondCritical < 1 := by
  sorry

end PercolationDecay
