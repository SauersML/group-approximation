/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index

/-!
# The definitions of the statement

The distance between permutations, permutation stability, LERF and amenability, word for word as in
the statement of the theorem, where their sources are explained.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BltQuestion86/Challenge.lean` and `BltQuestion86/Defs.lean`)

set_option autoImplicit false

namespace BltQuestion86

/-- The normalized Hamming distance on `Sym(n)`: the proportion of points at which `σ` and `τ`
differ (Definition 3.1). It is `0` for `n = 0`. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun x => σ x ≠ τ x).card : ℝ) / n

/-- The system of equations `w = 1`, `w ∈ ker π`, is stable in permutations (Definition 3.4 for
`E = ker π`). -/
def IsStablePresentation {m : ℕ} {Γ : Type} [Group Γ] (π : FreeGroup (Fin m) →* Γ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ E₀ : Finset (FreeGroup (Fin m)), (∀ w ∈ E₀, π w = 1) ∧
    ∀ (n : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∑ w ∈ E₀, permDist (FreeGroup.lift σ w) 1 ≤ δ →
      ∃ τ : Fin m → Equiv.Perm (Fin n), (∀ w, π w = 1 → FreeGroup.lift τ w = 1) ∧
        ∑ i, permDist (σ i) (τ i) ≤ ε

/-- A finitely generated group is permutation stable, or P-stable (Definition 3.11, Lemma 3.12). -/
def IsPermutationStable (Γ : Type) [Group Γ] : Prop :=
  ∃ (m : ℕ) (π : FreeGroup (Fin m) →* Γ), Function.Surjective π ∧ IsStablePresentation π

/-- `Γ` is LERF: every finitely generated subgroup is the intersection of the subgroups of finite
index that contain it. -/
def IsLERF (Γ : Type) [Group Γ] : Prop :=
  ∀ H : Subgroup Γ, H.FG → ∀ g : Γ, g ∉ H → ∃ K : Subgroup Γ, K.FiniteIndex ∧ H ≤ K ∧ g ∉ K

open scoped Classical in
/-- `Γ` is amenable (Følner's criterion): for every finite `S ⊆ Γ` and `ε > 0` there is a nonempty
finite `A ⊆ Γ` such that `g A` has at most `ε |A|` elements outside `A`, for every `g ∈ S`. -/
def IsAmenable (Γ : Type) [Group Γ] : Prop :=
  ∀ (S : Finset Γ) (ε : ℝ), 0 < ε → ∃ A : Finset Γ, A.Nonempty ∧
    ∀ g ∈ S, ((A.filter fun a => g * a ∉ A).card : ℝ) ≤ ε * A.card

-- END SHARED BLOCK

end BltQuestion86
