/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The definitions of the statement

The shared block repeats the definitions of `LocallyIndicableNonsofic/Challenge.lean` byte for byte. The proof files use this
copy, because the Challenge, whose theorem is not proved there, is imported by no file.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LocallyIndicableNonsofic/Challenge.lean` and `LocallyIndicableNonsofic/Defs.lean`)

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-- A group is locally indicable if every nontrivial finitely generated subgroup admits an
epimorphism onto `ℤ`. -/
def IsLocallyIndicable (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ

/-- The normalized Hamming distance: the proportion of points where two permutations differ. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- The normalized Hilbert–Schmidt distance of two unitary matrices. -/
noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  √((∑ i, ∑ j, ‖u.1 i j - v.1 i j‖ ^ 2) / n)

/-- A group is sofic if every finite subset has arbitrarily good approximations by permutations of
finite sets that keep distinct elements at distance at least `1/4` (Pestov, Theorem 3.5). -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → permDist (θ 1) 1 < ε) ∧
        ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 / 4 ≤ permDist (θ x) (θ y)

/-- A group is hyperlinear if every finite subset has arbitrarily good approximations by unitary
matrices that keep distinct elements at distance at least `1/4` (Pestov, Theorem 3.6). -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
        ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 / 4 ≤ hsDist (θ x) (θ y)

-- END SHARED BLOCK

end LocallyIndicableNonsofic
