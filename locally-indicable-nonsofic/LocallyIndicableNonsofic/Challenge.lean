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
# A locally indicable group that is not hyperlinear, so not sofic

D. Kielak, B. Sun, *Agrarian and ℓ²-Betti numbers of locally indicable groups, with a twist*,
Math. Ann. 390 (2024), 3567–3619, Introduction, after Corollary 1.3, verbatim:

> We remark that it is unclear whether the main result of [4] generalises our Theorem 4.4 as it is
> currently unknown if locally indicable groups are sofic.

The theorem answers this: there is a finitely generated locally indicable group that is not sofic.
It is not even hyperlinear, which says more, because sofic groups are hyperlinear.

## Vocabulary

* `Group.FG` and `Subgroup.FG` are Mathlib's; `Multiplicative ℤ` is the group `ℤ`, written
  multiplicatively.
* `IsLocallyIndicable` is the definition of Kielak and Sun (Introduction).
* `IsSofic` and `IsHyperlinear` are the conditions of Theorems 3.5 and 3.6 in V. G. Pestov,
  *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, with the metrics of his
  Examples 2.3 and 2.7. He states that they are equivalent to his definitions by metric
  ultraproducts, and that the constant `1/4` is arbitrary (Remark 3.7). Kielak and Sun do not
  define "sofic"; we take the usual meaning.

## Scope, mismatches and limitations

* Pestov's maps are defined on `F` only. Here they are defined on `G`, and nothing is asked outside
  `F`; this is the same.
* The theorem says that such a group exists. It does not say which locally indicable groups are
  sofic.
* The proof is in `LocallyIndicableNonsofic/Solution.lean`. It may use only Lean's three standard
  axioms `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml`.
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

/-- There is a finitely generated locally indicable group that is not hyperlinear, and so not
sofic. In particular, locally indicable groups need not be sofic. -/
theorem main_result :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ IsLocallyIndicable G ∧ ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  sorry

end LocallyIndicableNonsofic
