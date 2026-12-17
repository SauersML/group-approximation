/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A finitely presented group that is not sofic, not hyperlinear and not MF

These three properties say that finite objects can imitate a group: permutations of finite sets
(sofic), or unitary matrices of finite size, with errors that are small on average (hyperlinear) or
for every vector (MF). `main_result` says that some finitely presented group has none of them.

The existence of such groups was known before. For groups that are not sofic see OpenAI, *Nonsofic
groups exist* (2026); for groups that are not hyperlinear J. Liu (2026) and V. Alekseev, J. Liu and
A. Thom, arXiv:2609.37761; for groups that are not MF Sauers (2026) and C. Eckhardt,
arXiv:2608.28772. The higher Brin–Thompson groups `nV`, for large `n`, have none of the three
properties (R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio, arXiv:2610.09524), and
they are finitely presented (J. Hennig and F. Matucci, arXiv:1105.3714). What is given here is
another proof, for another group, in which one short argument excludes all three properties.

## Vocabulary

* `Group.IsFinitelyPresented`, `Matrix.unitaryGroup` and the operator norm of a matrix are Mathlib's.
* `IsSofic` and `IsHyperlinear` are the conditions of Theorems 3.5 and 3.6 in V. G. Pestov,
  *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, with the metrics of his
  Examples 2.3 and 2.7. He asks for the distance `1/4` between different elements and says that this
  number is arbitrary (Remark 3.7). Here every fixed `δ > 0` is allowed.
* `IsMF` is Definition 2.7 in J. R. Carrión, M. Dadarlat and C. Eckhardt, *On groups with
  quasidiagonal C*-algebras*, J. Funct. Anal. 265 (2013), arXiv:1210.4050, written out: the group
  embeds in the unitary group of `∏ M_{d n}(ℂ) / ⨁ M_{d n}(ℂ)`.

## Scope, mismatches and limitations

* The theorem says that a group exists and does not describe it. The proof gives it by ten
  generators and finitely many relations.
* Pestov's maps are defined on `F` only. Here they are defined on `G`, and nothing is asked outside
  `F`; this is the same.
* In `IsMF` the elements of the quotient are represented by sequences of unitary matrices. This uses
  the standard fact that every unitary element of the quotient has such a representative. The sizes
  `d n` need not increase, so `IsMF` asks for no more than the printed definition.
* The proof may use only Lean's three standard axioms `propext`, `Classical.choice` and
  `Quot.sound`. No human expert has reviewed this work.
-/

@[expose] public section


set_option autoImplicit false

namespace HotelGroupNotHyperlinear

/-- The normalized Hamming distance: the proportion of points where two permutations differ. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- The normalized Hilbert–Schmidt distance of two unitary matrices. -/
noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  √((∑ i, ∑ j, ‖u.1 i j - v.1 i j‖ ^ 2) / n)

open scoped Matrix.Norms.L2Operator in
/-- The distance of two unitary matrices in the operator norm: the greatest length of `u x - v x`
for vectors `x` of length `1`. -/
noncomputable def opDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ := ‖u.1 - v.1‖

/-- A group is sofic if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by permutations of finite sets that keep different elements at distance at least `δ`
(Pestov, Theorem 3.5 and Remark 3.7). The number `δ` depends on the group only. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → permDist (θ 1) 1 < ε) ∧
        ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ permDist (θ g) (θ h)

/-- A group is hyperlinear if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by unitary matrices that keep different elements at distance at least `δ`, for the
Hilbert–Schmidt distance (Pestov, Theorem 3.6 and Remark 3.7). -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
        (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
          ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ hsDist (θ g) (θ h)

/-- A countable group is MF if it embeds in the unitary group of `∏ M_{d n}(ℂ) / ⨁ M_{d n}(ℂ)` for a
sequence of sizes `d n ≥ 1` (Carrión, Dadarlat and Eckhardt, Definition 2.7). The sequence
`θ 0 g, θ 1 g, …` represents the image of `g`. The second line says that `g ↦ θ g` respects products
in the quotient, and the last one that only `1` goes to `1`. -/
def IsMF (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (θ : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
    (∀ g h, Filter.Tendsto (fun n => opDist (θ n g * θ n h) (θ n (g * h))) Filter.atTop (nhds 0)) ∧
      ∀ g, g ≠ 1 → ¬ Filter.Tendsto (fun n => opDist (θ n g) 1) Filter.atTop (nhds 0)


/-- There is a finitely presented group that is not sofic, not hyperlinear and not MF. -/
def main_result_statement : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ¬ IsSofic G ∧ ¬ IsHyperlinear G ∧ ¬ IsMF G

end HotelGroupNotHyperlinear
