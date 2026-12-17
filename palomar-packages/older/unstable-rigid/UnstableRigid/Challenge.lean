/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A finitely presented group that is testable by local statistics but not stable

O. Becker, A. Lubotzky and J. Mosheiff, *Testability in group theory*, Israel J. Math. 256 (2023),
arXiv:2204.04539, Problem 7 (Section 2.4):

> Is there an instable FR-BS-rigid finitely-generated group?

H. Bradford, *Groups with arbitrarily poor permutation stability*, arXiv:2604.14903v1, Question 5.3:

> Does there exist a finitely generated group which is not stable but which is polynomially testable?
> Does there exist a finitely presented example?

The two theorems below answer these questions: yes, and the group can be finitely presented. The proofs of
both use the same group, but the statements do not say so.

## Vocabulary

`FreeGroup`, `Equiv.Perm`, `Set.ncard` (the number of elements of a finite set), `Tendsto` and
`Group.IsFinitelyPresented` are Mathlib's. The other notions are transcribed from the first paper: formula
(1), Definitions 1.1, 1.4 and 2.1, Condition 3 of Proposition 1.3 and Algorithm 2. Only
`IsFixedRadiusBSRigidGroup`, `IsPolynomiallyTestable` and `IsPolynomiallyTestableGroup` have no numbered
definition there; how they are read is explained below. `Fin n` stands for `{1, …, n}`, and the free group has the generators `Fin k`.

## Scope, mismatches and limitations

* The paper defines fixed radius BS-rigidity for a set `E` of words and then speaks of an FR-BS-rigid
  group. The first theorem takes the strongest reading: every set of defining relators on every finite
  generating tuple is FR-BS-rigid. A finitely presented group is finitely generated, so there are such
  tuples and sets.
* Bradford gives no formal definition of "polynomially testable" and allows two meanings of the complexity
  of testing: that of the best algorithm, or that of the Local Statistics Matcher. The second theorem is about the Local Statistics Matcher, which is itself an
  algorithm in the sense of Definition 1.1. The number of queries is bounded by one query for each letter
  of each word of `P` and each sample. Running time is not bounded. The proof gives a bound of the form `C / ε`.
* The bound is asked for `ε ≤ 1`, because the growth as `ε → 0` is what matters. A separator for `ε = 1`
  also serves every larger `ε`.
* For `n = 0` there is no uniform point, so the statement about the matcher is for `n > 0`.
* The example is Baumslag's group `⟨a, b | (b a b⁻¹) a (b a b⁻¹)⁻¹ = a²⟩` (1969). It has very few finite
  quotients, and that is why it can be tested. It is not residually finite. For residually finite groups
  the questions are not answered here.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `UnstableRigid/Challenge.lean` and `UnstableRigid/Solution.lean`)

set_option autoImplicit false

namespace UnstableRigid

open Filter Topology

/-! ### Permutations and words -/

/-- The normalized Hamming distance of two permutations of a finite set `X`: the proportion of points
where they differ (formula (1) of the paper, with `X = {1, …, n}`). -/
noncomputable def permDist {X : Type*} (p q : Equiv.Perm X) : ℝ :=
  ({x : X | p x ≠ q x}.ncard : ℝ) / Nat.card X

/-- `σ` lies in `Sol_E(n)`: every word of `E` becomes the identity when the `i`-th free generator is
replaced by `σ i`. The value `w(σ)` of a word `w` is `FreeGroup.lift σ w`. -/
def IsSolution {k n : ℕ} (E : Set (FreeGroup (Fin k))) (σ : Fin k → Equiv.Perm (Fin n)) : Prop :=
  ∀ w ∈ E, FreeGroup.lift σ w = 1

/-- `σ` lies in `Sol_E^{≥ε}(n)`: every solution has distance at least `ε` from `σ`, where the distance
of two tuples is the sum of the distances of their entries. -/
def IsFar {k n : ℕ} (E : Set (FreeGroup (Fin k))) (ε : ℝ) (σ : Fin k → Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Fin k → Equiv.Perm (Fin n), IsSolution E τ → ε ≤ ∑ i, permDist (σ i) (τ i)

/-! ### Stability -/

/-- Definition 1.4(2) with Condition 3 of Proposition 1.3: a group `G` is stable (in permutations) if
every sequence of maps `f l : G → Sym(n l)` with `n l → ∞` that is asymptotically multiplicative is
asymptotically close to a sequence of homomorphisms. -/
def IsPermutationStable (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ → ℕ) (f : ∀ l, G → Equiv.Perm (Fin (n l))), Tendsto n atTop atTop →
    (∀ a b : G, Tendsto (fun l => permDist (f l (a * b)) (f l a * f l b)) atTop (𝓝 0)) →
    ∃ h : ∀ l, G →* Equiv.Perm (Fin (n l)),
      ∀ a : G, Tendsto (fun l => permDist (f l a) (h l a)) atTop (𝓝 0)

/-! ### Local statistics and rigidity -/

/-- The words of `P` that fix `x` are exactly the words of `A`. For `A ⊆ P` this says that
`Stab_σ(x) ∩ P = A`. -/
def HasLocalType {k n : ℕ} (P : Finset (FreeGroup (Fin k))) (σ : Fin k → Equiv.Perm (Fin n))
    (A : Finset (FreeGroup (Fin k))) (x : Fin n) : Prop :=
  ∀ w ∈ P, (FreeGroup.lift σ w x = x ↔ w ∈ A)

/-- The distribution `N_{σ,P}` on the subsets of `P`: the probability that `Stab_σ(x) ∩ P = A` for a
uniform point `x`. -/
noncomputable def localStatistics {k n : ℕ} (P : Finset (FreeGroup (Fin k)))
    (σ : Fin k → Equiv.Perm (Fin n)) (A : Finset (FreeGroup (Fin k))) : ℝ :=
  ({x : Fin n | HasLocalType P σ A x}.ncard : ℝ) / n

/-- The total variation distance of two distributions on the subsets of `P`. -/
noncomputable def totalVariation {k : ℕ} (P : Finset (FreeGroup (Fin k)))
    (θ₁ θ₂ : Finset (FreeGroup (Fin k)) → ℝ) : ℝ :=
  (∑ A ∈ P.powerset, |θ₁ A - θ₂ A|) / 2

/-- Definition 2.1: `E` is fixed radius BS-rigid (FR-BS-rigid) if there is one finite set `P` of words
such that for every `ε > 0` there is `δ > 0` with `d_TV(N_{σ,P}, N_{τ,P}) ≥ δ` for all `n`, all
`σ ∈ Sol_E^{≥ε}(n)` and all `τ ∈ Sol_E(n)`. -/
def IsFixedRadiusBSRigid {k : ℕ} (E : Set (FreeGroup (Fin k))) : Prop :=
  ∃ P : Finset (FreeGroup (Fin k)), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (σ τ : Fin k → Equiv.Perm (Fin n)), IsFar E ε σ → IsSolution E τ →
      δ ≤ totalVariation P (localStatistics P σ) (localStatistics P τ)

/-- `E` is a set of defining relators of the group `G` on the generating tuple `s`. -/
def IsPresentation {k : ℕ} (G : Type*) [Group G] (s : Fin k → G) (E : Set (FreeGroup (Fin k))) : Prop :=
  Subgroup.closure (Set.range s) = ⊤ ∧ Subgroup.normalClosure E = (FreeGroup.lift s).ker

/-- A group is called FR-BS-rigid here if every set of defining relators on every finite generating
tuple is FR-BS-rigid. This is the strongest reading of "FR-BS-rigid group". -/
def IsFixedRadiusBSRigidGroup (G : Type*) [Group G] : Prop :=
  ∀ (k : ℕ) (s : Fin k → G) (E : Set (FreeGroup (Fin k))), IsPresentation G s E → IsFixedRadiusBSRigid E

/-! ### The Local Statistics Matcher -/

/-- The empirical distribution of `Stab_σ(x_j) ∩ P` for the sample points `x_1, …, x_r`. -/
noncomputable def empiricalStatistics {k n r : ℕ} (P : Finset (FreeGroup (Fin k)))
    (σ : Fin k → Equiv.Perm (Fin n)) (x : Fin r → Fin n) (A : Finset (FreeGroup (Fin k))) : ℝ :=
  ({j : Fin r | HasLocalType P σ A (x j)}.ncard : ℝ) / r

/-- Algorithm 2, the Local Statistics Matcher for `E` with word set `P` and proximity parameter `δ`,
accepts `σ` on the sample `x`: the empirical distribution is within `δ` of `N_{τ,P}` for some solution
`τ`. -/
def MatcherAccepts {k n r : ℕ} (E : Set (FreeGroup (Fin k))) (P : Finset (FreeGroup (Fin k))) (δ : ℝ)
    (σ : Fin k → Equiv.Perm (Fin n)) (x : Fin r → Fin n) : Prop :=
  ∃ τ : Fin k → Equiv.Perm (Fin n), IsSolution E τ ∧
    totalVariation P (empiricalStatistics P σ x) (localStatistics P τ) ≤ δ

/-- The probability that the Local Statistics Matcher with `r` samples accepts `σ`: the proportion of
the `n ^ r` samples on which it accepts. -/
noncomputable def acceptanceProbability {k n : ℕ} (E : Set (FreeGroup (Fin k)))
    (P : Finset (FreeGroup (Fin k))) (r : ℕ) (δ : ℝ) (σ : Fin k → Equiv.Perm (Fin n)) : ℝ :=
  ({x : Fin r → Fin n | MatcherAccepts E P δ σ x}.ncard : ℝ) / (n : ℝ) ^ r

/-- The Local Statistics Matcher with these parameters is a `(Sol_E, Sol_E^{≥ε})`-separator
(Definition 1.1): it accepts solutions with probability at least `0.99`, and it rejects tuples at
distance at least `ε` from all solutions with probability at least `0.99`. -/
def MatcherSeparates {k : ℕ} (E : Set (FreeGroup (Fin k))) (P : Finset (FreeGroup (Fin k))) (r : ℕ)
    (δ ε : ℝ) : Prop :=
  ∀ (n : ℕ) (σ : Fin k → Equiv.Perm (Fin n)), 0 < n →
    (IsSolution E σ → 99 / 100 ≤ acceptanceProbability E P r δ σ) ∧
    (IsFar E ε σ → acceptanceProbability E P r δ σ ≤ 1 / 100)

/-- An upper bound for the number of queries of the matcher: for each of the `r` samples and each word
of `P`, one query for each letter. -/
def queryBound {k : ℕ} (P : Finset (FreeGroup (Fin k))) (r : ℕ) : ℕ :=
  r * ∑ w ∈ P, w.norm

/-- `E` is polynomially testable by the Local Statistics Matcher: for every `ε ∈ (0, 1]` some choice of
the parameters gives a separator that makes at most `C * (1/ε)^d` queries, with `C` and `d` independent
of `ε` and of `n`. -/
def IsPolynomiallyTestable {k : ℕ} (E : Set (FreeGroup (Fin k))) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (P : Finset (FreeGroup (Fin k))) (r : ℕ) (δ : ℝ), 0 < δ ∧
      (queryBound P r : ℝ) ≤ C * (1 / ε) ^ d ∧ MatcherSeparates E P r δ ε

/-- A group is called polynomially testable here if every set of defining relators on every finite
generating tuple is polynomially testable by the Local Statistics Matcher. -/
def IsPolynomiallyTestableGroup (G : Type*) [Group G] : Prop :=
  ∀ (k : ℕ) (s : Fin k → G) (E : Set (FreeGroup (Fin k))), IsPresentation G s E →
    IsPolynomiallyTestable E

-- END SHARED BLOCK

/-- **Becker, Lubotzky and Mosheiff, *Testability in group theory*, Problem 7.** There is a finitely
presented group that is FR-BS-rigid and not stable. -/
theorem becker_lubotzky_mosheiff_problem_7 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ¬ IsPermutationStable G ∧ IsFixedRadiusBSRigidGroup G := by
  sorry

/-- **Bradford, *Groups with arbitrarily poor permutation stability*, Question 5.3**, in the reading with
the Local Statistics Matcher. There is a finitely presented group that is polynomially testable and not
stable. -/
theorem bradford_question_5_3 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ¬ IsPermutationStable G ∧ IsPolynomiallyTestableGroup G := by
  sorry

end UnstableRigid
