/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Proof of the statements in `UnstableRigid/Challenge.lean`

The shared block repeats the Challenge's definitions byte for byte: the registry compares the two files
constant by constant, and the Challenge may import nothing but Mathlib.

Let `Γ = ⟨a, b | (b a b⁻¹) a (b a b⁻¹)⁻¹ = a²⟩`.

* In a finite group the relation forces `a = 1` (`eq_one_of_relation`). If `a` has order `m` then so has
  `c = b a b⁻¹`, and `a = c ^ m a c ^ (-m) = a ^ (2 ^ m)`. So `m` divides `2 ^ m - 1`, and this is possible
  only for `m = 1`.
* `Γ` is not stable (`not_isPermutationStable_baumslagGroup`). On `ℤ/M × ℤ/M` with `M` odd let
  `A (x, y) = (x + 1, y)`, `C (x, y) = (2 x, y + 1)` and `B (x, y) = (2 ^ x y, x)`. Then `C A C⁻¹ = A²`, and
  `B A B⁻¹` differs from `C` at a proportion of at most `1 / M` of the points. So `(A, B)` violates the
  relation at a proportion of at most `2 / M` of the points, but `A` moves every point.
* So every homomorphism `h` from `Γ` to a finite group is `g ↦ h(b) ^ e(g)`, where `e : Γ → ℤ` sends `a` to
  `0` and `b` to `1` (`map_eq_zpow`). Let `s_1, …, s_k` generate `Γ`, and let `u` be a word with value `b`.
  The test words are `p_i = s_i⁻¹ u ^ e(s_i)`. Solutions satisfy them. For any tuple `σ` the powers
  `u(σ) ^ e(s_i)` form a solution, and `p_i(σ)` moves exactly the points where `σ_i` differs from it. So a
  tuple at distance at least `ε` from all solutions violates some `p_i` at a proportion of at least
  `ε / (k + 1)` of the points (`exists_isTestSet`).
* Both theorems follow from this by counting.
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

/-! ### The normalized Hamming distance -/

theorem permDist_nonneg {X : Type*} (p q : Equiv.Perm X) : 0 ≤ permDist p q :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem permDist_self {X : Type*} (p : Equiv.Perm X) : permDist p p = 0 := by
  have h : {x : X | p x ≠ p x} = ∅ := by
    ext x
    simp
  unfold permDist
  rw [h, Set.ncard_empty, Nat.cast_zero, zero_div]

theorem permDist_comm {X : Type*} (p q : Equiv.Perm X) : permDist p q = permDist q p := by
  have h : {x : X | p x ≠ q x} = {x : X | q x ≠ p x} := by
    ext x
    change p x ≠ q x ↔ q x ≠ p x
    exact ne_comm
  unfold permDist
  rw [h]

theorem permDist_triangle {X : Type*} [Finite X] (p q r : Equiv.Perm X) :
    permDist p r ≤ permDist p q + permDist q r := by
  have h1 : {x : X | p x ≠ r x} ⊆ {x : X | p x ≠ q x} ∪ {x : X | q x ≠ r x} := by
    intro x hx
    have hx' : p x ≠ r x := hx
    by_cases h : p x = q x
    · refine Set.mem_union_right _ ?_
      change q x ≠ r x
      rw [← h]
      exact hx'
    · exact Set.mem_union_left _ h
  have h2 : {x : X | p x ≠ r x}.ncard ≤ {x : X | p x ≠ q x}.ncard + {x : X | q x ≠ r x}.ncard :=
    (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h3 : ({x : X | p x ≠ r x}.ncard : ℝ) ≤
      ({x : X | p x ≠ q x}.ncard : ℝ) + ({x : X | q x ≠ r x}.ncard : ℝ) := by
    exact_mod_cast h2
  unfold permDist
  rw [← add_div]
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

theorem ncard_comp {X Y : Type*} (e : X ≃ Y) (P : Y → Prop) :
    {x : X | P (e x)}.ncard = {y : Y | P y}.ncard := by
  have h : e '' {x : X | P (e x)} = {y : Y | P y} := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change P (e (e.symm y))
      rw [e.apply_symm_apply]
      exact hy
  rw [← h, Set.ncard_image_of_injective _ e.injective]

theorem permDist_mul_right {X : Type*} (c p q : Equiv.Perm X) :
    permDist (p * c) (q * c) = permDist p q := by
  unfold permDist
  exact congrArg (fun m : ℕ => (m : ℝ) / (Nat.card X : ℝ)) (ncard_comp c fun x => p x ≠ q x)

theorem permDist_mul_left {X : Type*} (c p q : Equiv.Perm X) :
    permDist (c * p) (c * q) = permDist p q := by
  have h : {x : X | (c * p) x ≠ (c * q) x} = {x : X | p x ≠ q x} := by
    ext x
    change c (p x) ≠ c (q x) ↔ p x ≠ q x
    exact c.injective.ne_iff
  unfold permDist
  rw [h]

theorem permDist_inv {X : Type*} (p q : Equiv.Perm X) : permDist p⁻¹ q⁻¹ = permDist p q := by
  have h1 := permDist_mul_left p p⁻¹ q⁻¹
  have h2 := permDist_mul_right q 1 (p * q⁻¹)
  rw [mul_inv_cancel] at h1
  rw [one_mul, inv_mul_cancel_right] at h2
  rw [← h1, ← h2, permDist_comm]

theorem permDist_permCongr {X Y : Type*} (e : X ≃ Y) (p q : Equiv.Perm X) :
    permDist (e.permCongr p) (e.permCongr q) = permDist p q := by
  have h1 : {y : Y | e.permCongr p y ≠ e.permCongr q y} = {y : Y | p (e.symm y) ≠ q (e.symm y)} := by
    ext y
    change e.permCongr p y ≠ e.permCongr q y ↔ p (e.symm y) ≠ q (e.symm y)
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
    exact e.injective.ne_iff
  have h2 : {y : Y | p (e.symm y) ≠ q (e.symm y)}.ncard = {x : X | p x ≠ q x}.ncard :=
    ncard_comp e.symm fun x => p x ≠ q x
  unfold permDist
  rw [h1, h2, Nat.card_congr e]

theorem permDist_mul_one_le {X : Type*} [Finite X] (p q : Equiv.Perm X) :
    permDist (p * q) 1 ≤ permDist p 1 + permDist q 1 := by
  have h1 := permDist_triangle (p * q) q 1
  have h2 := permDist_mul_right q p 1
  rw [one_mul] at h2
  rwa [h2] at h1

theorem permDist_inv_one {X : Type*} (p : Equiv.Perm X) : permDist p⁻¹ 1 = permDist p 1 := by
  have h := permDist_inv p 1
  rwa [inv_one] at h

theorem permDist_conj_one {X : Type*} (g p : Equiv.Perm X) :
    permDist (g * p * g⁻¹) 1 = permDist p 1 := by
  have h1 := permDist_mul_right g⁻¹ (g * p) g
  have h2 := permDist_mul_left g p 1
  rw [mul_inv_cancel g] at h1
  rw [mul_one] at h2
  exact h1.trans h2

theorem permDist_eq_mul_inv {X : Type*} (p q : Equiv.Perm X) :
    permDist p q = permDist (p * q⁻¹) 1 := by
  have h := permDist_mul_right q (p * q⁻¹) 1
  rwa [inv_mul_cancel_right, one_mul] at h

/-- Conjugating by two nearby permutations gives nearby results. -/
theorem permDist_conj_le {X : Type*} [Finite X] (S T A : Equiv.Perm X) :
    permDist (S * A * S⁻¹) (T * A * T⁻¹) ≤ permDist S T + permDist S T := by
  have h1 := permDist_triangle (S * A * S⁻¹) (T * A * S⁻¹) (T * A * T⁻¹)
  have h2 : permDist (S * A * S⁻¹) (T * A * S⁻¹) = permDist S T :=
    (permDist_mul_right S⁻¹ (S * A) (T * A)).trans (permDist_mul_right A S T)
  have h3 : permDist (T * A * S⁻¹) (T * A * T⁻¹) = permDist S T :=
    (permDist_mul_left (T * A) S⁻¹ T⁻¹).trans (permDist_inv S T)
  rwa [h2, h3] at h1

/-! ### Words that are asymptotically trivial -/

/-- The words whose values tend to the identity along a sequence of homomorphisms. -/
def asymptoticallyTrivial {F : Type*} [Group F] {n : ℕ → ℕ} (φ : ∀ l, F →* Equiv.Perm (Fin (n l))) :
    Subgroup F where
  carrier := {w | Tendsto (fun l => permDist (φ l w) 1) atTop (𝓝 0)}
  one_mem' := by
    change Tendsto (fun l => permDist (φ l 1) 1) atTop (𝓝 0)
    have h : (fun l => permDist (φ l 1) 1) = fun _ => (0 : ℝ) := by
      funext l
      rw [map_one, permDist_self]
    rw [h]
    exact tendsto_const_nhds
  mul_mem' := by
    intro a b ha hb
    have ha' : Tendsto (fun l => permDist (φ l a) 1) atTop (𝓝 0) := ha
    have hb' : Tendsto (fun l => permDist (φ l b) 1) atTop (𝓝 0) := hb
    have hab := ha'.add hb'
    rw [add_zero] at hab
    change Tendsto (fun l => permDist (φ l (a * b)) 1) atTop (𝓝 0)
    refine squeeze_zero (fun l => permDist_nonneg _ _) (fun l => ?_) hab
    rw [map_mul]
    exact permDist_mul_one_le _ _
  inv_mem' := by
    intro a ha
    have ha' : Tendsto (fun l => permDist (φ l a) 1) atTop (𝓝 0) := ha
    change Tendsto (fun l => permDist (φ l a⁻¹) 1) atTop (𝓝 0)
    have h : (fun l => permDist (φ l a⁻¹) 1) = fun l => permDist (φ l a) 1 := by
      funext l
      rw [map_inv, permDist_inv_one]
    rw [h]
    exact ha'

theorem mem_asymptoticallyTrivial {F : Type*} [Group F] {n : ℕ → ℕ}
    {φ : ∀ l, F →* Equiv.Perm (Fin (n l))} {w : F} :
    w ∈ asymptoticallyTrivial φ ↔ Tendsto (fun l => permDist (φ l w) 1) atTop (𝓝 0) :=
  Iff.rfl

instance normal_asymptoticallyTrivial {F : Type*} [Group F] {n : ℕ → ℕ}
    (φ : ∀ l, F →* Equiv.Perm (Fin (n l))) : (asymptoticallyTrivial φ).Normal where
  conj_mem := by
    intro w hw g
    rw [mem_asymptoticallyTrivial] at hw ⊢
    have h : (fun l => permDist (φ l (g * w * g⁻¹)) 1) = fun l => permDist (φ l w) 1 := by
      funext l
      rw [map_mul, map_mul, map_inv, permDist_conj_one]
    rw [h]
    exact hw

/-! ### Baumslag's group -/

/-- The relator `(b a b⁻¹) a (b a b⁻¹)⁻¹ a⁻²`, where `a` is the generator `0` and `b` is the generator
`1`. -/
def baumslagRelator : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹

/-- Baumslag's group `⟨a, b | (b a b⁻¹) a (b a b⁻¹)⁻¹ = a²⟩`. -/
abbrev BaumslagGroup : Type :=
  PresentedGroup ({baumslagRelator} : Set (FreeGroup (Fin 2)))

theorem map_baumslagRelator {H : Type*} [Group H] (φ : FreeGroup (Fin 2) →* H) :
    φ baumslagRelator =
      φ (FreeGroup.of 1) * φ (FreeGroup.of 0) * (φ (FreeGroup.of 1))⁻¹ * φ (FreeGroup.of 0) *
        (φ (FreeGroup.of 1) * φ (FreeGroup.of 0) * (φ (FreeGroup.of 1))⁻¹)⁻¹ *
          (φ (FreeGroup.of 0) ^ 2)⁻¹ := by
  unfold baumslagRelator
  simp only [map_mul, map_inv, map_pow]

/-- If `m` divides `2 ^ m - 1` then `m = 1`. -/
theorem eq_one_of_dvd_two_pow_sub_one {m : ℕ} (hm : 0 < m) (h : m ∣ 2 ^ m - 1) : m = 1 := by
  by_contra hne
  have hq : (m.minFac).Prime := Nat.minFac_prime hne
  have : Fact (m.minFac).Prime := ⟨hq⟩
  have hdvd : m.minFac ∣ 2 ^ m - 1 := (Nat.minFac_dvd m).trans h
  have h2 : (2 : ZMod m.minFac) ^ m = 1 := by
    have h3 : ((2 ^ m - 1 : ℕ) : ZMod m.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h3
    exact sub_eq_zero.mp h3
  have h20 : (2 : ZMod m.minFac) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at h2
    exact zero_ne_one h2
  have h5 : orderOf (2 : ZMod m.minFac) ∣ m := orderOf_dvd_of_pow_eq_one h2
  have h6 : orderOf (2 : ZMod m.minFac) ∣ m.minFac - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h20)
  have h7 : orderOf (2 : ZMod m.minFac) = 1 := by
    by_contra hne1
    have hp := Nat.minFac_prime hne1
    have hd := Nat.minFac_dvd (orderOf (2 : ZMod m.minFac))
    have h8 : m.minFac ≤ (orderOf (2 : ZMod m.minFac)).minFac :=
      Nat.minFac_le_of_dvd hp.two_le (hd.trans h5)
    have h9 : (orderOf (2 : ZMod m.minFac)).minFac ≤ m.minFac - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (hd.trans h6)
    have h10 := hq.two_le
    omega
  have h11 : (2 : ZMod m.minFac) = 1 := orderOf_eq_one_iff.mp h7
  have h12 : (1 : ZMod m.minFac) = 0 := by
    linear_combination h11
  exact one_ne_zero h12

/-- In a finite group the relation of Baumslag's group forces `A = 1`. -/
theorem eq_one_of_relation {H : Type*} [Group H] [Finite H] (A B : H)
    (h : B * A * B⁻¹ * A * (B * A * B⁻¹)⁻¹ = A ^ 2) : A = 1 := by
  have hpow : ∀ j : ℕ, (B * A * B⁻¹) ^ j * A * ((B * A * B⁻¹) ^ j)⁻¹ = A ^ 2 ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero, one_mul, inv_one, mul_one, pow_zero, pow_one]
    | succ j ih =>
      have e : (B * A * B⁻¹) ^ (j + 1) * A * ((B * A * B⁻¹) ^ (j + 1))⁻¹ =
          B * A * B⁻¹ * ((B * A * B⁻¹) ^ j * A * ((B * A * B⁻¹) ^ j)⁻¹) * (B * A * B⁻¹)⁻¹ := by
        rw [pow_succ' (B * A * B⁻¹) j, mul_inv_rev (B * A * B⁻¹)]
        simp only [mul_assoc]
      rw [e, ih, ← conj_pow, h, ← pow_mul, pow_succ' 2 j]
  have h1 : (B * A * B⁻¹) ^ orderOf A = 1 := by
    rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have h2 : A = A ^ 2 ^ orderOf A := by
    have h3 := hpow (orderOf A)
    rwa [h1, one_mul, inv_one, mul_one] at h3
  have h4 : A ^ (2 ^ orderOf A - 1) = 1 := by
    have h5 : A ^ (2 ^ orderOf A - 1) * A = 1 * A := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, one_mul]
      exact h2.symm
    exact mul_right_cancel h5
  exact orderOf_eq_one_iff.mp
    (eq_one_of_dvd_two_pow_sub_one (orderOf_pos A) (orderOf_dvd_of_pow_eq_one h4))

/-- Every homomorphism from Baumslag's group to a finite group kills the generator `a`. -/
theorem map_a_eq_one {H : Type*} [Group H] [Finite H] (h : BaumslagGroup →* H) :
    h (PresentedGroup.of 0) = 1 := by
  have h1 : PresentedGroup.mk ({baumslagRelator} : Set (FreeGroup (Fin 2))) baumslagRelator = 1 :=
    PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have h2 := map_baumslagRelator (h.comp (PresentedGroup.mk ({baumslagRelator} : Set (FreeGroup (Fin 2)))))
  rw [MonoidHom.comp_apply, h1, map_one] at h2
  exact eq_one_of_relation (h (PresentedGroup.of 0)) (h (PresentedGroup.of 1))
    (mul_inv_eq_one.mp h2.symm)

/-! ### Almost solutions far from solutions

On `X = ℤ/M × ℤ/M` with `M` odd let `A (x, y) = (x + 1, y)`, `C (x, y) = (2 x, y + 1)` and
`B (x, y) = (2 ^ x y, x)`, where the exponent is the representative of `x` in `{0, …, M - 1}`. Then
`C A C⁻¹ = A²`, and `B A` agrees with `C B` except where `x = M - 1`. -/

section Model

variable (N : ℕ)

/-- `A (x, y) = (x + 1, y)`. -/
noncomputable def modelA : Equiv.Perm (ZMod (N + 1) × ZMod (N + 1)) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 1) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 1) rfl

/-- `C (x, y) = (u x, y + 1)`. -/
noncomputable def modelC (u : (ZMod (N + 1))ˣ) : Equiv.Perm (ZMod (N + 1) × ZMod (N + 1)) where
  toFun p := ((u : ZMod (N + 1)) * p.1, p.2 + 1)
  invFun p := (((u⁻¹ : (ZMod (N + 1))ˣ) : ZMod (N + 1)) * p.1, p.2 - 1)
  left_inv p := Prod.ext (Units.inv_mul_cancel_left u p.1) (add_sub_cancel_right p.2 1)
  right_inv p := Prod.ext (Units.mul_inv_cancel_left u p.1) (sub_add_cancel p.2 1)

/-- `B (x, y) = (u ^ x y, x)`. -/
noncomputable def modelB (u : (ZMod (N + 1))ˣ) : Equiv.Perm (ZMod (N + 1) × ZMod (N + 1)) where
  toFun p := (((u ^ p.1.val : (ZMod (N + 1))ˣ) : ZMod (N + 1)) * p.2, p.1)
  invFun p := (p.2, (((u ^ p.2.val)⁻¹ : (ZMod (N + 1))ˣ) : ZMod (N + 1)) * p.1)
  left_inv p := Prod.ext rfl (Units.inv_mul_cancel_left (u ^ p.1.val) p.2)
  right_inv p := Prod.ext (Units.mul_inv_cancel_left (u ^ p.2.val) p.1) rfl

variable {N}

theorem modelC_conj {u : (ZMod (N + 1))ˣ} (hu : (u : ZMod (N + 1)) = 2) :
    modelC N u * modelA N * (modelC N u)⁻¹ = modelA N ^ 2 := by
  have h : modelC N u * modelA N = modelA N ^ 2 * modelC N u := by
    rw [pow_two]
    refine Equiv.ext fun p => Prod.ext ?_ rfl
    change (u : ZMod (N + 1)) * (p.1 + 1) = (u : ZMod (N + 1)) * p.1 + 1 + 1
    rw [hu]
    ring
  rw [h, mul_inv_cancel_right]

theorem val_add_one_of_ne (hN : 0 < N) {x : ZMod (N + 1)} (hx : x ≠ -1) :
    (x + 1).val = x.val + 1 := by
  have h1 : x.val < N + 1 := ZMod.val_lt x
  have h2 : x.val ≠ N := by
    intro h
    have h3 : (-1 : ZMod (N + 1)).val = N := ZMod.val_neg_one N
    exact hx (ZMod.val_injective (N + 1) (h.trans h3.symm))
  have h4 : (1 : ZMod (N + 1)).val = 1 := ZMod.val_one'' (by omega)
  have h5 : x.val + (1 : ZMod (N + 1)).val < N + 1 := by omega
  rw [ZMod.val_add_of_lt h5, h4]

theorem model_agree (hN : 0 < N) (u : (ZMod (N + 1))ˣ) {p : ZMod (N + 1) × ZMod (N + 1)}
    (hp : p.1 ≠ -1) : (modelB N u * modelA N) p = (modelC N u * modelB N u) p := by
  refine Prod.ext ?_ rfl
  change ((u ^ (p.1 + 1).val : (ZMod (N + 1))ˣ) : ZMod (N + 1)) * p.2 =
    (u : ZMod (N + 1)) * (((u ^ p.1.val : (ZMod (N + 1))ˣ) : ZMod (N + 1)) * p.2)
  rw [val_add_one_of_ne hN hp, pow_succ' u, Units.val_mul, mul_assoc]

theorem permDist_model_le (hN : 0 < N) (u : (ZMod (N + 1))ˣ) :
    permDist (modelB N u * modelA N * (modelB N u)⁻¹) (modelC N u) ≤ 1 / ((N : ℝ) + 1) := by
  have h0 : permDist (modelB N u * modelA N * (modelB N u)⁻¹) (modelC N u) =
      permDist (modelB N u * modelA N) (modelC N u * modelB N u) := by
    have h := permDist_mul_right (modelB N u)⁻¹ (modelB N u * modelA N) (modelC N u * modelB N u)
    rwa [mul_inv_cancel_right] at h
  have h1 : {p : ZMod (N + 1) × ZMod (N + 1) |
      (modelB N u * modelA N) p ≠ (modelC N u * modelB N u) p} ⊆
      (fun y : ZMod (N + 1) => ((-1 : ZMod (N + 1)), y)) '' Set.univ := by
    intro p hp
    have hp' : (modelB N u * modelA N) p ≠ (modelC N u * modelB N u) p := hp
    have h2 : p.1 = -1 := by
      by_contra hne
      exact hp' (model_agree hN u hne)
    exact ⟨p.2, Set.mem_univ _, Prod.ext h2.symm rfl⟩
  have h3 : {p : ZMod (N + 1) × ZMod (N + 1) |
      (modelB N u * modelA N) p ≠ (modelC N u * modelB N u) p}.ncard ≤ N + 1 := by
    refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ, Nat.card_zmod]
  have h4 : ({p : ZMod (N + 1) × ZMod (N + 1) |
      (modelB N u * modelA N) p ≠ (modelC N u * modelB N u) p}.ncard : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast h3
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcard : (Nat.card (ZMod (N + 1) × ZMod (N + 1)) : ℝ) = ((N : ℝ) + 1) * ((N : ℝ) + 1) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [h0]
  unfold permDist
  rw [hcard]
  calc _ ≤ ((N : ℝ) + 1) / (((N : ℝ) + 1) * ((N : ℝ) + 1)) :=
        div_le_div_of_nonneg_right h4 (by positivity)
    _ = 1 / ((N : ℝ) + 1) := by rw [div_mul_eq_div_div, div_self hpos.ne']

theorem permDist_modelA_one (hN : 0 < N) : permDist (modelA N) 1 = 1 := by
  have h : {p : ZMod (N + 1) × ZMod (N + 1) |
      modelA N p ≠ (1 : Equiv.Perm (ZMod (N + 1) × ZMod (N + 1))) p} = Set.univ := by
    ext p
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    change (p.1 + 1, p.2) ≠ p
    intro h1
    have h2 : p.1 + 1 = p.1 := congrArg Prod.fst h1
    have h3 : (1 : ZMod (N + 1)) = 0 := by
      linear_combination h2
    have h4 : (1 : ZMod (N + 1)).val = 1 := ZMod.val_one'' (by omega)
    rw [h3, ZMod.val_zero] at h4
    exact zero_ne_one h4
  have hpos : (0 : ℝ) < (Nat.card (ZMod (N + 1) × ZMod (N + 1)) : ℝ) := by
    exact Nat.cast_pos.mpr Nat.card_pos
  unfold permDist
  rw [h, Set.ncard_univ, div_self hpos.ne']

end Model

/-- The number of points of the `l`-th almost solution. -/
def modelSize (l : ℕ) : ℕ :=
  (2 * l + 3) * (2 * l + 3)

/-- The almost solutions: the relator moves at most `2 / (l + 1)` of the points, and `a` moves all. -/
theorem exists_almost_solution (l : ℕ) :
    ∃ φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin (modelSize l)),
      permDist (φ baumslagRelator) 1 ≤ 2 * (1 / ((l : ℝ) + 1)) ∧
        permDist (φ (FreeGroup.of 0)) 1 = 1 := by
  have hcop : Nat.Coprime 2 (2 * l + 2 + 1) := by
    rw [Nat.coprime_two_left]
    exact ⟨l + 1, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : (ZMod (2 * l + 2 + 1))ˣ, (u : ZMod (2 * l + 2 + 1)) = 2 :=
    ⟨ZMod.unitOfCoprime 2 hcop, by rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]⟩
  have hN : 0 < 2 * l + 2 := by omega
  have hcard : Fintype.card (ZMod (2 * l + 2 + 1) × ZMod (2 * l + 2 + 1)) =
      (2 * l + 2 + 1) * (2 * l + 2 + 1) := by
    rw [Fintype.card_prod, ZMod.card]
  have hsize : Fintype.card (ZMod (2 * l + 2 + 1) × ZMod (2 * l + 2 + 1)) = modelSize l := hcard
  let e : ZMod (2 * l + 2 + 1) × ZMod (2 * l + 2 + 1) ≃ Fin (modelSize l) :=
    Fintype.equivFinOfCardEq hsize
  let ψ : FreeGroup (Fin 2) →* Equiv.Perm (ZMod (2 * l + 2 + 1) × ZMod (2 * l + 2 + 1)) :=
    FreeGroup.lift ![modelA (2 * l + 2), modelB (2 * l + 2) u]
  have hψ0 : ψ (FreeGroup.of 0) = modelA (2 * l + 2) := FreeGroup.lift_apply_of
  have hψ1 : ψ (FreeGroup.of 1) = modelB (2 * l + 2) u := FreeGroup.lift_apply_of
  have htransport : ∀ w, permDist ((e.permCongrHom.toMonoidHom.comp ψ) w) 1 = permDist (ψ w) 1 := by
    intro w
    have h1 := permDist_permCongr e (ψ w) 1
    have h2 : e.permCongr (1 : Equiv.Perm (ZMod (2 * l + 2 + 1) × ZMod (2 * l + 2 + 1))) = 1 :=
      map_one e.permCongrHom
    rw [h2] at h1
    exact h1
  refine ⟨e.permCongrHom.toMonoidHom.comp ψ, ?_, ?_⟩
  · rw [htransport, map_baumslagRelator, hψ0, hψ1, ← permDist_eq_mul_inv, ← modelC_conj hu]
    refine (permDist_conj_le _ _ _).trans ?_
    have h1 := permDist_model_le hN u
    have h2 : 1 / (((2 * l + 2 : ℕ) : ℝ) + 1) ≤ 1 / ((l : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h3 : ((2 * l + 2 : ℕ) : ℝ) = 2 * (l : ℝ) + 2 := by push_cast; ring
      have h4 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      rw [h3]
      linarith
    linarith
  · rw [htransport, hψ0]
    exact permDist_modelA_one hN

/-! ### Baumslag's group is not stable -/

theorem not_isPermutationStable_baumslagGroup : ¬ IsPermutationStable BaumslagGroup := by
  intro hstable
  choose φ hrel hone using exists_almost_solution
  have hsize : Tendsto modelSize atTop atTop := by
    refine tendsto_atTop_mono (fun l => ?_) tendsto_id
    change l ≤ (2 * l + 3) * (2 * l + 3)
    exact Nat.le_trans (by omega : l ≤ 2 * l + 3) (Nat.le_mul_of_pos_right _ (by omega))
  have hbound : Tendsto (fun l : ℕ => 2 * (1 / ((l : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rwa [mul_zero] at h
  have hmem : baumslagRelator ∈ asymptoticallyTrivial φ :=
    mem_asymptoticallyTrivial.mpr (squeeze_zero (fun l => permDist_nonneg _ _) hrel hbound)
  have hle : Subgroup.normalClosure ({baumslagRelator} : Set (FreeGroup (Fin 2))) ≤
      asymptoticallyTrivial φ :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hmem)
  -- words with the same value in the group have asymptotically equal values
  have key : ∀ v w : FreeGroup (Fin 2),
      PresentedGroup.mk ({baumslagRelator} : Set (FreeGroup (Fin 2))) v = PresentedGroup.mk _ w →
        Tendsto (fun l => permDist (φ l v) (φ l w)) atTop (𝓝 0) := by
    intro v w hvw
    have h1 : PresentedGroup.mk ({baumslagRelator} : Set (FreeGroup (Fin 2))) (v * w⁻¹) = 1 := by
      rw [map_mul, map_inv, hvw, mul_inv_cancel]
    have h2 := mem_asymptoticallyTrivial.mp (hle (PresentedGroup.mk_eq_one_iff.mp h1))
    have h3 : (fun l => permDist (φ l v) (φ l w)) = fun l => permDist (φ l (v * w⁻¹)) 1 := by
      funext l
      rw [map_mul, map_inv, ← permDist_eq_mul_inv]
    rw [h3]
    exact h2
  choose word hword using PresentedGroup.mk_surjective ({baumslagRelator} : Set (FreeGroup (Fin 2)))
  obtain ⟨h, hh⟩ := hstable modelSize (fun l g => φ l (word g)) hsize (by
    intro a b
    have h1 := key (word (a * b)) (word a * word b) (by
      rw [map_mul, hword, hword, hword])
    have h2 : (fun l => permDist (φ l (word (a * b))) (φ l (word a * word b))) =
        fun l => permDist (φ l (word (a * b))) (φ l (word a) * φ l (word b)) := by
      funext l
      rw [map_mul]
    rwa [h2] at h1)
  have h1 := hh (PresentedGroup.of 0)
  have h2 := key (FreeGroup.of 0) (word (PresentedGroup.of 0)) (hword (PresentedGroup.of 0)).symm
  have h3 := h2.add h1
  rw [add_zero] at h3
  have h4 : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto' h3 fun l => ?_
    have h5 := permDist_triangle (φ l (FreeGroup.of 0)) (φ l (word (PresentedGroup.of 0)))
      (h l (PresentedGroup.of 0))
    have h6 : h l (PresentedGroup.of 0) = 1 := map_a_eq_one (h l)
    have h7 : permDist (φ l (FreeGroup.of 0)) (h l (PresentedGroup.of 0)) = 1 := by
      rw [h6]
      exact hone l
    rwa [h7] at h5
  linarith

/-! ### Finite quotients of Baumslag's group -/

theorem relation_of_eq_one {H : Type*} [Group H] (b : H) :
    b * 1 * b⁻¹ * 1 * (b * 1 * b⁻¹)⁻¹ * ((1 : H) ^ 2)⁻¹ = 1 := by
  simp

/-- The homomorphism to `ℤ` with `a ↦ 0` and `b ↦ 1`. -/
noncomputable def heightMap : BaumslagGroup →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := ![1, Multiplicative.ofAdd 1]) (by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, map_baumslagRelator, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    exact relation_of_eq_one (Multiplicative.ofAdd (1 : ℤ)))

theorem heightMap_a : heightMap (PresentedGroup.of 0) = 1 :=
  PresentedGroup.toGroup.of _

theorem heightMap_b : heightMap (PresentedGroup.of 1) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

/-- Every homomorphism `h` from Baumslag's group to a finite group is `g ↦ h(b) ^ (height of g)`. -/
theorem map_eq_zpow {H : Type*} [Group H] [Finite H] (h : BaumslagGroup →* H) (g : BaumslagGroup) :
    h g = h (PresentedGroup.of 1) ^ (heightMap g).toAdd := by
  have e : h = (zpowersHom H (h (PresentedGroup.of 1))).comp heightMap := by
    refine PresentedGroup.ext fun x => ?_
    rw [MonoidHom.comp_apply, zpowersHom_apply]
    fin_cases x
    · change h (PresentedGroup.of 0) = _ ^ (heightMap (PresentedGroup.of 0)).toAdd
      rw [map_a_eq_one h, heightMap_a, toAdd_one, zpow_zero]
    · change h (PresentedGroup.of 1) = _ ^ (heightMap (PresentedGroup.of 1)).toAdd
      rw [heightMap_b, toAdd_ofAdd, zpow_one]
  have h2 := DFunLike.congr_fun e g
  rw [MonoidHom.comp_apply, zpowersHom_apply] at h2
  exact h2

/-! ### The test words -/

/-- What is needed of the word set `P`: solutions satisfy every word of `P`, and a tuple that is at
distance at least `ε` from all solutions violates some word of `P` at a proportion of at least
`ε / (k + 1)` of the points. -/
structure IsTestSet {k : ℕ} (E : Set (FreeGroup (Fin k))) (P : Finset (FreeGroup (Fin k))) : Prop where
  fixes : ∀ (n : ℕ) (τ : Fin k → Equiv.Perm (Fin n)), IsSolution E τ →
    ∀ w ∈ P, FreeGroup.lift τ w = 1
  violates : ∀ (n : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) (ε : ℝ), 0 < ε → IsFar E ε σ →
    ∃ w ∈ P, ε / ((k : ℝ) + 1) ≤ permDist (FreeGroup.lift σ w) 1

theorem exists_isTestSet {k : ℕ} {s : Fin k → BaumslagGroup} {E : Set (FreeGroup (Fin k))}
    (hs : IsPresentation BaumslagGroup s E) : ∃ P : Finset (FreeGroup (Fin k)), IsTestSet E P := by
  classical
  obtain ⟨hgen, hker⟩ := hs
  have hsurj : Function.Surjective (FreeGroup.lift s) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hgen]
  obtain ⟨u, hu⟩ := hsurj (PresentedGroup.of 1)
  -- the exponent of the `i`-th generator, and the `i`-th test word
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℤ, ∀ i, c i = (heightMap (s i)).toAdd := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : Fin k → FreeGroup (Fin k), ∀ i, p i = (FreeGroup.of i)⁻¹ * u ^ c i :=
    ⟨_, fun _ => rfl⟩
  have hp : ∀ {n : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) (i : Fin k),
      FreeGroup.lift σ (p i) = (σ i)⁻¹ * FreeGroup.lift σ u ^ c i := by
    intro n σ i
    rw [hpdef, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
  refine ⟨Finset.univ.image p, ⟨?_, ?_⟩⟩
  · -- a solution factors through the group, so it satisfies the test words
    intro n τ hτ w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have hle : (FreeGroup.lift s).ker ≤ (FreeGroup.lift τ).ker := by
      rw [← hker]
      refine Subgroup.normalClosure_le_normal fun w hw => ?_
      exact MonoidHom.mem_ker.mpr (hτ w hw)
    obtain ⟨h, hh⟩ : ∃ h : BaumslagGroup →* Equiv.Perm (Fin n),
        ∀ w, h (FreeGroup.lift s w) = FreeGroup.lift τ w :=
      ⟨(FreeGroup.lift s).liftOfRightInverse (Function.surjInv hsurj)
          (Function.rightInverse_surjInv hsurj) ⟨FreeGroup.lift τ, hle⟩,
        fun w => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w⟩
    have h1 : τ i = h (s i) := by
      have h2 := hh (FreeGroup.of i)
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at h2
      exact h2.symm
    have h3 : FreeGroup.lift τ u = h (PresentedGroup.of 1) := by
      rw [← hh u, hu]
    rw [hp, h1, h3, map_eq_zpow h (s i), hc, inv_mul_cancel]
  · -- replacing `σ i` by the power `T ^ c i` of `T = u(σ)` gives a solution
    intro n σ ε hε hfar
    have hsol : IsSolution E fun i => FreeGroup.lift σ u ^ c i := by
      have e : FreeGroup.lift (fun i => FreeGroup.lift σ u ^ c i) =
          (zpowersHom (Equiv.Perm (Fin n)) (FreeGroup.lift σ u)).comp
            (heightMap.comp (FreeGroup.lift s)) := by
        refine FreeGroup.ext_hom _ _ fun i => ?_
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MonoidHom.comp_apply,
          FreeGroup.lift_apply_of, zpowersHom_apply, hc]
      intro w hw
      have h1 : FreeGroup.lift s w = 1 := by
        rw [← MonoidHom.mem_ker, ← hker]
        exact Subgroup.subset_normalClosure hw
      rw [e, MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, map_one]
    have hsum : ε ≤ ∑ i, permDist (σ i) (FreeGroup.lift σ u ^ c i) := hfar _ hsol
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    by_contra hcon
    have hlt : ∀ i : Fin k, permDist (σ i) (FreeGroup.lift σ u ^ c i) ≤ ε / ((k : ℝ) + 1) := by
      intro i
      by_contra hi
      refine hcon ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), ?_⟩
      have h2 : permDist (FreeGroup.lift σ (p i)) 1 = permDist (σ i) (FreeGroup.lift σ u ^ c i) := by
        rw [hp]
        have h3 := permDist_mul_left (σ i)⁻¹ (FreeGroup.lift σ u ^ c i) (σ i)
        rw [inv_mul_cancel] at h3
        rw [h3, permDist_comm]
      rw [h2]
      exact (not_le.mp hi).le
    have h4 : ∑ i, permDist (σ i) (FreeGroup.lift σ u ^ c i) ≤ ∑ _i : Fin k, ε / ((k : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => hlt i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : (k : ℝ) * (ε / ((k : ℝ) + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hk]
      nlinarith
    linarith

/-! ### Local statistics of solutions and of far tuples -/

section Statistics

variable {k n : ℕ} {E : Set (FreeGroup (Fin k))} {P : Finset (FreeGroup (Fin k))}

/-- The points fixed by all words of `P`. -/
def goodPoints (P : Finset (FreeGroup (Fin k))) (σ : Fin k → Equiv.Perm (Fin n)) : Set (Fin n) :=
  {x | ∀ w ∈ P, FreeGroup.lift σ w x = x}

theorem hasLocalType_self {σ : Fin k → Equiv.Perm (Fin n)} {x : Fin n} :
    HasLocalType P σ P x ↔ x ∈ goodPoints P σ := by
  change (∀ w ∈ P, (FreeGroup.lift σ w x = x ↔ w ∈ P)) ↔ ∀ w ∈ P, FreeGroup.lift σ w x = x
  exact ⟨fun h w hw => (h w hw).mpr hw, fun h w hw => ⟨fun _ => hw, fun _ => h w hw⟩⟩

theorem half_abs_le_totalVariation (θ₁ θ₂ : Finset (FreeGroup (Fin k)) → ℝ) :
    |θ₁ P - θ₂ P| / 2 ≤ totalVariation P θ₁ θ₂ := by
  unfold totalVariation
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact Finset.single_le_sum (f := fun A => |θ₁ A - θ₂ A|) (fun A _ => abs_nonneg _)
    (Finset.mem_powerset_self P)

/-- For a solution every point has the same local type: all words of `P` fix it. -/
theorem hasLocalType_of_isSolution (hP : IsTestSet E P) {τ : Fin k → Equiv.Perm (Fin n)}
    (hτ : IsSolution E τ) (A : Finset (FreeGroup (Fin k))) (x : Fin n) :
    HasLocalType P τ A x ↔ ∀ w ∈ P, w ∈ A := by
  have h : ∀ w ∈ P, FreeGroup.lift τ w x = x := by
    intro w hw
    rw [hP.fixes n τ hτ w hw, Equiv.Perm.one_apply]
  exact ⟨fun h1 w hw => (h1 w hw).mp (h w hw), fun h1 w hw => ⟨fun _ => h1 w hw, fun _ => h w hw⟩⟩

theorem localStatistics_of_isSolution (hP : IsTestSet E P) {τ : Fin k → Equiv.Perm (Fin n)}
    (hτ : IsSolution E τ) (hn : 0 < n) : localStatistics P τ P = 1 := by
  have h : {x : Fin n | HasLocalType P τ P x} = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    exact (hasLocalType_of_isSolution hP hτ P x).mpr fun _ hw => hw
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold localStatistics
  rw [h, Set.ncard_univ, Nat.card_fin, div_self hn']

/-- For a tuple that violates a word of `P` at a proportion `t` of the points, at most the proportion
`1 - t` of the points is good. -/
theorem ncard_goodPoints_le {σ : Fin k → Equiv.Perm (Fin n)} {w : FreeGroup (Fin k)} (hw : w ∈ P)
    {t : ℝ} (ht : t ≤ permDist (FreeGroup.lift σ w) 1) (hn : 0 < n) :
    ((goodPoints P σ).ncard : ℝ) ≤ (1 - t) * n := by
  have h1 : goodPoints P σ ⊆ {x : Fin n | FreeGroup.lift σ w x ≠ (1 : Equiv.Perm (Fin n)) x}ᶜ := by
    intro x hx
    refine Set.mem_compl fun hx' => ?_
    have h2 : ∀ w ∈ P, FreeGroup.lift σ w x = x := hx
    have h3 : FreeGroup.lift σ w x ≠ (1 : Equiv.Perm (Fin n)) x := hx'
    exact h3 (h2 w hw)
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h3 := Set.ncard_add_ncard_compl
    {x : Fin n | FreeGroup.lift σ w x ≠ (1 : Equiv.Perm (Fin n)) x} (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_fin] at h3
  have h4 : ({x : Fin n | FreeGroup.lift σ w x ≠ (1 : Equiv.Perm (Fin n)) x}.ncard : ℝ) +
      ((goodPoints P σ).ncard : ℝ) ≤ (n : ℝ) := by
    have h5 : {x : Fin n | FreeGroup.lift σ w x ≠ (1 : Equiv.Perm (Fin n)) x}.ncard +
        (goodPoints P σ).ncard ≤ n := by omega
    exact_mod_cast h5
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold permDist at ht
  rw [Nat.card_fin, le_div_iff₀ hn'] at ht
  linarith

theorem pos_of_isFar {σ : Fin k → Equiv.Perm (Fin n)} (hP : IsTestSet E P) {ε : ℝ} (hε : 0 < ε)
    (hσ : IsFar E ε σ) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    obtain ⟨w, _, h1⟩ := hP.violates 0 σ ε hε hσ
    have h2 : permDist (FreeGroup.lift σ w) 1 = 0 := by
      unfold permDist
      rw [Nat.card_fin, Nat.cast_zero, div_zero]
    have h3 : 0 < ε / ((k : ℝ) + 1) := by positivity
    linarith
  · exact h

end Statistics

/-! ### Fixed radius rigidity -/

theorem isFixedRadiusBSRigid_of_isTestSet {k : ℕ} {E : Set (FreeGroup (Fin k))}
    {P : Finset (FreeGroup (Fin k))} (hP : IsTestSet E P) : IsFixedRadiusBSRigid E := by
  refine ⟨P, fun ε hε => ⟨ε / ((k : ℝ) + 1) / 2, by positivity, ?_⟩⟩
  intro n σ τ hσ hτ
  have hn := pos_of_isFar hP hε hσ
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨w, hw, h1⟩ := hP.violates n σ ε hε hσ
  have h2 := ncard_goodPoints_le (P := P) hw h1 hn
  have h3 : localStatistics P σ P ≤ 1 - ε / ((k : ℝ) + 1) := by
    have h4 : {x : Fin n | HasLocalType P σ P x} = goodPoints P σ := by
      ext x
      exact hasLocalType_self
    unfold localStatistics
    rw [h4, div_le_iff₀ hn']
    exact h2
  have h5 := localStatistics_of_isSolution hP hτ hn
  refine le_trans ?_ (half_abs_le_totalVariation (P := P) (localStatistics P σ) (localStatistics P τ))
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [h5]
  have h6 := neg_abs_le (localStatistics P σ P - 1)
  linarith

/-! ### The Local Statistics Matcher -/

section Matcher

variable {k n r : ℕ} {E : Set (FreeGroup (Fin k))} {P : Finset (FreeGroup (Fin k))}

/-- A solution is accepted on every sample. -/
theorem matcherAccepts_of_isSolution (hP : IsTestSet E P) {σ : Fin k → Equiv.Perm (Fin n)}
    (hσ : IsSolution E σ) (hn : 0 < n) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (x : Fin r → Fin n) :
    MatcherAccepts E P δ σ x := by
  refine ⟨σ, hσ, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h : ∀ A : Finset (FreeGroup (Fin k)), empiricalStatistics P σ x A = localStatistics P σ A := by
    intro A
    unfold empiricalStatistics localStatistics
    by_cases hA : ∀ w ∈ P, w ∈ A
    · have h1 : {j : Fin r | HasLocalType P σ A (x j)} = Set.univ := by
        ext j
        exact ⟨fun _ => Set.mem_univ _, fun _ => (hasLocalType_of_isSolution hP hσ A (x j)).mpr hA⟩
      have h2 : {y : Fin n | HasLocalType P σ A y} = Set.univ := by
        ext y
        exact ⟨fun _ => Set.mem_univ _, fun _ => (hasLocalType_of_isSolution hP hσ A y).mpr hA⟩
      rw [h1, h2, Set.ncard_univ, Set.ncard_univ, Nat.card_fin, Nat.card_fin, div_self hr',
        div_self hn']
    · have h1 : {j : Fin r | HasLocalType P σ A (x j)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun j hj => hA ?_
        exact (hasLocalType_of_isSolution hP hσ A (x j)).mp hj
      have h2 : {y : Fin n | HasLocalType P σ A y} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy => hA ?_
        exact (hasLocalType_of_isSolution hP hσ A y).mp hy
      rw [h1, h2, Set.ncard_empty, Set.ncard_empty, Nat.cast_zero, zero_div, zero_div]
  have h3 : totalVariation P (empiricalStatistics P σ x) (localStatistics P σ) = 0 := by
    unfold totalVariation
    have h4 : ∑ A ∈ P.powerset, |empiricalStatistics P σ x A - localStatistics P σ A| = 0 :=
      Finset.sum_eq_zero fun A _ => by rw [h A, sub_self, abs_zero]
    rw [h4, zero_div]
  rw [h3]
  exact hδ.le

/-- With a small proximity parameter the matcher accepts only if all sample points are good. -/
theorem good_of_matcherAccepts (hP : IsTestSet E P) {σ : Fin k → Equiv.Perm (Fin n)} (hn : 0 < n)
    (hr : 0 < r) {x : Fin r → Fin n} (hx : MatcherAccepts E P (1 / (4 * (r : ℝ))) σ x) (j : Fin r) :
    x j ∈ goodPoints P σ := by
  by_contra hj
  obtain ⟨τ, hτ, h1⟩ := hx
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h2 := half_abs_le_totalVariation (P := P) (empiricalStatistics P σ x) (localStatistics P τ)
  rw [localStatistics_of_isSolution hP hτ hn] at h2
  have h3 : {i : Fin r | HasLocalType P σ P (x i)} ⊆ {j}ᶜ := by
    intro i hi
    refine Set.mem_compl fun hij => ?_
    have h4 : HasLocalType P σ P (x i) := hi
    have h5 : i = j := Set.mem_singleton_iff.mp hij
    rw [h5] at h4
    exact hj (hasLocalType_self.mp h4)
  have h6 := Set.ncard_le_ncard h3 (Set.toFinite _)
  have h7 := Set.ncard_add_ncard_compl ({j} : Set (Fin r)) (Set.toFinite _) (Set.toFinite _)
  rw [Set.ncard_singleton, Nat.card_fin] at h7
  have h8 : ({i : Fin r | HasLocalType P σ P (x i)}.ncard : ℝ) ≤ (r : ℝ) - 1 := by
    have h9 : {i : Fin r | HasLocalType P σ P (x i)}.ncard + 1 ≤ r := by omega
    have h10 : ({i : Fin r | HasLocalType P σ P (x i)}.ncard : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast h9
    linarith
  have h11 : empiricalStatistics P σ x P ≤ 1 - 1 / (r : ℝ) := by
    unfold empiricalStatistics
    rw [div_le_iff₀ hr', sub_mul, one_mul, one_div, inv_mul_cancel₀ hr'.ne']
    exact h8
  have h12 := neg_abs_le (empiricalStatistics P σ x P - 1)
  have h13 : 1 / (4 * (r : ℝ)) = 1 / (r : ℝ) / 4 := by
    rw [div_div, mul_comm]
  have h14 : 0 < 1 / (r : ℝ) := by positivity
  rw [h13] at h1
  linarith

/-- The number of samples all of whose points are good. -/
theorem ncard_good_samples_le (G : Set (Fin n)) :
    {x : Fin r → Fin n | ∀ j, x j ∈ G}.ncard ≤ G.ncard ^ r := by
  have h1 : Nat.card {x : Fin r → Fin n // ∀ j, x j ∈ G} ≤ Nat.card (Fin r → {y : Fin n // y ∈ G}) := by
    refine Nat.card_le_card_of_injective (fun x j => ⟨x.1 j, x.2 j⟩) ?_
    intro x y hxy
    refine Subtype.ext (funext fun j => ?_)
    have h2 : (⟨x.1 j, x.2 j⟩ : {y : Fin n // y ∈ G}) = ⟨y.1 j, y.2 j⟩ := congrFun hxy j
    exact congrArg (fun z : {y : Fin n // y ∈ G} => (z : Fin n)) h2
  rw [Nat.card_fun, Nat.card_fin] at h1
  rw [Set.ncard_ofPred, ← Nat.card_coe_set_eq G]
  exact h1

/-- If `r t ≥ 99` then `(1 - t) ^ r ≤ 1 / 100`. -/
theorem pow_le_one_div_hundred {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : 99 ≤ (r : ℝ) * t) :
    (1 - t) ^ r ≤ 1 / 100 := by
  have h1 : 1 + (r : ℝ) * t ≤ (1 + t) ^ r := one_add_mul_le_pow (by linarith) r
  have h2 : (1 - t) ^ r * (1 + t) ^ r ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  have h3 : 0 ≤ (1 - t) ^ r := pow_nonneg (by linarith) r
  have h4 : (1 - t) ^ r * 100 ≤ (1 - t) ^ r * (1 + t) ^ r :=
    mul_le_mul_of_nonneg_left (by linarith) h3
  linarith

end Matcher

theorem isPolynomiallyTestable_of_isTestSet {k : ℕ} {E : Set (FreeGroup (Fin k))}
    {P : Finset (FreeGroup (Fin k))} (hP : IsTestSet E P) : IsPolynomiallyTestable E := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨(99 * ((k : ℝ) + 1) + 1) * ((∑ w ∈ P, w.norm : ℕ) : ℝ), 1, fun ε hε hε1 => ?_⟩
  have ht : 0 < ε / ((k : ℝ) + 1) := by positivity
  have ht1 : ε / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hk]
    have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈99 / (ε / ((k : ℝ) + 1))⌉₊ := ⟨_, rfl⟩
  have hrle : 99 / (ε / ((k : ℝ) + 1)) ≤ (r : ℝ) := by
    rw [hr]
    exact Nat.le_ceil _
  have hrt : 99 ≤ (r : ℝ) * (ε / ((k : ℝ) + 1)) := (div_le_iff₀ ht).mp hrle
  have hrlt : (r : ℝ) < 99 / (ε / ((k : ℝ) + 1)) + 1 := by
    rw [hr]
    exact Nat.ceil_lt_add_one (by positivity)
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hrt
      linarith
    · exact h
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
  refine ⟨P, r, 1 / (4 * (r : ℝ)), by positivity, ?_, ?_⟩
  · -- the number of queries
    have h1 : (r : ℝ) ≤ (99 * ((k : ℝ) + 1) + 1) * (1 / ε) := by
      have h2 : 99 / (ε / ((k : ℝ) + 1)) = 99 * ((k : ℝ) + 1) * (1 / ε) := by
        rw [div_div_eq_mul_div, mul_one_div]
      have h3 : 1 ≤ 1 / ε := by
        rw [le_div_iff₀ hε, one_mul]
        exact hε1
      rw [h2] at hrlt
      linarith
    have h4 : (0 : ℝ) ≤ ((∑ w ∈ P, w.norm : ℕ) : ℝ) := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h1 h4
    unfold queryBound
    rw [Nat.cast_mul, pow_one]
    linarith
  · intro n σ hn
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · intro hσ
      have h1 : {x : Fin r → Fin n | MatcherAccepts E P (1 / (4 * (r : ℝ))) σ x} = Set.univ := by
        ext x
        exact ⟨fun _ => Set.mem_univ _,
          fun _ => matcherAccepts_of_isSolution hP hσ hn hr0 (by positivity) x⟩
      unfold acceptanceProbability
      rw [h1, Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.cast_pow,
        div_self (pow_pos hn' r).ne']
      norm_num
    · intro hσ
      obtain ⟨w, hw, h1⟩ := hP.violates n σ ε hε hσ
      have h2 := ncard_goodPoints_le (P := P) hw h1 hn
      have h3 : {x : Fin r → Fin n | MatcherAccepts E P (1 / (4 * (r : ℝ))) σ x} ⊆
          {x : Fin r → Fin n | ∀ j, x j ∈ goodPoints P σ} := by
        intro x hx
        exact fun j => good_of_matcherAccepts hP hn hr0 hx j
      have h4 := (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (ncard_good_samples_le _)
      have h5 : ({x : Fin r → Fin n | MatcherAccepts E P (1 / (4 * (r : ℝ))) σ x}.ncard : ℝ) ≤
          ((goodPoints P σ).ncard : ℝ) ^ r := by
        exact_mod_cast h4
      have h6 : ((goodPoints P σ).ncard : ℝ) ^ r ≤ (1 - ε / ((k : ℝ) + 1)) ^ r * (n : ℝ) ^ r := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 r
      have h7 := pow_le_one_div_hundred ht.le ht1 hrt
      unfold acceptanceProbability
      rw [div_le_iff₀ (pow_pos hn' r)]
      have h8 := mul_le_mul_of_nonneg_right h7 (pow_pos hn' r).le
      linarith

/-! ### The answers -/

/-- **Becker, Lubotzky and Mosheiff, *Testability in group theory*, Problem 7.** There is a finitely
presented group that is FR-BS-rigid and not stable. -/
theorem becker_lubotzky_mosheiff_problem_7 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ¬ IsPermutationStable G ∧ IsFixedRadiusBSRigidGroup G := by
  exact ⟨BaumslagGroup, inferInstance, inferInstance, not_isPermutationStable_baumslagGroup,
    fun k s E hs => (exists_isTestSet hs).elim fun P hP => isFixedRadiusBSRigid_of_isTestSet hP⟩

/-- **Bradford, *Groups with arbitrarily poor permutation stability*, Question 5.3**, in the reading with
the Local Statistics Matcher. There is a finitely presented group that is polynomially testable and not
stable. -/
theorem bradford_question_5_3 :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      ¬ IsPermutationStable G ∧ IsPolynomiallyTestableGroup G := by
  exact ⟨BaumslagGroup, inferInstance, inferInstance, not_isPermutationStable_baumslagGroup,
    fun k s E hs => (exists_isTestSet hs).elim fun P hP => isPolynomiallyTestable_of_isTestSet hP⟩

end UnstableRigid
