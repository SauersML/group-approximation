/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProductMeasure

/-!
# Weak containment in co-induced actions

P. Burton and A. S. Kechris, *Weak containment of measure preserving group actions*,
arXiv:1611.07921v5, page 20, Problem 3.24:

> Let `Γ ≤ Δ` and assume that the action of `Δ` on `Δ/Γ` is amenable. Is it true that for any
> `a ∈ A(Δ, X, μ)`, `a ≼ CIND^Δ_Γ(a|Γ)`?

The answer is no. There are counterexamples with `Δ = F × ℤ` and `Γ = F × 1` for every countable
group `F` that maps onto `SL₃(𝔽₂[t])`, for instance for the free group `F` of countable rank. Here
`Γ` is normal, and the quotient is `ℤ`.

The printed question allows subgroups `Γ` of finite index as well. All counterexamples of
`problem_3_24` have infinite index, where the question can be seen as a relative form of the Rokhlin
lemma.

## How the words of the question are read

* **Groups and spaces.** Page 13 of the article: from there on groups are countably infinite, and
  standard probability spaces have no atoms. So `Γ` is infinite and `Δ` is countable. `X` is a
  standard Borel space, and `μ` is a probability measure without atoms.
* **Action** (page 7): `Δ` acts on `X`, each `x ↦ δx` is measurable and preserves `μ`. In the
  article an action is a homomorphism into the group of automorphisms of `(X, μ)` up to null sets.
  Since `Δ` is countable, such a homomorphism can be represented by an action in the usual sense.
* **Weakly contained** (page 7, Definition 2.1): for measurable sets `A 1, ..., A n` in `X`, a
  finite `F ⊆ Δ` and `ε > 0` there are measurable sets `B 1, ..., B n` in `Y` with
  `|μ(γ(A i) ∩ A j) - ν(γ(B i) ∩ B j)| < ε` for all `γ ∈ F` and all `i, j`.
* **Co-induced action** (page 20 refers to pages 72-73 of the book *Global aspects of ergodic group
  actions* by Kechris). Choose a representative `σ c ∈ Δ` of each coset `c ∈ Δ/Γ`. An action of `Γ`
  on `X` gives an action of `Δ` on the product space `X^(Δ/Γ)` by
  `(δy)(c) = (σ(c)⁻¹ δ σ(δ⁻¹c)) y(δ⁻¹c)`, where the element in brackets lies in `Γ`. The measure is
  the product measure. (Page 42 of the article: the action lives on `(X^T, μ^T)` for a transversal
  `T` of the left cosets that contains the identity. Here any transversal is allowed.) Another
  choice of representatives gives an isomorphic action, so the choice does not matter for weak
  containment. To be safe, the counterexamples are stated for *every* choice of representatives.
* **Amenable action of `Δ` on the set `Δ/Γ`** (the usual definition): there is a
  finitely additive probability measure on all subsets of `Δ/Γ` that is invariant under `Δ`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Statement.lean`)

set_option autoImplicit false

open MeasureTheory

namespace BurtonKechris324

/-- `a` with the measure `μ` is weakly contained in `b` with the measure `ν`. -/
def WeaklyContained {Δ X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (a : Δ → X → X) (μ : Measure X) (b : Δ → Y → Y) (ν : Measure Y) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
    ∀ (F : Finset Δ) (ε : ℝ), 0 < ε →
      ∃ B : Fin n → Set Y, (∀ i, MeasurableSet (B i)) ∧
        ∀ γ ∈ F, ∀ i j, |μ.real (a γ '' A i ∩ A j) - ν.real (b γ '' B i ∩ B j)| < ε

/-- `σ` chooses a representative of each coset of `Γ`. -/
def IsSection {Δ : Type} [Group Δ] (Γ : Subgroup Δ) (σ : Δ ⧸ Γ → Δ) : Prop :=
  ∀ c : Δ ⧸ Γ, (QuotientGroup.mk (σ c) : Δ ⧸ Γ) = c

/-- The element `σ(c)⁻¹ δ σ(δ⁻¹c)` lies in `Γ`. -/
theorem IsSection.mem {Δ : Type} [Group Δ] {Γ : Subgroup Δ} {σ : Δ ⧸ Γ → Δ}
    (hσ : IsSection Γ σ) (δ : Δ) (c : Δ ⧸ Γ) : (σ c)⁻¹ * (δ * σ (δ⁻¹ • c)) ∈ Γ := by
  refine QuotientGroup.eq.mp ?_
  have h : (QuotientGroup.mk (δ * σ (δ⁻¹ • c)) : Δ ⧸ Γ)
      = δ • (QuotientGroup.mk (σ (δ⁻¹ • c)) : Δ ⧸ Γ) := rfl
  exact (hσ c).trans ((h.trans ((congrArg (δ • ·) (hσ (δ⁻¹ • c))).trans
    (smul_inv_smul δ c))).symm)

/-- The action of `Δ` on `X^(Δ/Γ)` that is co-induced from an action of `Γ` on `X`. -/
def coinduced {Δ X : Type} [Group Δ] {Γ : Subgroup Δ} [SMul Γ X] {σ : Δ ⧸ Γ → Δ}
    (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) : Δ ⧸ Γ → X :=
  fun c => (⟨(σ c)⁻¹ * (δ * σ (δ⁻¹ • c)), hσ.mem δ c⟩ : Γ) • y (δ⁻¹ • c)

/-- The action of `Δ` on the set `C` is amenable: there is an invariant finitely additive
probability measure on all subsets of `C`. -/
def ActsAmenably (Δ C : Type) [SMul Δ C] : Prop :=
  ∃ m : Set C → ℝ, (∀ s, 0 ≤ m s) ∧ m Set.univ = 1 ∧
    (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    ∀ (δ : Δ) (s : Set C), m ((fun c => δ • c) '' s) = m s

/-- The action of `Δ` on `(X, μ)` is weakly contained in the action that is co-induced from its
restriction to `Γ`, for the representatives `σ`. -/
def ContainedInCoinduced {Δ X : Type} [Group Δ] [MeasurableSpace X] [MulAction Δ X]
    (μ : Measure X) {Γ : Subgroup Δ} {σ : Δ ⧸ Γ → Δ} (hσ : IsSection Γ σ) : Prop :=
  WeaklyContained (fun (δ : Δ) (x : X) => δ • x) μ (coinduced (X := X) hσ)
    (Measure.infinitePi fun _ : Δ ⧸ Γ => μ)

/-- The printed statement: if `Δ` acts amenably on `Δ/Γ`, then every action of `Δ` is weakly
contained in the action that is co-induced from its restriction to `Γ`. -/
def Problem324 : Prop :=
  ∀ (Δ X : Type) [Group Δ] [Countable Δ] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction Δ X] [MeasurableConstSMul Δ X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure Δ X μ] (_ : ∀ x, μ {x} = 0) (Γ : Subgroup Δ) [Infinite Γ]
    (σ : Δ ⧸ Γ → Δ) (hσ : IsSection Γ σ),
    ActsAmenably Δ (Δ ⧸ Γ) → ContainedInCoinduced (X := X) μ hσ

/-- The groups `Γ ≤ Δ` give a counterexample of infinite index: `Δ` is countable, `Γ` is infinite,
normal and of infinite index, `Δ` acts amenably on `Δ/Γ`, and some action of `Δ` on a standard
probability space without atoms is not weakly contained in the action that is co-induced from its
restriction to `Γ`, for any choice of representatives. -/
def IsCounterexample (Δ : Type) [Group Δ] (Γ : Subgroup Δ) : Prop :=
  Countable Δ ∧ Γ.Normal ∧ Infinite Γ ∧ Infinite (Δ ⧸ Γ) ∧ ActsAmenably Δ (Δ ⧸ Γ) ∧
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (_ : MulAction Δ X)
      (_ : MeasurableConstSMul Δ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : ∀ x, μ {x} = 0) (_ : SMulInvariantMeasure Δ X μ),
      ∀ (σ : Δ ⧸ Γ → Δ) (hσ : IsSection Γ σ), ¬ ContainedInCoinduced (X := X) μ hσ

/-- The subgroup `F × 1` of `F × ℤ`. -/
def firstFactor (F : Type) [Group F] : Subgroup (F × Multiplicative ℤ) :=
  (MonoidHom.snd F (Multiplicative ℤ)).ker

-- END SHARED BLOCK

/-- **Burton and Kechris, Problem 3.24.** The answer is no. For every countable group `F` that
maps onto `SL₃(𝔽₂[t])` there is a counterexample with `Δ = F × ℤ` and `Γ = F × 1`, a normal
subgroup of infinite index. In particular there is one for the free group of countable rank. -/
theorem problem_3_24 :
    ¬ Problem324 ∧
      (∀ (F : Type) [Group F] [Countable F]
        (q : F →* Matrix.SpecialLinearGroup (Fin 3) (Polynomial (ZMod 2))), Function.Surjective q →
          IsCounterexample (F × Multiplicative ℤ) (firstFactor F)) ∧
      IsCounterexample (FreeGroup ℕ × Multiplicative ℤ) (firstFactor (FreeGroup ℕ)) := by
  sorry

end BurtonKechris324
