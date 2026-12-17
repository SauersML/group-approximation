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
# The definitions of the statement

The shared block repeats the definitions of `BurtonKechris324/Challenge.lean` byte for byte. It
stands in a file of its own because the proof uses it in several files. How the words of the
question are read is explained in `BurtonKechris324/Challenge.lean`.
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

end BurtonKechris324
