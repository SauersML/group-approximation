/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Alternating.Topology

set_option autoImplicit false

/-!
# Norms of minors: the statements

For a linear map `A` between Euclidean spaces, `minorNorm k A` is the norm of the `k`-th exterior
power of `A`, that is, the largest absolute value of a `k`-minor of `A` in orthonormal frames, or
the product of the `k` largest singular values. It is defined here through its dual, the pullback
of alternating `k`-forms, so that no exterior power has to be built:

  `|ω (A x₁, ..., A x_k)| ≤ minorNorm k A * ‖ω‖ * |x₁| ... |x_k|`,

and `minorNorm k A` is the best constant. `MinorsInFrames` says that this is the same as the bound
for all minors in orthonormal frames.

`LemmaTwo` is a bound for the minors of the derivative of a barycentre map. For `k ≥ 3` such a
bound is due to G. Besson, G. Courtois and S. Gallot, *Lemme de Schwarz réel et applications
géométriques*, Acta Math. 183 (1999), 145-169.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

section General

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The norm of the `k`-th exterior power of `A`: the operator norm of the pullback
`ω ↦ ω (A ·, ..., A ·)` of alternating `k`-forms. -/
noncomputable def minorNorm (k : ℕ) (A : E →L[ℝ] F) : ℝ :=
  ‖(ContinuousAlternatingMap.compContinuousLinearMapCLM A :
    (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))‖

variable (E F G)

/-- The norm of the minors of a product. -/
def MinorsOfProduct : Prop :=
  ∀ (k : ℕ) (A : F →L[ℝ] G) (B : E →L[ℝ] F),
    minorNorm k (A ∘L B) ≤ minorNorm k A * minorNorm k B

/-- The norm of the minors of a sum is bounded by the mixed terms. -/
def MinorsOfSum : Prop :=
  ∀ (k : ℕ) (A B : E →L[ℝ] F),
    minorNorm k (A + B) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (minorNorm j A * minorNorm (k - j) B)

end General

section Euclidean

variable (E E₁ E₂ : Type*)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- `minorNorm k A` is the least upper bound of the `k`-minors of `A` in orthonormal frames. -/
def MinorsInFrames : Prop :=
  ∀ (k : ℕ) (A : E₁ →L[ℝ] E₂) (c : ℝ), 0 ≤ c →
    (minorNorm k A ≤ c ↔
      ∀ (x : Fin k → E₁) (y : Fin k → E₂), Orthonormal ℝ x → Orthonormal ℝ y →
        |Matrix.det (Matrix.of fun i j => ⟪y i, A (x j)⟫)| ≤ c)

/-- The minor of the highest order is the determinant. -/
def TopMinor [FiniteDimensional ℝ E] : Prop :=
  ∀ A : E →L[ℝ] E, minorNorm (Module.finrank ℝ E) A = |LinearMap.det (A : E →ₗ[ℝ] E)|

variable {E} in
/-- What is used of the two matrices `H = ∫ dβ_b ⊗ dβ_b dμ` and `K = ∫ Hess β_b dμ` of a probability
measure `μ` without atoms on the boundary: `H` is positive with trace at most 1 (for a probability
measure it is equal to 1) and its largest eigenvalue `‖H‖` is less than 1, and `K ≥ I - H`. -/
structure BarycentrePair (H K : E →L[ℝ] E) : Prop where
  pos : H.IsPositive
  trace_le : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) ≤ 1
  lt_one : ‖H‖ < 1
  le : ∀ x, ‖x‖ ^ 2 - ⟪H x, x⟫ ≤ ⟪K x, x⟫

/-- Lemma 2. If `R` is the square root of `H` and `κ = 1 - ‖H‖`, then the norm of the `k`-minors of
`K⁻¹ R` is at most `2 ^ (k-1) κ ^ ((k-3)/2)`. -/
def LemmaTwo [FiniteDimensional ℝ E] : Prop :=
  ∀ H K R : E →L[ℝ] E, BarycentrePair H K → R.IsPositive → R ∘L R = H →
    K.IsInvertible ∧ ∀ k : ℕ, 1 ≤ k →
      minorNorm k (K.inverse ∘L R) ≤ 2 ^ (k - 1) * (1 - ‖H‖) ^ (((k : ℝ) - 3) / 2)

/-- Lemma 2 in the form in which the derivative of a barycentre map appears, without a square root:
`K D = B`, and `⟨B v, w⟩ ^ 2 ≤ c ^ 2 |v| ^ 2 ⟨H w, w⟩` by the inequality of Cauchy and Schwarz. -/
def LemmaTwoForDerivatives [FiniteDimensional ℝ E] : Prop :=
  ∀ (H K : E →L[ℝ] E) (B D : E₁ →L[ℝ] E) (c : ℝ), BarycentrePair H K → 0 ≤ c →
    (∀ v w, ⟪B v, w⟫ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫) → K ∘L D = B →
    ∀ k : ℕ, 1 ≤ k →
      minorNorm k D ≤ c ^ k * (2 ^ (k - 1) * (1 - ‖H‖) ^ (((k : ℝ) - 3) / 2))

/-- The bound (6.1). If `K D = B₁ + B₂ A` with `B₁` and `B₂` as in Lemma 2, then the minors of `D`
of order `k ≥ 3` are bounded by the minors of `A`, with a constant that depends only on `c` and `k`,
not on `H` and `K`. -/
def DeformationBound [FiniteDimensional ℝ E] : Prop :=
  ∀ (H K : E →L[ℝ] E) (B₁ D : E₁ →L[ℝ] E) (B₂ : E₂ →L[ℝ] E) (A : E₁ →L[ℝ] E₂) (c : ℝ),
    BarycentrePair H K → 0 ≤ c →
    (∀ v w, ⟪B₁ v, w⟫ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫) →
    (∀ v w, ⟪B₂ v, w⟫ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 * ⟪H w, w⟫) →
    K ∘L D = B₁ + B₂ ∘L A →
    ∀ k : ℕ, 3 ≤ k →
      minorNorm k D ≤
        (2 * c) ^ k * 2 ^ (k - 1) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j A

end Euclidean

end QuaternionicCayleyMERigidity.Lib.Taut
