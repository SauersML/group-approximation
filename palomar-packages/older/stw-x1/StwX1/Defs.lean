/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Bases

/-!
# The definitions of `StwX1/Challenge.lean`

The registry compares the Challenge and the Solution constant by constant, and the Challenge may
import nothing but Mathlib. So the definitions are repeated here, byte for byte.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `StwX1/Challenge.lean` and `StwX1/Defs.lean`)

set_option autoImplicit false

namespace StwX1

noncomputable section

open Filter
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- A finite type with decidable equality, used as the index set of a matrix algebra `M_Y(ℂ)`. -/
structure FiniteCarrier where
  carrier : Type
  fintype : Fintype carrier
  decidableEq : DecidableEq carrier

/-- A `FiniteCarrier` may be used as a type. -/
instance finiteCarrierCoeSort : CoeSort FiniteCarrier Type :=
  ⟨FiniteCarrier.carrier⟩

/-- The carrier is finite. -/
@[reducible, instance] def finiteCarrierFintype (Y : FiniteCarrier) : Fintype Y :=
  Y.fintype

/-- The carrier has decidable equality. -/
@[reducible, instance] def finiteCarrierDecidableEq (Y : FiniteCarrier) : DecidableEq Y :=
  Y.decidableEq

/-- The normalized trace `tr(T) = trace T / |Y|` on `M_Y(ℂ)`. -/
def normalizedTrace (Y : FiniteCarrier) (T : Matrix Y Y ℂ) : ℂ :=
  Matrix.trace T / Fintype.card Y

/-- The normalized Hilbert–Schmidt norm `‖T‖₂ = (∑ᵢⱼ |Tᵢⱼ|² / |Y|)^{1/2}` on `M_Y(ℂ)`. -/
def hilbertSchmidtNorm (Y : FiniteCarrier) (T : Matrix Y Y ℂ) : ℝ :=
  Real.sqrt ((∑ i : Y, ∑ j : Y, Complex.normSq (T i j)) / Fintype.card Y)

/-- A linear map `φ : A → M_Y(ℂ)` is completely positive: for all `a₁, …, aₘ ∈ A` and all
`ξ₁, …, ξₘ ∈ ℂ^Y`, the form `∑ᵢⱼ ⟨ξᵢ, φ(aᵢ⋆ aⱼ) ξⱼ⟩` is nonnegative. -/
def IsCompletelyPositive {A : Type*} [CStarAlgebra A] (Y : FiniteCarrier)
    (φ : A →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ (m : ℕ) (a : Fin m → A) (ξ : Fin m → Y → ℂ),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ x : Y, ∑ y : Y,
      star (ξ i x) * φ (star (a i) * a j) x y * ξ j y

/-- A tracial state on a unital C⋆-algebra: a linear functional that is unital, nonnegative on
every `x⋆ x`, and invariant under swapping the factors of a product. -/
structure TracialState (A : Type*) [CStarAlgebra A] where
  toLinearMap : A →ₗ[ℂ] ℂ
  map_one : toLinearMap 1 = 1
  map_star_mul_self_nonneg : ∀ x : A, 0 ≤ toLinearMap (star x * x)
  map_mul_comm : ∀ x y : A, toLinearMap (x * y) = toLinearMap (y * x)

/-- Models for an amenable trace (Brown, Theorem 3.1.6(2)): unital completely positive maps into
matrix algebras, asymptotically multiplicative in the normalized Hilbert–Schmidt norm, whose
normalized traces converge to `τ`. -/
structure AmenableTraceModel {A : Type*} [CStarAlgebra A] (τ : TracialState A) where
  space : ℕ → FiniteCarrier
  map : ∀ n : ℕ, A →ₗ[ℂ] Matrix (space n) (space n) ℂ
  map_one : ∀ n : ℕ, map n 1 = 1
  completelyPositive : ∀ n : ℕ, IsCompletelyPositive (space n) (map n)
  tendsto_mul : ∀ a b : A,
    Tendsto (fun n ↦ hilbertSchmidtNorm (space n) (map n (a * b) - map n a * map n b))
      atTop (nhds 0)
  tendsto_trace : ∀ a : A,
    Tendsto (fun n ↦ ‖τ.toLinearMap a - normalizedTrace (space n) (map n a)‖) atTop (nhds 0)

/-- Models for a quasidiagonal trace (Brown, Definition 3.3.1): unital completely positive maps
into matrix algebras, asymptotically multiplicative in operator norm, whose normalized traces
converge to `τ`. -/
structure QuasidiagonalTraceModel {A : Type*} [CStarAlgebra A] (τ : TracialState A) where
  space : ℕ → FiniteCarrier
  map : ∀ n : ℕ, A →ₗ[ℂ] Matrix (space n) (space n) ℂ
  map_one : ∀ n : ℕ, map n 1 = 1
  completelyPositive : ∀ n : ℕ, IsCompletelyPositive (space n) (map n)
  tendsto_mul : ∀ a b : A,
    Tendsto (fun n ↦ ‖map n (a * b) - map n a * map n b‖) atTop (nhds 0)
  tendsto_trace : ∀ a : A,
    Tendsto (fun n ↦ ‖τ.toLinearMap a - normalizedTrace (space n) (map n a)‖) atTop (nhds 0)

/-- `τ` is an amenable trace. (Form with sequences: the standard notion when `A` is separable, the
only case used in the theorems.) -/
def IsAmenableTrace {A : Type*} [CStarAlgebra A] (τ : TracialState A) : Prop :=
  Nonempty (AmenableTraceModel τ)

/-- `τ` is a quasidiagonal trace. (Form with sequences: the standard notion when `A` is separable,
the only case used in the theorems.) -/
def IsQuasidiagonalTrace {A : Type*} [CStarAlgebra A] (τ : TracialState A) : Prop :=
  Nonempty (QuasidiagonalTraceModel τ)

-- END SHARED BLOCK

end

end StwX1
