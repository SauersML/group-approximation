/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of `CayleyGraphEigenvalueOneHalf/Challenge.lean`

The block below repeats them byte for byte.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `CayleyGraphEigenvalueOneHalf/Challenge.lean` and `CayleyGraphEigenvalueOneHalf/Defs.lean`)

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

open MeasureTheory

/-- The adjacency operator of a locally finite graph, `(A f)(v) = ∑ f(w)` over the neighbours
`w` of `v`. (`∑ᶠ` is Mathlib's sum over a finite set that is given as a set.) -/
noncomputable def adjacency {V : Type} (G : SimpleGraph V) (f : V → ℂ) (v : V) : ℂ :=
  ∑ᶠ w ∈ G.neighborSet v, f w

/-- `x` is an eigenvalue of `G`: `A f = x f` for some nonzero `f` in `ℓ²(V, ℂ)`. -/
def IsEigenvalue {V : Type} (G : SimpleGraph V) (x : ℝ) : Prop :=
  ∃ f : lp (fun _ : V => ℂ) 2, f ≠ 0 ∧ ∀ v, adjacency G f v = x * f v

open scoped Classical in
/-- `μ` is the spectral measure of `G` at the vertex `o`: a probability measure on `ℝ` with
`⟨e_o, (A - z)⁻¹ e_o⟩ = ∫ (t - z)⁻¹ dμ(t)` for all complex `z` that are not real. The function
`g` below is `(A - z)⁻¹ e_o`, that is `(A - z) g = e_o`, and `⟨e_o, g⟩ = g o`. -/
def IsSpectralMeasure {V : Type} (G : SimpleGraph V) (o : V) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ z : ℂ, z.im ≠ 0 →
    ∃ g : lp (fun _ : V => ℂ) 2,
      (∀ v, adjacency G g v - z * g v = if v = o then 1 else 0) ∧
      g o = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ

/-- What the two authors ask, for Cayley graphs: is every atom of the spectral measure of the
Cayley graph of a finitely generated group an algebraic integer? -/
def CayleyAtomsAreAlgebraicIntegers : Prop :=
  ∀ (Γ : Type) [Group Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
    ∀ μ : Measure ℝ, IsSpectralMeasure (SimpleGraph.mulCayley (S : Set Γ)) 1 μ →
      ∀ x : ℝ, μ {x} ≠ 0 → IsIntegral ℤ x

-- END SHARED BLOCK

end CayleyGraphEigenvalueOneHalf
