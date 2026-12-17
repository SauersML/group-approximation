/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# One half is an eigenvalue, and an atom of the spectral measure, of a Cayley graph

**The printed question, twice.**

C. Bordenave, *Spectrum of random graphs* (lecture notes, 2016),
https://www.math.univ-toulouse.fr/~bordenave/coursSRG.pdf, p. 18, verbatim:

> Corollary 2.6. If ρ ∈ P(G∗) is sofic then all atoms of µρ are algebraic integers.
>
> Even for Cayley graphs, it is an open problem to prove whether the statement of
> Corollary 2.6 holds for all ρ ∈ Puni(G∗). A negative answer would disprove the
> conjecture that all unimodular graphs are sofic.

J. Salez, *Spectral atoms of unimodular random trees*, https://arxiv.org/abs/1609.09374v1,
p. 6, after the corollary that all atoms are totally real algebraic integers when the
network is concentrated on trees, verbatim (with the misprint "Caylay"):

> Whether the conclusion extends to all unimodular networks -- and, in particular, to
> Caylay graphs of finitely generated groups -- remains an open problem.

**The answer is no, already for Cayley graphs.** Some connected Cayley graph of a finitely
generated group has an atom at `1/2`, which is not an algebraic integer.

**Not for trees.** For unimodular random *trees* Salez proved that every atom of the average
spectral measure is a totally real algebraic integer. For a Cayley graph the atoms are exactly
the eigenvalues. For Cayley graphs that are not trees the statement can fail: `1/2` can be an
eigenvalue. The graph below is not a tree, and the statement says that it has a cycle.

## Definitions

* `SimpleGraph.mulCayley S` (Mathlib): vertices are the elements of the group, and `u ≠ v` are
  joined if `u⁻¹ * v ∈ S` or `v⁻¹ * u ∈ S`.
* `adjacency`, `IsEigenvalue`, `IsSpectralMeasure`: as in Salez, Section 1.2 ("Spectral
  measures"). The Hilbert space is `ℓ²(V, ℂ)`, `(A f)(v)` is the sum of `f` over the neighbours
  of `v`, and the spectral measure at the root `o` is the Borel probability measure `μ` on `ℝ`
  with `⟨e_o, (A - z)⁻¹ e_o⟩ = ∫ (t - z)⁻¹ dμ(t)` for all `z` that are not real.

## Scope

* The number is `1/2` only. The written proof treats every totally real algebraic number.
* Salez and Bordenave define atoms for the law `ρ` of a random rooted graph, as atoms of the
  expectation of the spectral measure at the root. For one Cayley graph the law is a point mass
  and the expectation is the spectral measure at the identity, which is used here. That the
  point mass at a Cayley graph is unimodular is standard and is not part of the statement.
* Bordenave writes "algebraic integers", Salez "totally real algebraic integers". The number
  `1/2` is neither, so both versions are answered.
* `adjacency` is a finite sum when `v` has finitely many neighbours. This is always so for the
  Cayley graph of a finite set.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it
  was made.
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

/-- There are a group `Γ` and a finite symmetric generating set `S` without the identity, such
that the Cayley graph is connected, joins `u` and `v` exactly when `u⁻¹ * v ∈ S`, has a cycle,
has the eigenvalue `1/2` on `ℓ²`, and has an atom at `1/2` in its spectral measure. -/
theorem half_is_an_atom :
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ),
      1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧
      (SimpleGraph.mulCayley (S : Set Γ)).Connected ∧
      (∀ u v, (SimpleGraph.mulCayley (S : Set Γ)).Adj u v ↔ u⁻¹ * v ∈ S) ∧
      ¬ (SimpleGraph.mulCayley (S : Set Γ)).IsAcyclic ∧
      IsEigenvalue (SimpleGraph.mulCayley (S : Set Γ)) (1 / 2) ∧
      ∃ μ : Measure ℝ,
        IsSpectralMeasure (SimpleGraph.mulCayley (S : Set Γ)) 1 μ ∧ μ {1 / 2} ≠ 0 := by
  sorry

/-- The answer to the printed question is no. -/
theorem not_cayleyAtomsAreAlgebraicIntegers : ¬ CayleyAtomsAreAlgebraicIntegers := by
  sorry

end CayleyGraphEigenvalueOneHalf
