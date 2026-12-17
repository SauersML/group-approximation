import GroupApproximation.HopfDegreeOne.Statement

/-!
# Self-maps of degree one of closed aspherical manifolds: the statement

**Conditional.**  The final theorem of this plan rests on `StatementF` and `StatementWCover` (in
`Interface.lean`).  Both are written in Lean in `incoming/aspherical-f`, but neither has been built, so
neither is proved yet; see `incoming/aspherical/PLAN9.md`.  Do not call the final theorem proved before
both compile.

Hopf's question for aspherical manifolds: is every self-map of degree `±1` of a closed orientable
aspherical manifold a homotopy equivalence?  S. Ivanov (MathOverflow 20827, 2010) asks whether the
fundamental groups of these manifolds are Hopfian; C. Neofytidis (arXiv:2211.06803, Problems 2.11
and 2.12) asks both.

This file only states propositions; it proves none of them.  Homology, closed orientable manifolds
and degree one are those of `HopfDegreeOne.Statement`, unchanged.

* *Aspherical*: connected, and all homotopy groups in degree at least two vanish.  For manifolds
  this is equivalent to "the universal cover is contractible" (Whitehead's theorem, not used here).
* `AnswerIn n`: in dimension `n` the answer is no, already on the fundamental group.
* `NonHopfAnswerIn n`: the map is also onto on the fundamental group, so the group is not Hopfian.
* `LargeAnswer`: no in every sufficiently large dimension; the number is not computed.
* `SmoothAnswer`: no in every dimension from 4 on, with a smooth manifold.

In the written proof (`research/smooth-aspherical-degree-one-kernel-from-dimension-4-proof.md`) the
kernel is also acyclic.  That is not stated here.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory GroupApproximation.HopfDegreeOne
open scoped Manifold ContDiff

/-- `M` is aspherical: connected, and its homotopy groups in degree at least two vanish. -/
def IsAspherical (M : Type) [TopologicalSpace M] : Prop :=
  ConnectedSpace M ∧ ∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)

/-- `f` has degree one and is not injective on the fundamental group.  So it is not a homotopy
equivalence; this is stated too, to make the answer readable. -/
structure IsDegreeOneWithKernel (n : ℕ) {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop where
  degree : HasDegreeOne n f
  notInjective : ∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)
  notEquivalence : ¬ IsHomotopyEquivalence f

/-- In dimension `n` there is a closed orientable aspherical manifold with a self-map of degree one
that is not injective on the fundamental group. -/
def AnswerIn (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧ IsAspherical M ∧ IsDegreeOneWithKernel n f

/-- The same, and the fundamental group has a surjective endomorphism that is not injective. -/
def NonHopfAnswerIn (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧ IsAspherical M ∧ IsDegreeOneWithKernel n f ∧
      ∃ (x : M) (φ : FundamentalGroup M x →* FundamentalGroup M x),
        Function.Surjective φ ∧ ¬ Function.Injective φ

/-- `AnswerIn n` with a smooth manifold. -/
def SmoothAnswerIn (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsAspherical M ∧ IsDegreeOneWithKernel n f

/-- Goal 1: every sufficiently large dimension. -/
def LargeAnswer : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → AnswerIn n

/-- The last goal: every dimension from four on, smooth. -/
def SmoothAnswer : Prop := ∀ n : ℕ, 4 ≤ n → SmoothAnswerIn n

/-- The question for aspherical manifolds.  Each of the answers above refutes it. -/
def AsphericalHopfQuestion : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M → IsAspherical M →
    ∀ f : C(M, M), IsIso (homologyMap n f) → IsHomotopyEquivalence f

/-- An answer in one dimension refutes the question.  This is conditional: `AnswerIn n` is a hypothesis
here and is not proved in this file. -/
theorem not_asphericalHopfQuestion_of_answerIn {n : ℕ} (h : AnswerIn n) :
    ¬ AsphericalHopfQuestion := by
  obtain ⟨M, _, f, hM, hA, hf⟩ := h
  intro hq
  refine hf.notEquivalence (hq n M hM hA f ?_)
  have e : homologyMap n f = 𝟙 (Homology n M) := hf.degree
  rw [e]
  infer_instance

end GroupApproximation.Aspherical
