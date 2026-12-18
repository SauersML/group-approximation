/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Whole.NoCorners
public import KExclusionFlux.KExclusion.Whole.SameFlux

/-!
# The flux in Seppäläinen's paper has no corners and no line segments

`paperStatement` answers the question of T. Seppäläinen, "Second class particles as microscopic
characteristics in totally asymmetric nearest-neighbor K-exclusion processes", Trans. Amer. Math.
Soc. 353 (2001), 4801-4829, arXiv:math/0009040, for the function `f` as it is defined there.

*The question.*  After (2.6): "we would expect f to be C^1 and strictly concave, in other words, for
its graph to have no corners or line segments."  Section 2.3.4: "At present we cannot ascertain
strict concavity or differentiability of f for 2 ≤ K < ∞."

*The definition of `f`.*  It is copied in `KExclusion/Whole/Conjugate`, step by step: the processes
`ξ^k` (Section 4.1, after Lemma 4.1) have an almost sure limit `g`, formula (5.2), and `f` is the
conjugate of `g` (after (5.3)).

*The statement,* for every whole number `K ≥ 1`.  Almost surely the clocks determine all processes
`ξ^k`.  There is a function `f` as in the paper.  Every such `f` is strictly concave on `[0, K]` and
has a continuous derivative there, at the ends from one side.  The function `flux` of this library
does not occur in the statement.

*Proof.*  On `[0, K]` the function `f` agrees with `flux` (`IsPaperFlux.eq_flux`), and for `flux`
the claim is `Whole.statement`.

*What is not stated.*  The case without a bound on the number of particles at a place, `K = ∞`, is
not treated.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace KExclusionFlux.KExclusion.Whole

/-- **No corners and no line segments, for the flux of the paper:** the processes `ξ^k` exist, the
flux `f` exists, and every such `f` is strictly concave on `[0, K]` and has a continuous derivative
there. -/
def PaperStatement : Prop :=
  ∀ K : ℕ, 1 ≤ K → WedgesExist K ∧ (∃ f, IsPaperFlux K f) ∧
    ∀ f, IsPaperFlux K f →
      StrictConcaveOn ℝ (Icc (0 : ℝ) K) f ∧ ContDiffOn ℝ 1 f (Icc (0 : ℝ) K)

/-- **The flux of the paper has no corners and no line segments.** -/
theorem paperStatement : PaperStatement := by
  intro K hK
  obtain ⟨h1, h2⟩ := paperFluxStrictlyConcave K hK
  exact ⟨wedgesExist K, h1, fun f hf ↦
    ⟨h2 f hf, (statement.2.2 K hK).2.congr fun ρ hρ ↦ hf.eq_flux hK hρ⟩⟩

end KExclusionFlux.KExclusion.Whole
