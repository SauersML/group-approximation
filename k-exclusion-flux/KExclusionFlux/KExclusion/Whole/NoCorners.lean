/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Joined
public import KExclusionFlux.KExclusion.Noisy.Growing

/-!
# The flux of K-exclusion has no corners and no line segments

`Whole.statement`: the statement of `KExclusion/Whole/Statement`, with no assumption.  For every
whole number `K ≥ 1` the flux of K-exclusion with jumps in one direction exists, is strictly concave
on `[0, K]`, and has a continuous derivative there, at the ends from one side.

`contDiffOn_flux` is the last part by itself, for the flux of `KExclusion/Statement`, where the
particles jump to the left; on `[0, K]` it is the same function (`Whole/Bridge`).

*Where the parts are proved.*  That the flux exists and is strictly concave is `fluxTheorem` in
`KExclusion/Main`, and `Whole/Bridge` carries it over to jumps to the right.  For the derivative,
suppose that the flux has a corner at the density `p`.

* Heights are least prices of ways (`heightsArePrices` in `Price/Starts`), and a corner gives a cone
  of directions in which ways have the same mean price for each unit of time, in the limit.
* In a direction inside the cone small savings are cheap (`Price/Serving`).  So the best ways from
  two places to a flat end have few contacts (`Price/Last`, `Price/CountContacts`).  They meet early
  (`Price/Merge`), and at a typical place (`Apart/NearlyShort`).
* There a few fresh clocks make the variance grow with the distance (`Noisy/Growing`).  So the noise
  is almost as large as that of a random walk (`Price/RowsGrow`).
* With so much noise there is no cone (`noCone` in `Price/Around`).

*What is not stated.*  See the end of the head of `KExclusion/Whole/Statement`.

*Credits.* The question is T. Seppäläinen's (Trans. Amer. Math. Soc. 353 (2001), 4801-4829,
arXiv:math/0009040).  It was asked for `2 ≤ K < ∞`; for `K = 1` the flux is `ρ * (1 - ρ)`, as was
known.  That heights are least prices of ways, and that the flux exists and is concave, is due to T.
Seppäläinen, too (Ann. Probab. 27 (1999), 361-415).  The same property of first passage percolation
came first: OpenAI, *Strict convexity and differentiability of the planar exponential first-passage
limit shape* (24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape
in planar first-passage percolation* (draft of 28 November 2026), Part V; see also J. Shunia,
hexagon:2612.00567.  Most of the way from the noise to `noCone` has a counterpart there;
`Price/Around` says what was taken.  The plan for the noise is that of S. Armstrong,
hexagon:2612.02098; fresh randomness along the border between two pasts is also in a text by H.-G.
Kwak and Y. Zong (2026), for directed paths.  Those proofs were not checked here.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace KExclusionFlux.KExclusion

/-- **The flux of K-exclusion has no corners and no line segments.** -/
theorem Whole.statement : Whole.Statement :=
  statement_of_gain fun K _ hp h ↦ Noisy.varianceGrows K hp.1 hp.2 h

/-- **The flux of K-exclusion has a continuous derivative on `[0, K]`,** at the ends from one
side. -/
theorem contDiffOn_flux {K : ℕ} (hK : 1 ≤ K) : ContDiffOn ℝ 1 (flux K) (Icc (0 : ℝ) K) :=
  Whole.statement_iff.1 Whole.statement K hK

end KExclusionFlux.KExclusion
