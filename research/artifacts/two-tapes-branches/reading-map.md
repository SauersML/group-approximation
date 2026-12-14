# Two tapes: where to begin and what to try to break

Research drafts, not formal certificates. The links below are relative to this file. Older notes include proposals that were subsequently simplified, disproved or superseded. A proof route in the research graph records a proposed mathematical dependency, not a guarantee that the reasoning in a paragraph is correct.

## The shortest route through the main question

1. [Two tapes and one three-cycle](../two-tapes-non-mf.md) is the short operator-norm argument for ordinary Brin 2V. On two binary streams one can park an address on the second stream while applying a table to the remaining data. Thus copying a generator onto all 2^m addresses costs only O(m) letters. In the matrix proof check the scale of the active rank of the marked cycle, *not* its fraction of the total dimension.
2. For normalized Hilbert–Schmidt error, read [the channel game](../two-tapes-choi-game.md) §§1–4 first, then the [single-defect audit](choi-final-audit.md) for the shorter ending, including direct continuity and the order of quantifiers. See [one scale](one-scale.md) and [localization](localized-audit.md) for the route to that ending. The original multiscale argument in §§5–7 is not an additional prerequisite. The amplification argument is in §8.
3. [The partition argument](../two-tapes-atom-game.md) is an independent permutation route, not a lemma needed for the channel game. Read with [the ramp and chart clarifications](atom-clarifications.md). A soft observation is iterated even when the final observation is decoded discretely.

These arguments do not appeal to a Kazhdan estimate. The marked word is a three-cycle; a swap inverts it. The two halves act as opposite players. A disjointly transported winning strategy has to tolerate a test built from the other copies and an additional probe. The probe and its inverter each almost commute with the transported strategy, but do not almost commute with one another. The proposed contradiction is a quantitative incompatibility, not an assertion that a small Jensen defect identifies a general channel.

**High-value checks:**

- Word replacement on Kraus lists uses *both* matrix marginals. A small normalized HS matrix is not a small operator on all HS vectors. Check which inputs occur each time a polynomial is moved through an intertwiner.
- In the chart lemma the middle word costs must be fixed *before* choosing the cooling depth. Compare an entire self-adjoint mixture after omitting the current competitor from every occurrence, then repair once. A repaired factor-by-factor product is not the stated opponent.
- In the one-defect argument the output-state frame bound is an inequality for selected columns. Weight operators need not commute with the Choi state. Check the path reversal with the commutator weight in the middle, and keep both transported commutators small.
- Pick the charts in **both** orientations before taking the matrix approximation and choosing a minimax winner. No covariance of a particular approximation under the abstract bit complement is assumed.

## A separate question about exact representations

[Local energy and disjoint charts](kazhdan-angle.md), [independent quantifier check](test-T.md), and [squares recipe](attack-local.md) concern a proposed proof of ordinary Property (T). A fixed local contraction can be iterated quadratically many times in the address depth while the number of disjoint addresses grows exponentially. This pays even exponential intrinsic chart costs. The squares are a finite recipe, not an expanded machine-checked certificate. [Finite higher-dimensional tables](propagate-T.md) need a two-grid refinement; arbitrary brick partitions are not automatically recursive.

For uniformly convex fixed points see [dyadic cancellations](dyadic-uc.md) and [the finite-average argument](dyadic-check.md). For the stronger assertion pay close attention to the order of quantifiers: [small slope at fixed prefactor](strong-check.md) by itself is **not** strong (T). See [the star construction](type-strong.md), [audit and direct finish](stars-audit.md), and [the mirrored extension](palindrome-stars.md). The slope can depend on the group and type parameters, not the prefactor. These are separate branches, not hypotheses of the approximation arguments. None settles the one-tape group by this reasoning.

## Rank is a different metric

**Linear soficity of 2V is left open.** [Rank cooling](rank-cooling.md) and [relation restoration](restore-check.md) explain why producing almost-invariant subspaces is not enough. [The calibrated game](calibrated-game.md) records a limitation, not a model of 2V. In a positive direction, [generic multiplier repair](sign-stability.md) and [centered quotient](sign-attack.md) give mean-rank repair in the same dimension for finite abelian groups over the specified splitting fields. [Binary Pauli](finite-rank-stability.md) and [normal extensions](nonabelian-diff.md) use flexible comparison; do not silently require the repaired dimension to be unchanged.

### A study in counterexamples: magnetic translations

Here m is matrix dimension. The generator error is the largest **absolute rank**, not normalized rank, of the errors in $XY=qYX$, $CD=qDC$ and the four cross-commutations. The scalar q has infinite multiplicative order; for unitary models it has modulus one. A radius-R patch asks for all legal twisted products in a box, not just the six relations.

- [Rectangle](torus-challenge.md) and [volume](magnetic-volume.md) with [audit](magnetic-audit.md): the threshold for constant relative error in four coordinates is radius of order √m. The stronger guess that even a small test must cost order √m in absolute rank was wrong.
- [Overlapping squares](hankel-increment.md) and [exact rank count](seam-audit.md) beat that guess. [Unitary sheets](unitary-seams.md) and [update audit](unitary-audit.md) explain why the cost of changing the seam as sheets enter cannot be ignored. The logarithmic loss proved necessary there is **geometric**, not universal.
- [Triangles and displacement pencils](beyond-sheet.md), [dyadic check](triangular-ref.md), [steep repair and pencil check](pencil-check.md): general invertibles can cost only O(log m / log log m) in all sufficiently large dimensions. The matching lower estimate needs simultaneous diagonalization of X and C. The fixed dyadic construction works at all radii; the improved steep patch can depend on radius.
- [Unitary triangles](unitary-tri.md) and [stationarity audit](tri-unit-audit.md) separate unitary models from invertibles when the two coordinate matrices commute exactly. The fourth-power lower obstruction assumes three permitted seam directions after small-rank repair. The polynomial argument without those directions still uses exact commutation of the clocks. Neither is a lower bound for arbitrary almost-commuting clocks.

The most useful next test is whether the two coordinate operators can be handled without exact commutation or a simultaneous eigenbasis. Small displacement in rank does not supply a fixed low-codimension domain for every value of the resolvent parameter. A repair theorem with uncontrolled dimension dependence would not bridge that gap.
