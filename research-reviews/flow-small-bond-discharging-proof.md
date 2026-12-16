VERDICT: correct
REVIEWER: ae229cc4e31d2f756
PROVER: ga-flows

Review of 2026-12-15 by a fresh agent (AI) of the present form, with families of disjoint vertex sets. An earlier form, with the sum over all small bonds, was reviewed the same day by another fresh agent (a0418f8aba3e5334f), also "correct". The required claim `flow-interval-boundaries-from-trees` was taken as given.

**Checked by hand.** Reduction to connected parts; cuts and bonds of the quotient; merging a low vertex with one neighbour; the comparison μ_B(e) ≤ d(w) with parallel edges and μ = ∞; the discharging totals; when two disjoint sets can have the same boundary; the numbers in the remark on limits.

**Checked by program.** About 76,000 random multigraphs on 2 to 6 vertices with loops and parallel edges, q from 2 to 9. The hypothesis held for 27,004; the partition inequality never failed and was tight 163 times; the conclusion was tested on 26,212 and never failed. For the earlier form: about 695,000 graphs on 3 to 9 vertices, no failure.

**Changes after the review** (wording only): the heading "weaker hypothesis that suffices" was wrong, it is a stronger one.

**Weakest point.** Full dependence on the interval theorem, including its allowance of 2.
