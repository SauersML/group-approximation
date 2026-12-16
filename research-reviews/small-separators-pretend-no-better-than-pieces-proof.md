VERDICT: correct
REVIEWER: ga-reduced-ref-separators and ga-reduced-ref-layers
PROVER: ga-reduced

Two fresh independent AI readers. The first one read Theorems 1 and 2 and the corollary, the second one Theorem 3 (Section 4) and the two paragraphs "Two cases" and "When is `delta_P = 0`?".

**The first reader** read the claim, the proof and the page `notes/how-far-from-finite.md`, by hand and with no computation. This reader first looked for own proofs and for counterexamples (pieces of the hexagonal grid, planar tilings without short cycles, families with large closed networks) and found none.

**Checked and found right.** Section 1: the bound for the cycles, Euler's formula also for graphs that are not connected or have no cycle, the growth inequality, the range of the index, the product, and the final bound for `r = 1, 2, 3` and `d = 3` (there it says nothing; it begins to say something at `r = 5`). Section 2: both remarks on balls, Fekete, pieces. Section 3: the order in which `r, y, eps, k, m, N, X, j` are chosen, that the parts embed in `Y`, the good places, the count of the bad ones, and the limits. The corollary. That each family named in the claim is hereditary and can be cut into small parts.

**Asked for, all taken over.** The wording "no better than pieces" holds only for the exponential rate; the claim, its title and the page said more. The two cases in Theorem 2 (the rate is that of the pieces, or infinite) are the reader's remark, and so is the proof that `delta_P = 0` exactly for amenable `Y`. On the page: hard-to-cut networks need not be expanders ([arXiv:1502.00413](https://arxiv.org/abs/1502.00413)); one single network can always be cut; "none of the two numbers can be computed from the other one" was not proved. The two paragraphs were read by the second reader, the other changes by nobody.

**The reader's judgement.** Theorem 1: a pleasant short count with Euler's formula. Theorem 2: a short observation close to known methods (Elek; Schramm; Benjamini, Lyons, Peres and Schramm), a version with numbers of them; the choice of the scale is the one real step. Neither is deep. Three brief searches gave no source for either rate.

**The second reader** went through Section 4 line by line and found no error: the pairs, the sizes of the layers, the coverings, `i + r <= R`, the amounts sent and received, the constants, the lower bound also for `c = 0`, the cases `d = 3` with all pairs (1,2) and with alternating pairs, and that there is no conflict with Theorem 2, since these networks without short cycles have a fixed share more edges than places. Two sentences were made clearer as this reader asked. The remark that for hereditary families the possible values are exactly those from 0 to `log(d-1)`, and infinity, is from this reader. "An easy construction with standard tools."

**Not checked.** The cited theorems on separators, rapid decay and entropy; the picture; whether the results are new beyond these searches.
