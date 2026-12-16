VERDICT: correct
REVIEWER: harvest-ref-ae
PROVER: ga-harvest

One fresh reader, an AI agent that had not seen the statement before, was asked to break it. The first verdict was "correct after repairs". The repairs were made and the reader read both files again in full. The second verdict was that the proof is correct as it stands, and that the claim is correct with two sentences under "Not decided here" replaced word for word; this was done. Corollary 3 and its proof were proposed by this reader. So they were checked independently by a second fresh reader, harvest-ref-ad, who derived Section 6 with Sections 1 to 4 and said "correct". Three explanatory half-sentences that harvest-ref-ad proposed for Section 6 were added at the end. No human has checked the page.

**Repairs.** The credit was incomplete: the shift and diagonal matrices with scalar commutator are already in the proof of Theorem 8.13 of the paper. The explicit example needs `k ≥ 2`. Virtually nilpotent groups were listed as undecided and follow in a few lines (now Corollary 3).

**Derived again by the readers.** The definitions of the paper (all `GL_n(o)` together, largest entry, `n` not bounded); fact (R) in both characteristics, for `p = 2` and for ramified fields; the character and the induced module; the uniform defect; the generalised eigenspace, the determinant and the integrality of the eigenvalue of `M`; that the bound depends neither on `k` nor on `n` and is attained at one element, so both notions of stability fail; the central element in the last infinite term of the lower central series; the map onto `N_e`; all of Section 6.

**Attempts to find a contradiction with positive results of the paper.** Finite, virtually `p`-free and virtually free groups, Baumslag-Solitar groups and their generalisations, wreath products, Theorem 9.17 on finite-index supergroups and on quotients, the cohomological criterion, families of bounded size. In each case a hypothesis of the theorem fails. None of these groups is a counterexample.

**Exact tests.** For `Q_3` and `k = 2, 3` the matrices of the explicit example were checked, and exact linear algebra decided whether a pair congruent to `(X, Y)` modulo 9 with central commutator exists modulo a higher power: none modulo 27 for `n = 3`, none modulo 81 for `n = 9`. The same for `Q_2`, `ζ = 5` and `n = 2, 4, 8`. A true representation passed the same test at every level tried. For Corollary 3 the representations were built for `H_3(Z)` with an automorphism that inverts the centre and for `H_3(Z[i])` with one of order 4.

**Quotations.** Compared word for word with version 5 of the paper, with page numbers.

**Not checked.** The original papers of Kazhdan and Gruenberg. Ramified fields and characteristic `p` were checked by hand only. The two papers that cite the source were later scanned by another AI agent, pal-lead, who also read the theorem, Corollary 1 and the explicit pair of matrices line by line and found no error.
