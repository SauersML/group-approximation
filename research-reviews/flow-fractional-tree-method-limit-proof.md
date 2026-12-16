VERDICT: correct
REVIEWER: a0758b114b8ca0893
PROVER: ga-flows

Reviews of 2026-12-15 and 2026-12-16 by three fresh agents (AI). The text changed a lot on the way.

**First version, not kept.** It averaged over all cuts and said that the approximation proofs cannot work on sparse graphs. Reviewer a55a8c93f8a0fe3d6 found the averaging right and the interpretation false: those proofs need the inequality on bonds only, and it can hold on large sparse graphs.

**Second version (bonds only).** Reviewer a0758b114b8ca0893 found items 1 and 2 correct and three overstatements in the interpretation, and showed that the 5-regular item needs "simple". After repair, reviewer ad2e779bb324172f4 returned "correct" and pointed out that divisibility of the outflow by 5 gets past the 7-edge bonds. That reviewer proposed the nine-vertex paths of item 3.

**Present version.** Reviewer a0758b114b8ca0893, who did not propose item 3, read both files again in full and returned "correct". Checked: every case of the bond claims; the counts 12n, 60, 32, 56, then 192n, 1728, 1024, 1408, then 10n, 30, 8, 44, by hand and on concrete graphs (Heawood, Tutte–Coxeter, Foster, the cubic graph of girth 12 on 126 vertices, K_{5,5} and others); the final inequalities; the divisibility formula, also on 20,000 random cases; the examples.

**Changes after the last review** (clarifications it asked for): two definitions, the name of the cut criterion, the range of Lemma 26, a numerical line under "Why item 3", and a weaker sentence about 3-flows.

**Not checked.** Kochol's two papers were not opened; their results are quoted from later papers.

**Weakest point.** The interpretation. The items say that one sufficient condition fails on these graphs, and nothing about other arguments.
