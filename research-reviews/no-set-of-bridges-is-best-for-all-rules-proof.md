VERDICT: correct
REVIEWER: ga-flows-referee-rules52
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" and found no gap.

**Checked by hand.** The order of multiplication and the adjoint operators; that the two recipes of part 1 are free generators; Lemma 1 with the tail, the case j = 0, the length estimate, and that different h have different u; Lemma 2 with the first exit from the half graph, the translation by the inverse of u, both sums of squares and the number of triples; the step from moments to the norm; the free and costly moves and the count of round trips, also for one crossing and for one costly move; the transfer of a function in part 4; the points under "What this says".

**Checked by small programs.** Lemma 1 for every returning recipe up to length 13 on the integers and up to length 14 on the infinite dihedral group, two matchings each, about 24000 recipes. The formula of the first exit in Lemma 2 in integers, about 11600 cases. All reduced words up to length 6 in the two recipes of part 1, for ten pairs of bridges and three places in each group. About 49000 round trips over 2 to 4 bridges against the counting bound. In floating point: the sum in part 3 for matchings with 40 bridges, and the inequality of part 2 for some rules on random pairs of bridges and on finite intervals. Two sparser matchings for Lemma 1 left the finite window of the program and gave no result.

**Weakest point.** No step was found doubtful. The most delicate one is the formula of the first exit in Lemma 2.

**Not checked.** Kesten's theorem, which is used. The results quoted from other pages. Whether the constants are best possible, and whether the results are new. Part 4 was checked by hand only.

**After the reading.** Small corrections of the reader were made and not read again: the least length of a round trip in Section 4 is written with 7/eta; one more half sentence on the smallest crossing; the trivial cases a = 0 and R = 0; that N_B(m) and r(B) can be infinite; two weaker wordings under "What this says". The picture, the ideas of the proof, the section on the literature and the questions were not part of the reading.
