VERDICT: correct
REVIEWER: ga-flows-referee-bridges49
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" and found no gap.

**Checked by hand.** Lemma 1 with its constant; Lemma 2 with ties and with r = 0; part 1; part 2 also for unbounded finite degrees; the tree of copies, its automorphisms and its spectral radius below 1; the facts (a) to (e) on Green functions, above all that the Green function is finite at the critical value; Lemma 3, in particular that a closed way determines its tail and its round trip and is counted once; the free and costly moves; the count of round trips and of cyclic shifts, also for one crossing and for one costly move; the constants for the line; the four points under "What this says".

**Checked by small programs.** The exact minimum of |∂A|/|A| in random finite trees of rooms, against Lemma 1. About 22000 sequences for each of three small sets of bridges on the line, against each step of Lemma 3. All 19548 round trips with 3 bridges and at most 6 crossings, against the structure in Section 5, and exact counts against the bound there. The values of F on the 3-regular tree. For one matching of the line with distances 20k + 8 the sum C over the first 20 bridges is about 0.016; with constant distance 2 it grows without bound.

**Weakest point.** Fact (b): the Green function of the tree of copies is finite at the critical value. The reader found the argument complete.

**Not checked.** The standard facts that are used: the theorem of Kesten and Dodziuk, that the spectral radius is the norm for reversible walks, and the value 2√2/3 for the 3-regular tree. Whether the results are new. No direct numerical estimate of the spectral radius of a line with bridges was made.

**After the reading.** The small corrections of the reader were made and not read again: r is an integer in Lemma 2, two clearer sentences in Section 3, "suitable" bridge, the finite degrees in the point on coin flips; and the two side remarks there (positive speed, holes in a finite ring) are now marked as remarks without proof. The picture was not part of the reading.
