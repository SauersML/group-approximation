VERDICT: correct
REVIEWER: two-ai-readers-by-hand
PROVER: up-fusion

Two AI readers checked the page by hand, separately. Both had read earlier versions and had proposed some of the repairs, so neither is a fresh outside reader. No person has checked the proof, and there is no formal proof. The changes both asked for in their last reports (credit, table, two sentences on the edge of the region) were made afterwards in the words they gave; they have not read the page again since.

## First reader

The reader read one earlier version in full and every later change. Found correct: the law of a cell, the time table, the Lemma for one level with all its steps, the lemma on rare islands, the induction over the levels with the argument for the edge of the region, the descent to one place, and the final sum. Attacks tried without success include falsified clocks and counters, false extension cells, wrong orders, blocks born with gaps, alternating use of one place by two classes, and an island together with a foreign attack.

Not checked: an actual program for the law and the detailed layout of a pass; the comparison with Gács's proof beyond the passages named in the table; the papers by other authors. Nothing was run or formalised.

Weakest point: the Lemma for one level (Section 4). It is a long case analysis for arbitrary contents plus one island, and earlier versions failed exactly there, through small rules. A run of the law on one level, or a formal proof of that Lemma, would be the best next test.

## Second reader

The reader went through the last four versions before this page and the page itself, and proposed several of the repairs, among them the present definition of "lives". Two of the reader's own remarks were wrong and were corrected by the author or on a later reading.

Checked by hand: that Sections 5 to 8 prove the Theorem from the Lemma; Steps 0 to 4 of the Lemma, sentence by sentence; every field of a cell's state against the worst values an island can write; one period stage by stage with an island, a foreign attack, and both; the first 20 periods from arbitrary contents; the edge of the region; the order in which the constants are chosen. The credit and the table were compared with Sections 2, 4, 5, 10 and 11 and parts of Sections 6, 7, 9 and 17 of the 1986 paper. Result: no error left that the reader could find.

Not checked: the law is given in words; it was not written out as a transition table by the reader, and no simulation was run or examined. Sections 12 to 16 of the 1986 paper were not read, so the two proofs were not compared.

Weakest point: Steps 1 and 2 of the Lemma, where an island and a foreign attack meet. This is a long distinction of cases about rules given in words. The one false statement this reader found, in an earlier version, was of this kind: an island and a foreign attack in the same period. According to the author, the versions before that also contained false rules; this reader has not seen them. A program of one level with an adversary would be the best next test.
