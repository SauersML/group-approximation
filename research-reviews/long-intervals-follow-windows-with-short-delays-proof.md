VERDICT: correct
REVIEWER: fresh-reader-3
PROVER: up-fusion

The reviewer is an AI agent that had not worked on this subject. Read by hand, line by line (sha256 of the claim 4d381635a0d1, of the proof 8970527b587f), with the text of J. Bérard's paper beside it. No person has checked it, and nothing was computed. The verdict on this first reading was "correct after small repairs". The repairs were made as the reader proposed, and the reader has read the repaired places again (sha256 of the claim f64db789bc04, of the proof d0cfce81e7b0): "Correct. I found no gap in the mathematics of the changed places." After that one half-sentence on finite sets in Lemma 1 was made exact, as the reader asked, and credits in the claim were changed, among them the paragraph on C. Maes and S. B. Shlosman, which the reader has not seen.

This replaces the review of an earlier version, which had another proof and a weaker theorem.

**Checked.** The constants and the minimum over all starts in Section 1. The joint construction for all starts, the order in which letters are drawn, and trapezoids of different heights in Lemma 1. Lemma 2, the bound for `k(m)` and the lengths of the two parts. The counting from the end of the chain and the inequality (1). The sizes `exp((1/ε)^C)` and `(1/ε)^C`. That the claim says what is proved, where time independence is used, and that positive probabilities are used nowhere. Small cases and rules with probabilities 0: no counterexample.

**Changed after the reading.** In the case `log C_n <= B n` the time `T(k)` has to be defined anew; the first version used a bound that is false for the old one. The recursion for the share that is not covered is now the main text, not a remark. The letter `e` no longer has two meanings. The credit says "the only essential change" and lists the smaller ones.

**On the source.** Lemmas 5 and 6 of Bérard use exponential forgetting only for windows that are given a time proportional to their length, and do not use positive rates. No stated result there implies the theorem, since all of them assume an error linear in the length of the window; the case `log C_n <= B n` follows from the proof of Lemma 6 there.

**Not checked.** The literature otherwise, in particular the paper of C. Maes and S. B. Shlosman (1991), which may contain the theorem, and the sentence on the periods in Gács' automaton.

**Weakest point.** Not the proof, but how much of it is new.
