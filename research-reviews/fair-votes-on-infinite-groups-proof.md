VERDICT: correct
REVIEWER: vote-ref-1
PROVER: op-frankl

I rederived every step by hand; no program was run. The proof is complete. One credit on the claim page must change (repair 1).

**Part 1.** Both directions hold, also for the empty set. In W* the three cases (both sets new, one new, none new) are complete. The variant with s >= 1/2 is right in both directions. The odd-order consequence is right.

**Lemma 1.** Each choice excludes finitely many u. S is thin, also when h_n has order 2. B meets all its copies and so does B'.

**Lemma 2.** T ∩ cT is finite outside a finite Q; finitely many sets gSp never cover G up to a finite set (pigeonhole with m + 1 translates); the choice of c keeps every point in at most two sets. The count N(s(A) + ε)k + 2k is right.

**Part 3.** m <= s, the maximal extension, Hoeffding, the local lemma with at most k² neighbours, and compactness are right. **Part 4** is right.

**Part 5.** All four statements are right; ergodicity needs only that G is infinite.

**Tests.** Z, groups of exponent 2, and odd torsion groups (no ties at all, amenable or not) agree with the theorem.

**Picture.** Right. A is indeed a tie: bA lies in A', and aba^(-1)A' lies in A.

**Repairs.**
1. Part 1 is already in Banakh and Gavrylkiv, arXiv 0811.0796, Section 16: Claim 16.2 and the rest of the proof of Proposition 16.1, with the ideal {∅}. "We did not find it stated there" must go.
2. "(It is in general not a best rule.)" is too weak: by statement 3 it is never one, being measurable.
3. "The best rules can protect the majority" can be read as "all best rules". That is false even for Z: the set of all x_n, h_n x_n meets each of its copies, so the supersets of its copies form a fair family, and its share is 0 by Lemma 2. Say "some best rule".
4. The proof page does not show that the pictured vote is a tie; add the two inclusions above.
5. In statement 4 write "the fraction |gA ∩ F_n|/|F_n|" for "the part of F_n that lies in gA".

Not checked: the theorem number in arXiv 0802.1853 (its abstract confirms the result) and the papers on May's theorem for infinite electorates.
