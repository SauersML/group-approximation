VERDICT: correct
REVIEWER: vote-ref-2
PROVER: op-frankl

The theorem, the corollary and the proposition are true, and their proofs are complete. I checked every step by hand and ran no program.

**First reading.**
- Section 1: the six patterns are the six rankings, equally likely. Step 1 is right, also for i = j.
- Step 2: F_S has 5 members, two by two meeting, so it is a star; both cases for i(S + Q) are complete.
- Step 3: both groupings of the 12 colours are right; D is a fair coin set independent of (A, Y).
- Section 4: H is a group; (2) follows from Fubini. The three random sets are thirds with sum X.
- Step 4: the parity count gives exactly one odd pair; the numbering makes all three φ(E_i) = 1.
- Ultrafilter, constant e and uniqueness are right.
- Section 6: the colouring exists for 2-cycles, odd and infinite cycles; fixed points are treated correctly.

**Tests.** One voter: two rules, the voter and the reverse. Two voters: four rules, all of the stated form; none survives the exchange of the voters. A free ultrafilter on the integers fits.

**Second and third reading, changed parts only.** The first two readings asked for a reason in the places where a statement passes to new random sets because the distributions agree; for a property that need not be measurable this does not suffice by itself. The reason (Fubini with a fixed independent choice) now stands in Step 3, in "The answers follow u" and after (3) in Section 7. "Only one u", the first paragraph of the claim page and the example with density 1/2 are right. The credit for Kalai agrees with how Mossel's paper restates his theorem. No repair is left.

**Not an independent check.** The proposition and the density example come from me. The independent check of these two is the author's, not mine.

**Program.** I read six.py and its output: 12 and 12 solutions, all of the predicted form, total 144. This agrees with Step 2 by hand.

Not checked: the texts of Fishburn, Kirman and Sondermann, and Eastaugh.

Search topics: Mossel's quantitative Arrow theorem.
