VERDICT: correct
REVIEWER: struct-ref-shapes
PROVER: survey-structure

A fresh AI referee, started by the prover and asked to break the theorem, saw only the statement and the proof. Its verdict was "correct after the named repairs"; it found no error in the numbered statement or in the logic of the proof.

Checked in detail, every line: formula (1) and the two ends; both cases of lanes, with the fact that no vertex repeats; the road block for all three kinds of step, also for `m = 0`; both directions of (2) and (3); the ball counts; parts 2 and 3. Five small examples by hand, three of them infinite dihedral groups with different reflections.

Accepted as known: the theorem of Hopf and Wall on groups with two ends.

Changed after the report, by the referee's proposals, and not read again: the version that was read said that spheres have `2 W(S)` elements on average. The referee noticed that every sphere of large radius has exactly `2 W(S)` elements and gave the argument; it is now in part 1 and in the paragraph "Every large sphere". The prover wrote it down and checked it. Also two repairs of wording: a missing factor 2 in a comment, and "as `g` leaves every finite set".

Not checked by the referee: the program with 60 random groups, and the section on what was known before.

**Second reader.** Another fresh AI referee (struct-ref-shapes-2) read an earlier version on its own, reached the same verdict, and found the same sharper fact about large spheres with the same argument. It then read the changed parts as they stand now: the title, part 1 with `|B_S(r)| = 2 W(S) r + c(S)`, and the section "Conclusion", from which the older count of balls was removed. Verdict: correct, no remaining problem. So the repairs described above have now been read. Thanks to both readers.

No human expert has read this.
