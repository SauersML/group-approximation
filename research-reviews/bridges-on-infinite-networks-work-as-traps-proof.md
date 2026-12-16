VERDICT: correct
REVIEWER: ga-flows-referee-traps53
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" and found no gap and no wrong constant.

**Checked by hand.** The norm of the walk, also for the line with chance 1/4; that the matching uses each place exactly once; the constants 17.5, 41, 125 and 29; the step from f to g in part 1; the test function and the density in part 2; the sum over the intervals and the choice of the free number in part 3; the summation by parts, the loops and the factor 4 in part 4; the fact (R) for graphs with loops and multiple edges; that the last row of the table follows from parts 2 and 3.

**Checked by small programs.** Lemma 1 for the best functions on finite pieces with up to 6142 stations: ratio 12.03, the bound is 41. The identity of Section 4 in 600 random cases with many loops and multiple edges. Parts 1 and 3 on finite windows with m from 5 to one million, without violation; with one station in 20 intervals the angle times m was 0.9936 pi for m = 1000. Part 4 for windows of the line, in agreement.

**Weakest point.** The fact (R), that a 4-regular infinite graph has spectral radius at least that of the tree, is only sketched. The reader found the sketch sound.

**Not checked.** The two rows of the table that quote other pages, and the bound of Perez and Shen. The standard values for the 3-regular and the 4-regular tree. Part 1 numerically on graphs other than the line. Whether the results are new.

**After the reading.** The corrections of the reader were made and not read again. The main one: the first row of the table now says "at most", since bad partners can make the angle 0, and it is now said that reaching this value on the infinite line is not proved here. Also: "constructed in the proof of part 1" in part 3, "at least about six", the dependence on the degree in the last point, and closed walks instead of closed paths. The picture, the ideas, the section on the literature and the questions were not part of the reading.
