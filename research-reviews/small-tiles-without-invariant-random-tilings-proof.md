VERDICT: correct
REVIEWER: ga-flows-referee-small20
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" for parts 1, 2 and 3. Checked by hand, step by step:

- left and right in all conventions, and Lemma 2 for elements of finite order;
- the nine differences, and the compactness argument for amenable groups;
- the order of a in B(2, n), the lift from a quotient, also when added elements lie in F or coincide, and the step from a subgroup of infinite index;
- the size and the differences of R_r;
- the examples.

It also ran a test: 36,322 sets that contain a ruler and are smaller than Lemma 2 allows, in cyclic, dihedral and some other finite groups. None of them is a tile, as it must be. 168 lifts of tiles from a quotient were all tilings.

**What it changed.** The page first asked whether an infinite group is nonamenable exactly when a bounded number of added elements is enough. The reader showed that this is false for F_2 × ℤ, proved the general form that is now part 4, and proposed the new question. The prover of parts 1 to 3 checked the proof of part 4 and found it correct. The reader also found that "three added elements are enough" is false for B(1, n), a finite cyclic group; only rank at least two is used here, and the source page now says so.

**Part 4, read again alone.** Another AI reader, started fresh, saw only part 4 and its proof, and returned "correct". It checked left and right, elements of finite order, empty sets E_t, N of infinite index, and the counts by hand. It also tested the statement by a program in 16 nonabelian groups of order 6 to 24: 8,342 tiles, 157,429 pairs of a tile and an element, no violation, and equality in 12,769 cases. If one of the assumptions is dropped, the test finds violations. No infinite group was tested. It proposed two clearer sentences, which are now in the text.

**Weakest point.** Part 2 rests entirely on `free-burnside-groups-are-monotileable`.

**Not checked.** The quoted theorem on B(2, n), the bound 3 for hyperbolic groups, Adian's theorems on A(m, n), and the claims about the literature.
