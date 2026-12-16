VERDICT: correct
REVIEWER: op-convex-referee-13
PROVER: op-convex

The statement is proved. I found no mathematical gap. There is one place where the text says something about the use of a computer that the written proof does not do (E1). It is repaired by changing one sentence, and it should be repaired.

## Errors and gaps

**E1. Part 3 (paving matroids), first two sentences, against the paragraph "Where a computer is used" of the claim.** The claim says that case 3 is proved without a computer. But Part 3 says: "If the rank is at most 3 or the corank is at most 4, use part 2." For a paving matroid of corank 4 and rank at least 4, part 2 uses Lemma 5, so the table of 44 matroids. As written, case 3 depends on the computer for corank 4.

Repair: send only rank at most 3, or corank 0, to part 2. For rank n >= 4 and corank at least 1 the proof of part 1 of the skeleton-gap result works directly: its pair lemma needs only n >= 4 and d >= n, and V is not a face. I read the proof of the pair lemma for this purpose (cases d <= 2n-2, d = 2n-1, d >= 2n, property P1); it is right, uses no computer, and gives one order for each sign vector. After this change the sentence in the claim is true.

No other error or gap was found.

## What was checked, and how

### 1. Lemma 5 (rank 4)

*By hand.*
- Reduction to eight elements: as in Lemma 4, right.
- Splitting step: |Y ∩ T_i| <= b gives |Y| = 2b, and both parts are unions of two disjoint bases of rank at most 3. The remark that the condition holds for dependent sets E too is needed for E\Y in the contraction, and it is proved correctly.
- Condition (c) is what remains; it says that X is simple, lines have at most 3 points and planes at most 5.
- Rule for four pairs: all cases |I| = 0, 1, 2 are right, including I = {i,i+1} and I = {i,i+2}. The final set is a set with one element from each pair, so a basis.
- A strong order map can be carried over by an isomorphism, so one matroid from each class is enough.

*Completeness of the list, by a different method.* My program does not add elements one at a time and does not use canonical forms. It describes a simple matroid of rank 4 by its lines with at least 3 points and its planes with at least 4 points, with these axioms: two long lines meet in at most one point; a plane that contains two points of a long line contains the line; two planes share no non-collinear triple; a long line and a point outside it lie in a common plane. For each of the 22 cycle types of permutations of 8 points it counts the structures fixed by such a permutation. Burnside's lemma gives the number of classes.

| | result | known or claimed |
|---|---|---|
| simple, rank 4, on 5, 6, 7 elements | 3, 11, 49 | 3, 11, 49 |
| simple, rank 4, on 8 elements | 617 | 617 |
| on 8 elements with (c) | 515 | – |
| with (c) and no good division into four pairs | 44 | 44 |

The number of labelled matroids with (c) and no good division is 213450. In the table I computed the number of automorphisms of each matroid by going through all 40320 permutations. The 44 matroids are pairwise not isomorphic, each has (c), none has a good division, and the sum of 8!/|Aut| over them is also 213450. So the list is complete.

*The table.* My own test takes the bases as the 4-sets in no listed hyperplane, tests the basis exchange axiom directly, compares the listed hyperplanes with the flats of rank 3, and then tests the definition of a strong order map for every independent E and all values outside E (5456 to 5872 conditions for each matroid). Result: all 44 blocks have 256 orders and pass.

*Controls that must fail, and do, for each of the 44 matroids:* orders shifted by one sign vector; all orders reversed; one constant order; the orders of the next block; a single one of the 256 orders reversed (52 positions tried for each matroid, every one was detected).

*The rule for four pairs* was also tested on 1251 matroids with (c), taken evenly from the 876512 labelled ones with a fixed good division. No failure. A wrong rule (second lowest always t_{i+1}) fails for 48 of them.

### 2. Statement (4) and its uses

- (4): the comparison with the minimal set X gives two disjoint bases of X by Edmonds' theorem, and Lemmas 4 and 5 apply for ranks up to 4. So |Y| <= 2a-1 for a = 1,...,4. For a = 0 the set Y is empty. For a >= 5 the proof of (3) works for Y.
- Corank at most 4: d <= 2r-1, so the rank is at most 3, and the scheme lemma applies as described (I checked the spanning condition for k = 1, k = n, and k = 2, n = 3). For r <= 3 only Lemma 4 is used.
- Lemma 6: right, including the description of cl(J) as an intersection.
- Step (6): all numbers recomputed. Columns a = 3 and a = 4: left sides 33.711 and 37.925, bounds 25.545 and 25.063. The closest column is a = 1 (26.636 against 26.507). The growth argument from r to r+1 is right; numbers for 11 <= r <= 60 agree.
- Step (7): recomputed with my own program (another recursion for n > r, plain search for n <= r; the two agree in 33 cases where both can be used). Open sizes: r = 5: 9–11; r = 6: 10–15; r = 7: 12–16; r = 8: 15–19; r = 9, 10: none. This is the table of the claim. The smallest difference is 0.2219 (r = 9, d = 18), so "more than 0.2" is right. Control: with the value 19 for kappa(4), as without Lemma 5, the list is longer, as it must be: 9–15, 10–17, 12–18, 15–20.

### 3. The rest, read once

- (1), Lemmas 1, 2, 3: right.
- Lemma 4: right. I also tested its orders for all 487 labelled matroids of rank 3 on {0,...,5} with bases {0,1,2} and {3,4,5}, for e = 0, all allowed partners f and all allowed divisions: 1008 cases, no failure. Three wrong versions fail (t always lowest; P_f = P_e in all cases; the two parities in (b) made equal).
- Part 1: Harris, the local lemma with and without the factor 2, the bound by Delannoy numbers, and the two simpler conditions are right.
- (H'), the number of pairs t, and (G): right. In 60 random cases with exact p_B both bounds hold.
- Part 4: Section 1.1 of the cited paper has both facts as quoted, the rank bound for each β > √(ln(2)/2) and 3-connectedness, the latter credited to Oxley, Semple, Warshauer and Welsh.
- Part 5: the finite list contains every irreducible matroid that is left, and (2) gives statement 5.

### 4. Title and text

Title and statement claim what is proved. The paragraph on the computer is right except for E1. The bound "at most 19 elements" in the title depends on Lemma 5; without Lemma 5 the same program gives 20.

### Programs run

My own: count by Burnside's lemma; test of the table with controls; sizes in step (7); test of Lemma 4; test of the rule for four pairs; numbers of step (6) and random tests of (H') and (G). From the proof: strong_rank4_check.py (44 right, 0 wrong); matroid_list.py for r = 5, 6, 7 (same result as mine); rank4_enum.py, one of eight parts (nothing outside the table).

Not checked: the programs that the text calls tests only and that were not given; statements about the literature and about other pages, apart from Part 4.

## Small remarks

1. strong_rank4_check.py tests the rule for four pairs only on the uniform matroid and on four pairs of parallel elements. These two do not separate right from wrong: the wrong rule named above passes both. In the second one no pair is independent, so the sets I are always empty. The rule is proved by hand, so nothing depends on this, but a better test would use some other matroids with (c).
2. Part 2, corank at most 4: "d <= 2r-1" holds for r >= 1. For r = 0, (4) gives d = 0, which contradicts V != ∅. One could say so.
3. Step (6) does not need Lemma 5: with 19 in place of 7 for kappa(4) the bound in column a = 4 is about 30.84, still below 37.92. So only corank 4 and the list for 5 <= r <= 8 depend on the table of 44 matroids. This could be said in the paragraph on the computer.
4. It would help readers to give the numbers 515 (classes with (c)) and 213450 (labelled matroids in the 44 classes) in Lemma 5; they make an independent check easy.
