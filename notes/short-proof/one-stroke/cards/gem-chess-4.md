# gem-chess-4: Movement is at most m times the mistakes (the theorem without any epsilon)
1. IDEA. A game with finitely many rules and one forbidden move w: every finite player who makes w at a share p of the places breaks a rule at a share of at least p/m.

2. **Picture.** One player at k boards at once. A mistake that is rare on one board is rare on k boards, but a move that is seen on one board out
   of k is seen all the time by somebody who watches all k. So small shares can always be blown up, and only the RATIO counts.

3. **Statement (proved, half a page).** F free on d letters, N normal in F, G = F/N, w in F. Take one ruler: shuffles, unitary matrices with the
   average size, unitary matrices with the worst vector, invertible matrices over any field with rank, or all finite groups with all bi-invariant
   distances. Then these are the same:
   (1) w dies in every imitation of G; (2) there are r_1, ..., r_k in N and a number m such that for ALL finite things and ALL d-tuples s in them
   **length of w(s) <= m * (largest length of an r_j(s))**.
   So "G cannot be imitated" is one inequality about d arbitrary shuffles, or d arbitrary matrices. No epsilon, no limit, no infinite group.

4. **Proof.** (2) => (1) is clear. Suppose (2) fails: for each n some tuple s has l(w) = D > 0 and l(r) <= D/n for the first n relators. Play k boards:
   | ruler | new model | k | w afterwards | relators afterwards |
   |---|---|---|---|---|
   | shuffles of X | X^k | about 1/D | at least 1 - 1/e | at most 2/n |
   | worst vector | k-th tensor power (k = 1 if D > 1) | about 1/D | more than 0.95 | at most 2/n |
   | average size | (s + 1) tensor its conjugate, then k-th tensor power | about 1/D^2 | at least 0.66 | at most 2.3/n |
   | rank | k-th tensor power | about 1/D | at least 1/8 | at most 2/n |
   | all finite groups | same group, price = number of broken rules needed / n, cut off at 1 | - | 1 | at most 1/n |
   So w survives in an imitation of G, against (1). All lines are written out in the page `gem-movement-at-most-m-times-mistakes`.

5. **Errors.** There are none left: they are the statement.

6. **What it is for.** (a) The headline of the paper: "There are d moves, k rules and a number m such that, for every N and every d shuffles of N
   cards, w moves at most m times as many cards as the rules get wrong. Yet in the infinite hotel all rules hold and w moves something." A
   13-year-old can check it on a deck. (b) A proof may assume that w moves almost everything. (c) For shuffles it is enough to look at CONNECTED finite
   maps, each one alone, so the bad corner (wall 5) becomes a map of its own.

7. **What is missing.** It is a frame, not an engine: it does not say why m exists for one group. The operator norm, shuffle and finite group
   lines were known in the graph (weak-hazel-1 has the last one); new here is only one proof for all five.

8. **Length.** Half a page.
