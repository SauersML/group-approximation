VERDICT: correct
REVIEWER: fresh-ai-reader
PROVER: op-lists-graphs

## Short form

Items 1, 2 and 3 are true, and the proof of them is complete. I found no gap in the main line. The changes are about the text around it: one credit is wrong according to the cited paper itself, one sentence of item 1 is not a precise statement, one sentence contradicts item 2, one claim in the open problems has no reason given, and one remark in section 1 is false but harmless. There is also a short argument that answers a weaker reading of the printed question. The page should mention it.

How I worked: all steps by hand, the cited texts read at the places used, a few web searches by topic, and one tiny program of my own (under a second). I did not run the authors' program.

## What I checked, section by section

**Section 1 (two rings).** Correct.
- A cycle of length at most `l < k/2` is not a ring, so it uses cross edges, and it changes the ring at each of them. So their number is even, `2s`, with `s` pieces in each ring.
- `k` starting points and `2l+1` signed lengths for each of the `2s` pieces: right, and an overcount is harmless.
- `2s` pairs with different ends are all present with probability `1/(k(k-1)...(k-2s+1))`. Each factor is larger than `k/2`, because `2s ≤ l < k/2`. The powers of `k` cancel and give `(4l+2)^(2s)`.
- Markov: the failure probabilities add up to at most `Σ 2^-(l+1) = 1/2`. Also fine for `l = 1`, where `c(l) = 0` and there are no such cycles.
- A ball of radius `r` that is not a tree contains a cycle of length at most `2r+1`. So only a bounded number of vertices are affected.
- The comb: the path has `k` vertices, each has a tooth, all `2k` vertices are covered. A random root is on the path or a tooth with probability 1/2 each. Right.

**Section 2 (first moment).** Correct. This is the heart, and I recomputed all of it.
- Number of data: `2^n` sets `X`, the choice of the bad set, 3 choices at a good vertex, at most 8 at a bad one. Right.
- `2α + β + γ = 3`, and the number of matchings that agree is `(αn)! (βn-1)!! (γn-1)!!`. Right.
- Ranges: a good vertex gives 1 to `αn`, a bad one gives 0, 2 or 3. So `αn` differs from `|X|` and from `|Y|` by at most `2ηn`. I get `|X|` within `2ηn` of `n/2`, `αn` within `4ηn`, and `βn`, `γn` within `10ηn` of `n`. The stated `16ηn` is safe. For `η < 1/20` all three stay away from 0.
- Stirling: `ln (m-1)!! = (m/2) ln m - m/2 + O(ln m)` is right (the two terms with `ln 2` cancel). The `n ln n` terms and the linear terms cancel because `α + β/2 + γ/2 = 3/2`.
- Constant: `ln 6 - (1/2) ln 2 - (3/2) ln 3 = (1/2)(ln 2 - ln 3)`. Right, about `-0.203`.
- A second way to see the constant: a cubic graph has about `(4/3)^(n/2)` perfect matchings on average. Remove one. The rest is a union of few cycles, and each of the `n/2` matching edges must join different sides, which costs `2^(-n/2)`. The product is `(2/3)^(n/2)`. It agrees.
- From pairings to simple graphs: the probability of a simple graph tends to `e^-2`, so an event of probability tending to 0 keeps this property after conditioning. Right.
- Small run: over all 10395 pairings with `n = 4` the mean number of divisions without bad vertices is 0.84156, the same as the formula in section 7. The formula divided by `(2/3)^(n/2)` tends to 2 (1.978 for `n = 20`, 1.998 for `n = 200`), and by hand the limit is 2.

**Section 3 (a comb gives a division).** Correct.
- If `v` has degree 3 in the tree, all three edges of the graph at `v` are tree edges. So its neighbours in the graph are its neighbours in the tree.
- If `v` is a tooth and another edge of the graph led from `v` to a vertex of degree 3 of the tree, that edge would be in the tree, and `v` would have degree 2. So the other two edges lead to `Y`. Right.
- The two kinds are seen in balls of radius 2, and all but `o(n)` vertices are of one of these kinds. Right.

**Section 4 (item 1).** Correct. The choice of a deterministic sequence is the usual diagonal choice: for each fixed `l` the number of cycles of length at most `l` has bounded mean, so with probability at least 1/2 it is bounded for all `l ≤ l(n)` at once, with `l(n)` growing slowly. The other two properties have probability tending to 1. So all hold together for large `n`. Subsequences are covered.

**Section 5 (item 2).** Correct.
- Theorem 1 of Elek and Lippner says exactly what is used: for finite simple graphs with a degree bound, sizes going to infinity and local convergence, the size of a largest matching divided by the number of vertices has a limit. Mixing in the ring graphs then gives the value 1/2.
- Edge count: if `u` vertices are missed, between `N - u/2` and `N` edges remain. All degrees are at most 2. The number of paths is `N` minus the number of edges. Right.
- Cycles: `o(N)` short ones, at most `N/R` long ones, for each `R`. Right.
- The graph is connected, so `o(N)` edges join the paths to a tree. Only `o(N)` vertices are within distance `r` of an end or of an added edge. Right.

**Section 6 (item 3).** Correct.
- Hatami, Lovász and Szegedy, Theorem 10.5 and Corollary 10.6, give what is used: a locally convergent hyperfinite sequence with sizes going to infinity converges in the local-global sense. "Atom-free" there is about the graphing, not about the limit distribution. Their Remark 7.5 says that it holds for connected graphs with sizes going to infinity. So a limit that is a single graph, such as a Cayley graph, is no problem. Different sizes of `G_n` and `H_n` are no problem either, since only distributions are compared.
- The mixed sequence converges to the same limit, so it is hyperfinite by Schramm's theorem. Right.
- Coding: `d² + 1` colours are enough for distance 2. The neighbours of a vertex have different colours, so the lists determine the edge set. In `H_n` the same rule defines `F_n`, and the marked balls are images of the coloured balls. Right.
- One colouring of `H_n` for all `r` at once: take `r(n)` growing slowly. A good colouring for radius `r(n)` is good for all smaller radii. Right.
- Repair: `F_n` has `N + o(N)` edges and `o(N)` components, so `o(N)` edges destroy all cycles, and `o(N)` more join the pieces. Right.

## Errors, with place and repair

1. **Credit, "What was known", first point.** The page says that Hatami, Lovász and Szegedy introduced the finer convergence. Their own abstract and introduction say that Bollobás and Riordan introduced it (*Sparse graphs: metrics and random models*, Random Structures and Algorithms 39). Elek writes that both groups introduced it independently. Repair: "B. Bollobás and O. Riordan introduced a finer convergence, and Hatami, Lovász and Szegedy studied it under the name local-global convergence."

2. **Item 1, last sentence.** "With probability tending to 1 they have this property" is not a precise statement, because "this property" belongs to a sequence, not to one graph. The proof gives two precise statements. Choose one or both.
   - *For one graph:* there is a constant `η > 0` such that with probability tending to 1 a random 3-regular graph on `n` vertices has this property: for each spanning tree, at least `ηn` vertices do not see a comb within distance 2. One can take `η = 1/100`. (With the ranges of section 2 the exponent is then at most `-0.088`. The function is convex, so it is enough to look at the corners of the region. I computed them.)
   - *For the sequence:* almost surely a sequence of random 3-regular graphs has the property. The bad events have summable probabilities: exponentially small in the lemma, `O(n^-2)` for "not connected", and `O(n^-2)` for more than `εn` cycles of length at most `l`, since the second moment is bounded.

3. **"What it is not".** "The statement says nothing about which trees can be found in every sequence with the limit `T_3`." This contradicts item 2, which says that the infinite path can be found in every such sequence. Repair: "Apart from the path, the statement does not say which trees ...".

4. **Open problem 1.** "The limit of uniformly random spanning trees is one." This is true, but it does not follow from Proposition 7.1 of Aldous and Lyons alone. That proposition is about the average over the random tree. Here one needs one fixed tree in each graph. Repair, in three sentences: the law of (`T_3`, wired uniform spanning forest) is ergodic, so it is an extreme point of the set of unimodular laws (Aldous and Lyons, Theorem 4.7). The law seen in a random tree of `G_n` is a random unimodular law in the limit, and its mean is this extreme point. So it is equal to it, and nearly every spanning tree of `G_n` has nearly this limit.

5. **Section 1, "(A piece may be a single vertex.)"** False. Each vertex has only one cross edge, so a cycle that arrives by a cross edge must leave by a ring edge. Each piece has at least one edge. The count is only an upper bound, so nothing breaks. Repair: delete the bracket.

## An easy argument for a weaker reading of the question

The printed question does not say whether the limit of `T_n` is the limit of the trees alone or of the pairs (graph, tree). For pairs there is a short "no", close to the first example in the introduction of Hatami, Lovász and Szegedy (one expander against two).

- Let `G_n` be random cubic graphs. Let `H_n` be two such graphs of half the size, joined by exchanging one pair of edges. Both sequences converge to `T_3`.
- In `H_n` take a spanning tree that is nearly a path in one half (item 2) and a typical uniformly random one in the other half. The pairs converge, after passing to a subsequence, to a half-half mixture.
- Suppose spanning trees `P_n` of `G_n` had the same limit of pairs. Let `A_r` be the set of the vertices `v` such that all vertices within distance `r` of `v` in `G_n` have degree 2 in `P_n`. For large `r` it has a share close to 1/2.
- Each edge that leaves `A_(r+1)` ends in `A_r` without `A_(r+1)`, and this difference has a small share. So `G_n` has a cut into two nearly equal halves with few edges. Random cubic graphs are expanders, so this is impossible.

This does not work for the trees alone, because then the edges outside the tree are not controlled. So item 1 is really stronger, and the comb is a good example. But the page should say that the version with pairs has this short answer. It should not leave the impression that the comb is needed for it.

The same argument touches open problem 2. If a limit has an expander sequence, and two different limits of pairs occur in that sequence, then the version of the problem with pairs has the answer yes for this limit.

I found no reason why an item should be false. I found no printed answer to the question. The author of the list warns on its first page that some questions may already have been solved. The status paragraph should repeat this warning.

## Smaller changes

1. **Leaves of random cubic graphs.** "We do not know whether random cubic graphs have spanning trees with `(1/2 - o(1)) n` leaves" is Problem 3.1 in the paper of Acquaviva and Bal, for degree 3. Say so. The first moment does not forbid such trees: by my count the mean number of spanning trees with all degrees 1 or 3 grows like `(4/3)^(n/2)` (by hand; not run).
2. **Item 3 can be stated closer to the question.** The question only assumes that `T_n` converges. The proof does not need that the pairs converge: it gives trees `P_n` such that the pairs `(H_n, P_n)` and `(G_n, T_n)` have distance tending to 0. So for hyperfinite limits the answer is yes in both readings. Add this sentence.
3. **"it was proved independently by G. Elek".** "It" can be read as item 3. What Elek proved independently is the theorem behind Corollary 10.6 (Theorem 8 in his paper).
4. **Open problem 1, known part.** Corollary 7.7 of Hatami, Lovász and Szegedy and the repair in section 6 together give many more examples: each random forest on `T_3` that is a factor of independent labels (or a limit of such), has only infinite trees and has mean degree 2. Say this, so that the problem is not made to look more open than it is.
5. **"Why it works": "each place has exactly two links to its own half".** At the two ends of the path this can fail, for at most four places. Write "each place, except at most four near the ends of the path".
6. **Section 1, "For each choice the cross edges are `2s` given different pairs".** This is true only for choices that can come from a cycle. Write "For each choice that can come from a cycle".
7. **Section 4.** "With probability tending to 1 it is connected" needs a source (it is standard). The diagonal choice deserves one more sentence, see above.
8. **Section 4, last paragraph.** "A fixed share of vertices" may be read as a fixed set. Write "at least `2ηn` of the `2n` vertices, for each spanning tree".
9. **Sources.** "Bollobás", "Schramm" and "Ornstein and Weiss" are named without a title. Add titles. The final version of the paper of Hatami, Lovász and Szegedy is called *Limits of locally-globally convergent graph sequences*; the page uses the title of the first version.
10. **Item 3.** "Hyperfinite" is not explained in the claim. One sentence is enough: for each `ε` one can delete a share `ε` of the vertices so that the remaining pieces have bounded size.
11. **Section 7.** Say that `n` is even. One can add that the number is about `2 (2/3)^(n/2)`.
12. **A name for the division.** A partition in which each vertex has exactly one neighbour on the other side is known as a *perfect matching cut*. Naming it helps readers to find related work.

## Credits and quotation

- The quotation of Question 36 agrees with the printed list word for word. Date and number are right.
- Aldous and Lyons, Proposition 7.1: says what the page uses, for the average over the random tree.
- Acquaviva and Bal: `0.4591 n` is right, with probability tending to 1.
- Elek and Lippner: right, see section 5. I read the theorem in the online version of the paper.
- Elek, *Finite graphs and amenability*: Theorem 8 is the right result.
- Hatami, Lovász and Szegedy: Corollary 10.6 is quoted correctly. The credit for the notion is wrong, see error 1.

## Not checked

The authors' numerical check was not run by me. The two placeholders were ignored, as asked.

## After the changes

Everything above, with its numbered points, refers to the earlier version of the two pages. The verdict then was "correct-after-changes". The first line now gives the verdict on the changed version.

I looked at the changed places only, not at the whole again.
- *Claim:* items 1 and 3, "The question" with the short argument for pairs, "Why it works", "What was known", "What it is not", "Open problems", the status paragraph.
- *Proof:* section 1 (the false bracket is gone), section 2 (source), section 4 (choice of the sequence, the constant in item 1), section 6 (sources, distances instead of limits), section 7.

All five errors are repaired, and the smaller changes are made. The new sentence in item 1 about one random graph is proved in section 4. The stronger form of item 3 is proved in section 6.

At this second look I found one new error, and it has been corrected. "Why it works" said that the expected number of divisions in a random cubic network is about `2 (2/3)^(N/2)`. The factor 2 is right for random pairings, and there section 7 uses it correctly. For simple graphs it is `2 e^(1/2)`, about 3.3: a pairing is simple with probability about `e^-2`, and about `e^(-3/2)` if a division is given. I did this by hand, and a small random sample agrees (ratio 1.63, against 1.65). The page now says "about `(2/3)^(N/2)`, up to a constant factor", which is right. The proof was not affected.

The means over random pairings in section 7 are the authors' own numbers. I recomputed the values of the formula, not the sample for `n = 8`.
