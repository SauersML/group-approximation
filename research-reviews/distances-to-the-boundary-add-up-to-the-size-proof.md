VERDICT: correct
REVIEWER: fresh-ai-reader-4
PROVER: op-lists-graphs

**In short.** All three items are true as stated, and the proof is complete. I read each line by hand and found no gap. The change that is needed is in the credits. The inequality of item 1 for groups, with the constant 1, with the same boundary, and by moving a geodesic around, is a theorem of A. Żuk from 2000. The page names Żuk only for a different kind of result. This must be put right before the page counts as finished. The step to graphs that are not unimodular (item 3) seems to be new; I found no earlier proof.

## What I checked, section by section

**Weights.** (W1): the set of all `γ` with `γy = x` is a left coset of the stabilizer of `y`, so a left Haar measure gives it `w(y)`. Right. (W2): the stabilizer of `γv` is `γ Γ_v γ^-1`; left translation changes nothing, right translation multiplies by a constant that depends only on `γ`. Right. (W3): I tested the direction on the tree with a fixed end. A parent has `q` children, a child has one parent, so (W3) makes the parent `q` times as heavy. The stabilizer of the heavy vertex moves the light one to many places. This is the direction that Section 4 needs. The value `w(v)` does not depend on left or right Haar measure, since a subgroup is equal to its set of inverses. So item 3 is well defined as it stands.

**Section 1.** The sets `{γ : γy = x}` for different `y` in `L` are disjoint, so both double counts are right. Case 1: the path starts and ends outside of `A`, so `x` and `y` exist, lie outside of `A`, touch `A`, and are different. At most `d(x,y) - 1` points lie between them. If `b` is not in `∂A`, each term `d(b,z) - 1/2` is at least `1/2`, so more boundary points on the path only help. If `b` is in `∂A`, the terms `d(b,z)` are still not negative, which is enough for item 1. If the path misses `A`, the left side is 0. Case 2: the measure of these `γ` is right, and so is the bound `diam(A) + 1`. The error term divided by `W` goes to 0 for fixed `A`. All integrals are finite. The example on the infinite path is right.

**The assumption (D).** It is the exact negation of item 3, for one fixed `K` and all geodesics of all lengths. To suppose `K ≥ 1` is allowed. (D) is used for parts of geodesics (Lemma 1), for the path through `x` in (S), and for `ζ` through Lemma 1. In each case the path really is a geodesic.

**Lemma 1.** `T_i ≤ K(w(ℓ(i)) + w(ℓ(m))) ≤ 2K w(ℓ(i))`, because `m` is the lightest place. The rest follows. The reversed half is the same, since (D) is symmetric.

**Levels and Lemma 2.** The first vertex at or below the level has weight in `(μ/κ, μ]`, since the vertex before it is above the level. Both bounds hold, also for `u = 0` and for `μ₁ = μ₂`.

**The gain and (S).** The gain does not go down when the level goes down: the two step counts grow by `p + p'`, the distance by at most that. In (S), if the gain is 0, the way through `x` is a geodesic, and (D) gives `w(x) ≤ 2Kμ`. The gain is a whole number, so it is at least 1.

**Lemma 3.** One half of `ζ` has length at least `E/2`. This makes the lightest vertex of `ζ` weigh at most `μ₂`. This one vertex is the end of both halves, so both halves reach the level. So `t ≤ m` and `t' ≤ E - m`, hence `t + t' ≤ E`, and the piece between has length `E - t - t'`. The final formula is right. The rest of `α` after `y` is steep, and its first vertex at the level `μ₂` is the one of `α`.

**Lemma 4.** The last index `k` with `E_k < E(R)` exists because `E_0 = 0`. At `k` the gain is at least `s_k - E(R)`. The next stage is covered by the fact that the gain does not go down. All later stages start with `E_j ≥ E(R)`, so Lemma 3 applies. The last incomplete stage costs at most `M`. The case `k = N` is covered. The constant depends on `R`, `K`, `κ` only, not on the two geodesics.

**Lemma 5.** Start: `w(y) > 2Kμ₂`, so (S) applies to both pairs. Step: the sum `t + t'` is at least `2(aR - 1)`, and this wins against `qβ(u + u') + 2B` for large `R`. `R` and `B` may change from step to step, but there are finitely many steps, since `q` is fixed. So `H(1)` holds.

**Section 4.** An automorphism that fixes `x` keeps all weights by (W2). So `σα` is steep and reaches the level at `σp`. By `H(1)` the whole orbit of `p` lies in the ball of radius `B` around `p`. By (W3) the orbit has more than `V` points. This is a contradiction. The vertex `v` of small weight exists, since `δ(γ)^n` goes to 0.

## Tests on examples

*Item 3 by hand, Diestel-Leader graph with trees of `q` and `r` children, `q < r`.* Go `n` steps up in the second tree and `n` steps down into another branch. The distance formula gives length `2n`, so this is a geodesic. The weights grow by `r/q` for each step up. So the sum divided by the weight of the ends goes to infinity, also for `r/q` near 1. The opposite path (first down, then up) is a geodesic too, and there the ends carry a fixed share of the weight. So the choice of the path matters, as the page says. *Tree in which each vertex is also joined to its grandparent:* `n` double steps up and `n` down is a geodesic, and it has light ends.

*Item 2 by computer, exact.* For fixed `b` the difference of the two sides can be minimized over **all** sets `A` in a ball by a minimum cut. I did this for 12 graphs: the line, `Z` with steps `{1,2}`, `{1,2,3}`, `{2,3}`, the ladder, the square lattice, the tree of degree 3, the Diestel-Leader graphs (2,3) and (3,4), the grandparent graph, and products of a line with (1,2) and (2,3). The balls have radius 3 to 12. I did it for `b` in `A` and for `b` in `∂A`. Item 2 holds in all of them. There is equality only on the line. See also change 5.

## What must be changed (credits, not mathematics)

1. **Żuk's theorem.** Place: "What was known", first and second bullet, and "Why it works". A. Żuk, *On an isoperimetric inequality for infinite finitely generated groups*, Topology 39 (2000), 947-956, proves `|A| ≤ Σ_(γ in ∂A) dist(e,γ)` for each infinite finitely generated group and each finite `A`. By translation this is item 1 for all Cayley graphs, with the same constant 1. The review of the paper says that `∂A` is the set of elements outside of `A` that one generator moves into `A`, so it is the same boundary. It also says that the proof uses an invariant finitely additive measure on sets of geodesics, so the idea of moving a geodesic around is his. (I read the review and two later papers that quote the theorem, arXiv:0809.3286 and arXiv:2509.22731. I could not open the paper itself.) arXiv:2509.22731 says that J.-C. Sikorav conjectured it (that paper speaks of the form with the diameter of `A`, so please check). The page now says that Żuk bounds the boundary "by the diameter of `A` or by the growth". This is not a fair account of his result. Suggested text: "For Cayley graphs item 1 is a theorem of A. Żuk (2000). His proof also moves a geodesic by the group. For unimodular graphs the printed list calls the inequality known, without a source; the same argument works." The plain-words part should name this too, after "all networks that come from groups".

## Smaller changes

2. **How much is new in a fixed graph.** The page says that the inequality is clear if the boundary is far enough from `b`. One can be more exact, and I think one should. Let `x`, `y` be neighbours with different weights, `p = |Γ_x y|`, `q = |Γ_y x|`, `p > q`. Join each vertex to the `p` images of `y`. Each vertex then has `p` arrows out and `q` in, and `p + q ≤ κ`. At most `q|A|` arrows end in `A`, so at least `(p - q)|A|` end in `∂A`, at most `q` at each vertex. So `|∂A| ≥ ((p - q)/q)|A| ≥ 2|A|/(κ - 1)`. So `h ≥ 2/(κ - 1)`, by a proof of three lines. Now if `∂A` has at least twice as many points as a ball of radius `κ - 1`, then half of its points are at distance `κ - 1` or more from `b`, and item 1 follows at once. So in each fixed graph that is not unimodular, item 1 is in question only for sets of bounded size. The theorem is about all graphs at once and about the constant 1. Item 3 has no such short cut that I can see.
3. "So a set can have a small boundary only if the boundary is far away from everywhere": the inequality speaks about the average distance. A single boundary point can be close. Say "is on average far away from each place".
4. "Why it works": "If both ends of a moved geodesic lie outside of `A`, then it enters `A`": add "and it meets `A`".
5. **Two possible additions, only seen in the 12 examples, not proved.** (a) For `b` in `A` the smallest value of `Σ (d(b,x) - 1/2) - |A|` was `κ/2 - 1` each time, which is the value for `A = {b}`. If this holds in general, equality in item 2 with `b` in `A` happens only for degree 2, that is, on the infinite path. This would answer that part of open problem 1. (b) Item 2 held also for `b` in `∂A`. It would follow from (a): use (a) for `A` together with `b`. New boundary points are neighbours of `b`, at most `κ - 1` of them, and each adds `1/2`.
6. Open problem 2 and "What it is not": the proof uses only geodesics of bounded length. All constants can be computed from `K` and `κ`, since some neighbour of each vertex is lighter by a factor of at most `1 - 1/κ`. So a bound that depends only on `K` and the degree exists. "No useful bound" is fair, but it is good to say that there is one.
7. The paper of Tessera and Tointon has a new title in its present version (v3): *Sharp relations between volume growth, isoperimetry and escape probability in vertex-transitive graphs*. Proposition 5.1 says what the page says, and the authors call the case that is not unimodular new. For unimodular graphs they cite Lemma 10.46 of the book of Lyons and Peres.
8. Babai and Szegedy (1992) prove `|∂A|/|A| ≥ 1/(d + 1)`, where `d` is the diameter of `A`, for all infinite vertex-transitive graphs, unimodular or not. Item 1 with `b` in `A` contains this bound. Worth one sentence, since it shows what was known without unimodularity.
9. "A graph that is not unimodular is not amenable": credit P. Soardi and W. Woess (1990), or use the short argument in change 2.
10. Lemma 3 speaks of the gain "of `ζ`". Say "of the steep first part of `ζ`", since the gain is defined for steep geodesics only.
11. The status paragraph says "three web searches ... We found no earlier proof for graphs that are not unimodular". This stays true after my search, but add that the case of groups is Żuk's.

## The question, the quotation, the picture

The quotation agrees with the printed page (Question 23, list dated November 2, 2010), word for word, apart from a comma in place of a full stop after the formula. "Points of distance 1 from `A`" can only mean the outer boundary, so the reading is fair. The list itself warns that some of its questions may have been solved, and that many belong to other people. The page may say so.

The picture shows what the page says. On the left the path is a shortest path, it has 11 points in the set, and the way over `b` has length 12. On the right heavy places are at the top, which is the right direction by (W3). The dashed lines are straight and do not follow the lattice; that is fine for a sketch.

## Search

I searched for the printed question, for the inequality with sums of distances, for isoperimetric inequalities in graphs that are not unimodular, and for geodesics together with the modular function, also in papers of 2025 and 2026. I found Żuk's theorem for groups, the growth version of Tessera and Tointon, and the diameter version of Babai and Szegedy. I found no paper that proves item 1 or item 3 for graphs that are not unimodular, no answer to Question 23, and no known theorem that contains it. I looked for a much shorter proof and found only the partial short cut in change 2.

## After the changes

The text above, with its numbered points, is about the first version. The first line then was "correct-after-changes", because of the credits. The mathematics was right from the start, and the statement and Sections 1 to 4 of the proof are the same as before, apart from one phrase in Lemma 3. I have now read the new versions of both pages once from top to bottom.

*The claim page.* Żuk's theorem is named in the title, in the plain words, in "Why it works", in "What was known" and in the status. This settles point 1. Points 3, 4, 7, 8, 9 and 11 are done. The new sentence on the length of the geodesic in item 3 (point 6) is right: all levels, all geodesics and all rounds of Lemma 5 that the contradiction uses are bounded in terms of `K` and `κ`. Open problem 1 now asks about my two observations (point 5) as an open question, as it should.

*The proof page.* The phrase in Lemma 3 (point 10) is right. The new Section 5 (point 2) is right. I checked it again: arrows go to lighter neighbours, so the `m` ends and the `n` starts at a vertex are different neighbours and `m + n ≤ κ`; at most `n|A|` arrows end in `A`; each boundary vertex gets at most `n`; and `2n + 1 ≤ κ`.

Four small wishes for the wording. None of them touches the statement or its proof.

* The claim page says that in a fixed graph item 1 is in question only for sets of bounded size, and points to Section 5. That section stops one step earlier. One could add there: "If `∂A` has at least twice as many points as a ball of radius `κ - 1`, then at least half of them are at distance `κ` or more from `b`, so the sum is at least `κ|∂A|/2 ≥ |A|`. If not, then `|A| ≤ (κ-1)|∂A|/2` is bounded."
* "bound `|∂A|/|A|` from below by the diameter of `A`" should be "from below by `1/(diam(A) + 1)`".
* Open problem 1: say that the minimum is taken over the sets in the ball that contain `b`, and that it is the minimum of the left side minus `|A|`, which was `κ/2 - 1` each time.
* arXiv:2509.22731 says that Sikorav conjectured "a known inequality" that Żuk proved. It does not write the conjecture out, and near by it speaks of the form with the diameter. "An inequality of this kind had been conjectured by J.-C. Sikorav" is safer.

*The test that was still waiting.* It has now run. Here `b` is outside of `A` and not in `∂A`. For 7 of the 12 graphs I computed the exact minimum of `Σ (d(b,x) - 1/2) - |A|` over all sets `A` in a ball around `b` (radius 3 to 12) that have a point at distance 2 from `b` and none nearer. The minimum was 2 on the line, 2.5 on the ladder, 5 on the square lattice, 4.5 on the tree of degree 3, 5.5 and 8.5 on the Diestel-Leader graphs (2,3) and (3,4), and 13 on the grandparent graph. So item 2 holds in all these cases, with room to spare. Sets that stay at distance 3 or more from `b` were not tested; the proof covers them.
