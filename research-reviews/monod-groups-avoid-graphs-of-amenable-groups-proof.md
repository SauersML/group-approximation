VERDICT: correct
REVIEWER: ga-higman-ref-gn
PROVER: ga-higman

The verdict is for the Theorem (parts 1 to 3), the Corollary and the whole proof. I found no wrong step in them, in the first version or in the revised one.

After the first reading the prover made all six corrections listed below, and replaced the proof of part 2 by the shorter one of section 4. I read both revised files again in full; the result is in the last section.
It asked for one more change, in the title of the route (not in the proof). This change has been made too, and no correction is open.

Sections 1 to 6 describe the first version. Line numbers there: "S" is `monod-groups-avoid-graphs-of-amenable-groups.md`, "P" is the `-proof` file, first version of 2026-12-15.

## Corrections asked for after the first reading (all made)

1. **S5, title (must be changed).** "so G_n has only trivial maps to groups built from amenable or residually finite groups by the usual permanence steps for soficity" is stated without condition. The usual steps include amalgams over arbitrary amenable
   groups. For even `n` the text itself (S33-34) needs that `Hig_(n/2)` has no nontrivial map to the amenable edge groups, and says that this is not known. The title should carry the condition (for instance "for odd n, and for even n when the edge groups are
   elementary amenable"), and it should say `n >= 9`.
2. **S32-33, credit for HNN extensions.** Elek--Szabó, *Sofic representations of amenable groups* (arXiv:1010.3424, Theorem 1), treats amalgams only; the word HNN does not occur in the text. HNN extensions and all graphs of groups with sofic vertex
   groups and amenable edge groups are Theorem 1.2 of Ciobanu--Holt--Rees, *Sofic groups: graph products and graphs of groups* (arXiv:1212.2739, Pacific J. Math. 271 (2014)), who say that most of the extra argument is in Collins--Dykema, Corollary 3.6.
3. **S32, "The known general ways".** The list is not complete. Graph products of sofic groups are sofic (Theorem 1.1 of the same paper) and are missing. The conclusion survives, see section 6. Write "the standard ways", add graph products, and do not claim
   that the list is exhaustive.
4. **S35-36, "cannot be adapted to G_n, however large n is".** Too strong for a statement on a method. What is proved: neither `G_n` nor a nontrivial quotient of it is residually an amalgam of amenable groups, so no argument that ends with this conclusion
   can work. A variant with nonamenable sofic targets and edge groups that contain free groups is not excluded. Say exactly this.
5. **S34, Chou.** Chou's result is that an infinite finitely generated simple group is not elementary amenable. The sentence about finite quotients needs half a line more: a nontrivial finitely generated group has a maximal normal subgroup, the simple
   quotient is elementary amenable, so it is finite.
6. **S36.** `cyclic-amalgams-with-solvable-edges-are-sofic` was not on main when I looked. It must land before this claim or together with it, or the reference must go.

Optional. (a) "Without inversions" in parts 2 and 3 can be dropped: `G_n` is perfect, so `f(G_n)` preserves the two classes of vertices at even distance and never inverts an edge. This also makes the first half of the title literally true, which speaks of every
action. (b) P73-74 uses the letter `m` in two roles. (c) Part 2 has a proof of a few lines from Lemma 2 alone, see section 4; it could replace P70-77. (d) S40 says that nothing earlier on actions on trees was found; Monod's own splittings of `G_n` (his Theorem 2 (iii), (v) and formula (9)) should be excepted.

## 1. The groups

I compared S10-16 with pages 3 and 4 of the source text. With `(h, u, v) = (y_(i-2), x_(i-2), y_(i-1))` Monod's list `R(x, y, h, u, v)` gives exactly the seven relations of S13; `[h,u]` and `[h,v]` become `[y_(i-2), x_(i-2)]` and `[y_(i-2), y_(i-1)]`, which are among
them. His convention is `[a,b] = a b a^-1 b^-1` (page 4). `u` fixes `x` and sends `y` to `xy`, `v` fixes `y` and sends `x` to `xy`, so the matrices on columns are the ones stated. A script checks all nine relations in `GL_3(Q)` with this convention, and shows that two of them, `[h,x] = x` and `[h,y] = y`, fail with
`a^-1 b^-1 a b`. The current arXiv version is v2, the one I read. Crossref confirms Expo. Math. 35 (2017), no. 2, 226-235.

## 2. Part 1 (P11-25)

* No generator is killed: `x_i = 1` gives `y_i = 1`, this gives `y_(i+1) = 1`, and so on; then all `x_j = 1`. Correct.
* `P_i` is infinite: the step by 2 returns to its start for both parities, on all indices for odd `n` and on one class for even `n`; this is all that the smallest prime argument needs. Correct.
* `P_i = Z^2`: the kernel is invariant under both matrices, has infinite index, and two different unipotent matrices of this kind have no common invariant line. Correct.
* The squares act as Sanov's two matrices, so they are a basis of a free group already in `Gamma`. The shift `i -> i + 2` gives `x_i^2, y_(i+1)^2`. Correct.

## 3. The graph lemma (P27-41)

Read line by line: the ranges are right (`y_s` in `C` for `j < s < t` puts `x_j, ..., x_(t-2)` in `R`), the cases `t = j + 1` and `t = j + n` are covered, and the case without any `y_i` in `R` is where the parity enters. Computation: for `n = 3, ..., 10` I ran
through all `3^n` sets `C` without a pair `x_i, y_(i+1)`. The complement is always nonempty and connected, with the single exception `C = {y_i}` for even `n`, as the lemma says.
The script also confirms that the edges of `B` are exactly the pairs `a, b` for which some relation has the form `[a,b] = ...`.

## 4. Fixed subtrees and parts 2 and 3 (P43-77)

* Lemma 2: the four pairs from the normalizers and the pairs from `h = y_(i-2)` are together all edges of `B`. The argument for `h` is right: `T_i` is contained in `h T_i`, both nearest points have the same distance from `p`, and nearest points in a subtree are unique.
* Lemma 3: distances are integers, so the minimum exists. `g` is not in `C_e` because it does not fix `t`. A subtree that does not contain `e` lies on one side. The generators in `C_e` contribute 0 at both ends. Correct.
* Part 3: the map `a_j -> y_(2j)` respects the relations, and `f(y_0)` is not 1. Correct.
* Part 2: `Z` is connected because consecutive `Fix(x_j)`, `j` in `J`, meet; it misses `t` because `y_(j+1)` fixes `t`; every `y_m` meets `Z`, for both parities. So all `y_m` fix `t'`. Correct.

**A second, shorter proof of part 2.** Fix any vertex `r` of the tree. Take a generator `g` for which `d(r, Fix(g))` is largest, and let `p` be the vertex of `Fix(g)` nearest to `r`. If `g'` is joined to `g` in `B`, take `q` in `Fix(g) ∩ Fix(g')`. The path from `r` to `q` runs through `p` and
through the vertex `p'` of `Fix(g')` nearest to `r`, and `p'` is not farther from `r` than `p`. So `p` lies between `p'` and `q`, and `g'` fixes `p`. So all neighbours of `g` in `B` fix `p`. For `g = x_i` the neighbours include `x_(i-2)` and `y_(i-1)`; for `g = y_i` they include `x_i` and `y_(i+1)`. Both
are pairs as in part 2. This needs only Lemma 2, no parity and no Lemma 3. So part 2 is confirmed by an independent argument.

**The same as a computation.** Intersection graphs of subtrees of a tree are chordal, so part 2 says that no chordal graph contains `B` and avoids all pairs `x_i, y_(i+1)`. An exact search over elimination orders confirms this for `n = 5, ..., 10`; it stops at the first step, for the reason just given.
As a control, such chordal graphs do exist for `n = 9, 10` when the edges `y_i -- x_(i+1)`, or the edges `x_i -- x_(i+2)`, are left out. So both families of edges are really used.

## 5. Tests against actual splittings of G_n

* **Monod's splitting (9)**, `D_(n-5) * D'_3` over `T_0 * Q_(n-5)`. The vertex group `D_(n-5)` contains `J_0`, hence `x_(-2)` and `y_(-1)`, a pair as in part 2. The edge group contains `T_0 = <y_(-2), x_(-1), y_(-1), x_(-2)>`, the same pair, so it contains a free group and part 3 does not
  apply. The splittings inside `D_r`, over the groups `Q_i`, are of the same kind. No contradiction.
* **A splitting for even n that Monod does not list.** For even `n` every relation contains `x_i` with `i` of one parity only. So `G_n` is the amalgam of `A = <x_i (i even), all y_i>` and `B' = <x_i (i odd), all y_i>` over `Y = <all y_i>`, subgroups of `G_n`. It is not trivial.
  Let `S_i = <y_(i-2), y_(i-1), y_i>` in Monod's `J_i`. The retraction of `J` to `T` that kills `x` and `y` gives `S ∩ T = <h, v>`, `S ∩ Q = <v, y>` and `Q ∩ T = <v, z>`. In the tree of `D_r`, `r >= 3`, this gives that the `y`-part of `D_r` meets `T_0 * Q_r` in `<h_0, v_0> * <v_r, y_r>`. So
  `Y` is an amalgam inside (9) and contains no `x_i`. Here the generators that fix the edge are exactly all `y_i`, and `G_n` fixes no vertex. So the exception in Lemmas 1 and 3 for even `n` really occurs and cannot be dropped. The theorem is not contradicted:
  `x_0` and `y_1` lie in `A`, and `Y` contains `Z^2 * Z^2` and a nontrivial image of `Hig_(n/2)`. This does not decide whether the hypothesis on `Hig_(n/2)` in part 3 is needed when the edge groups are amenable.
* **All splittings that can be read off from the presentation** (a set `C` of generators that separates `B`): by Lemma 1 the edge group contains a pair `x_i, y_(i+1)` or is the `Y` above. This agrees with part 3 for every `n` tested.

## 6. The corollary (P79-92) and the soficity paragraph

* Members: subgroups of Haagerup groups are Haagerup, so Monod's Theorem 2 (i) applies to the image. `G_n` is perfect. Correct.
* Extensions, subgroups, products: clear. Local embeddings: `1 * 1 = 1` and `g g^-1 = 1` are among the products respected, and initial segments give each relator step by step. Residually `T_n`: finitely many quotients separate a finite set. Direct limits: a finite
  set and its products lift to one stage. Correct.
* Graphs of groups: vertex and edge stabilizers are conjugates of the given groups, and part 3 applies. Correct.
* Amalgams with a map that is injective on both factors: the kernel meets every vertex stabilizer trivially, acts without inversions, so it is free, and free groups are residually finite. Correct. The folding map covers doubles.
* Graph products, which the text omits: if `v` is a vertex of a finite graph, the graph product is the amalgam of `G_(Gamma-v)` and `G_(lk v) x G_v` over `G_(lk v)`, and its map to `G_(Gamma-v) x G_v` is injective on both factors. By the last item of the corollary and induction, `T_n` is
  closed under graph products; infinite graphs follow by direct limits. So the sentence "No nontrivial quotient of `G_n` is reached in this way" stays true, with its reservation, when graph products are added.
* `amalgams-with-retract-kernels-are-sofic` concludes that the group is residually an amalgam of two amenable groups. Part 2 makes every map from `G_n` to such an amalgam trivial. So the sentence that it applies to no splitting of `G_n` is right. The two theorems on cyclic amalgams end in the same way.

Citations: Monod's Theorem 2 (i) needs `n >= 8` and (vi) needs `n >= 9`; both are quoted correctly, and so is his Lemma 4. Higman's groups have no nontrivial finite quotient by Monod's Lemma 3, for every `m`. Chou: Illinois J. Math. 24 (1980), 396-407 is right; the publisher's copy did
not open, so I read the result as quoted in arXiv:1309.0271. Elek--Szabó and Ciobanu--Holt--Rees were opened.

## Weakest point and limits

The weakest point is even `n`: everything there hangs on maps from `Hig_(n/2)` to the edge groups, and whether Higman's groups have nontrivial amenable quotients is not known. The text says so openly; the first title did not, the new one no longer needs it.
Not checked: the literature statement in S40, and what `distinct_from` says about `higman-sterile-class-is-extension-and-ultraproduct-closed`. The computations are finite tests; the verdict rests on the reading of the proof.

Script: `/private/tmp/claude-501/s/344828036201/scratchpad/work/ga-higman/gn/ref-gn/check.py`. It ran through `quick.py` and reports 0.2 s of CPU time.

## Searches, 2026-12-15

WebSearch:
1. `Monod "Variations on a theme by Higman" Expositiones Mathematicae 35 2017 226-235`
2. `Chou "Elementary amenable groups" Illinois J. Math. 24 1980 396-407 finitely generated simple elementary amenable group finite`
3. `sofic groups permanence properties amalgamated free products HNN extensions doubles graph products survey`
4. `Higman group generalizations actions on trees fixed points property FA`
5. `Sanov 1947 free group matrices (1 2; 0 1) (1 0; 2 1) theorem`

Pages opened: Crossref record of Monod's paper, arXiv abs/1604.05454, arXiv:1212.2739, arXiv:1010.3424, arXiv:1309.0271, arXiv:1202.6044 (nothing used), Project Euclid copy of Chou (empty).

## Second look, 2026-12-15

Files read: statement (sha256 begins `4ea31c6d19d3cf73`), proof (`09726d221a7a2a77`). Line numbers in this section refer to these versions.

**Asked for at the second look (made since, see the final check).** P5, the new title of the route, speaks of "a pair that generates a free group". For the images in `Gamma` this is not proved. Part 1 gives a free group only for the squares `f(x_j)^2`, `f(y_(j+1))^2`. The two elements themselves act on `Z^2` as `(1 1; 0 1)` and
`(1 0; 1 1)`, which generate `SL_2(Z)`, and this group is not free, so the action does not give more. They do generate a free group in `G_n` itself, but the claim is about all nontrivial quotients. Correct wording: "a pair whose squares generate a free group". The theorem and the proof say it correctly.

**Checked and right.**

* Title of the claim. Both halves are proved for all `n >= 9`: the first by part 2 together with the note on inversions, the second by part 2, since an amalgam of amenable groups acts on its tree with amenable vertex stabilizers. The unproved statement for even `n` is gone.
* The note after the theorem. A perfect group has no map onto `Z/2`, so all elements of `f(G_n)` move vertices by even distances, and an inversion moves some vertex by an odd distance. Part 2 can then be applied to `f(G_n)` in place of `Gamma`.
* Section 4 of the proof, part 2. On the path from `r` to `q` the order is `r, p', p, q`, because `d(r, p') <= d(r, p)`; the part from `p'` to `q` lies in `Fix(g')`. The four adjacencies used, `x_(i-2) -- x_i`, `y_(i-1) -- x_i`, `x_i -- y_i`, `y_i -- y_(i+1)`, are edges of `B`. The case that `r` is fixed by all
  generators is included. Lemmas 1 and 3 are still used, for part 3.
* "What it means for soficity", first item. Graphs of amenable groups are covered by part 2 in the same way as amalgams. I opened the proofs of the two theorems on cyclic amalgams (the first time I had read only the statements): both end by applying `amalgams-with-retract-kernels-are-sofic`, so they do
  end with the conclusion named there.
* Second item. The credits match the two papers: Elek--Szabó, Theorem 1, for amalgams; Ciobanu--Holt--Rees, Theorem 1.2 for graphs of groups and Theorem 1.1 for graph products. The condition for even `n` is stated. The bracket on graph products is right; it is an induction on the number of vertices, and
  infinite graphs follow by direct limits. The sentence on Chou now has the step through a simple quotient.
* Credit and literature lines: no objection. As before I did not repeat the literature search.

**Advice on wording, not a condition.** (a) S7, `distinct_from`: "shows that the method used there cannot work for them" is the phrase of correction 4 in another place, which I missed the first time. The proof there attaches copies of `K` to Higman's group by amalgams over infinite cyclic groups. What is proved
here is that `G_n` has only trivial maps to groups obtained in this way from groups in `T_n`. It would be better to say this. (b) In the bracket on graph products add "by induction on the number of vertices".

Not checked, as before: what `distinct_from` says about `higman-sterile-class-is-extension-and-ultraproduct-closed`. No new searches and no new computations.

Final check, 2026-12-15: the title of the route, the `distinct_from` entry on `monod-higman-cycles-of-length-five-are-sofic` and the bracket on graph products are changed as asked, all three are right, and a checksum comparison shows no other change since the second look; the verdict holds for the statement with sha256 `a73798aeb14b561e...` and the proof with `e61a35687c8d0366...`.
