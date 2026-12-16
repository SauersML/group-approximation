VERDICT: correct
REVIEWER: op-walks-reader3
PROVER: op-walks

## State after the changes

The verdict above is for the revised text. Every step of the proof holds, given the cited theorems. Nothing is left to change. For the first text the verdict was "gaps", because of R1 and R2 below. The sections after this one describe the first text and are kept as they were.
In the revised text I read both pages again, and I checked the changed places in detail.

- *R1, statement (P).* Done. The text says "without backtracking" in (P) and fixes the meaning of "path" for the rest of the proof. Another path with the same label has no backtracking either, because the labelling is reduced. So the new (P) is what Osajda proves.
- *R2, Lemma 2.* Done. The minimum is now over all paths and all diagrams. The three steps (reduced, disc, arcs of `t` are short) are right, and each one lowers the number of edges.
- *R3, the generators are different.* Done, with the count of Section 3. There is no circle.
- *R4, the second item of "Attempts".* Done.
- *R5, "Status".* The placeholder is gone. The new text describes my check truthfully. I had not seen the pages before, I derived every step, I found the two places and gave the repairs, and I did not check the proofs of the cited theorems. It leaves out R3, where only a reason was too short. That is acceptable.
- *R6, the older page.* Done. Its open question 1 now says that the question is answered by another method, and links to this page. The two pages no longer contradict each other.
- *Wording.* The title has the right end points. Section 1 now says "increasing". The hypotheses of the labelling theorem include the condition on `floor(lambda g_j)`. The seam is described correctly. Question 3 says `k = 4`. `d/2 > 3` is right.
- *A new reference.* The claim page now gives the journal of the paper of Kassabov and Pak: Groups Geom. Dyn. 20 (2026), 1493-1521. The bibliographic record agrees. I also read the authors' version of April 22, 2026. The quoted sentence is still in Section 6.1, word for word, and the question about the spectral radius is still printed as open.
- *One more sentence in Lemma 2.* Done. A first revision said "For the same reason `t` has no backtracking". This reason was wrong: when `t` turns back, its two edges can end at different vertices of the diagram, and then nothing can be cut off. The proof did not use the sentence. It is deleted. The text now says that an arc of `t` in a face has no backtracking, because it is a part of the boundary of a face, whose label is that of a simple closed path. This is right, and it is all that (P) needs.
- *A picture.* It was added to the claim page after my check. I have not looked at it, and "Status" says so.

## Summary of the first review

The theorem follows from the argument. I derived every step again and found no wrong conclusion.
Two places do not hold as they are written: statement (P), and the minimality argument in Lemma 2. Both have a short repair. I give the text and I checked it. With these two repairs I had no open objection to the proof.
A third place (the `k` generators are different) has a reason that is too short.
The claim page has one wrong explanation in "Attempts", a placeholder that was left in, and some loose wording.

## Required changes (first text)

**R1. Statement (P) is false for paths that turn back.** Place: Section 2, (P); used in (F2), (F3), Lemma 2.
A path that goes back and forth over one edge can be as long as we like. Its label `s s^-1 s s^-1 ...` is read at every edge with the letter `s`. Osajda says before his lemmas that all paths are without backtracking. The proof does not repeat this.
Repair: write in (P) "a path without backtracking" and "no other path without backtracking", and say that this holds for (F2) and (F3) too.
All uses survive. The common paths in Section 4 are geodesics. Arcs of faces are parts of simple closed paths in some `Theta_j`.

**R2. Lemma 2: the new path need not be simple, so the choice is not contradicted.** Place: Section 3, proof of Lemma 2, "This contradicts the choice".
The minimum is taken over simple paths `t` in `Theta` and reduced diagrams. The step removes an arc `a` of `t` and puts the rest of the boundary of the face `Pi` in its place. The rest of this boundary can meet `t` again in `Theta`. Then the new path is not simple and is not in the class. The new diagram also need not be reduced. The lemma of Gruber and Sisto that is cited takes all paths, not only simple ones, so the citation does not cover the restriction.
Repair, which I checked:
- Take the minimum over all paths `t` in `Theta` from `x` to `x'`, simple or not, and all diagrams for the closed path `p`, `t`, `p'` after `o'`.
- A diagram with the smallest number of edges is reduced. Otherwise an interior arc could be removed, and the merged face could be cut into faces with simple labels. No edge is added.
- Its boundary visits no vertex of the diagram twice. The two geodesics after `o'` and the copy `Theta` meet in `X` only in `o'`, `x`, `x'`. If `t` visited a vertex of the diagram twice, the part of the diagram inside this loop could be cut off and `t` made shorter.
- So the diagram is a disc. The replacement step now stays inside the class and lowers the number of edges.
The rest of the proof of Lemma 2 is unchanged.

**R3. The generators are different: the reason is too short.** Place: end of "Known facts", "since all relators are long".
Long relators alone do not exclude short consequences. The cancellation condition is needed.
Repair: a shortest nontrivial closed path of length 1 or 2 would bound a reduced disc diagram. By the count at the start of Section 3 some face has an exterior arc longer than `(1 - 3 lambda)` times its boundary, or the disc is one face. Both are longer than 2. That count does not use that the generators are different, so there is no circle.
The number `k` in the theorem and the words "no double edges" in Lemma 1 depend on this.

**R4. Claim page, "Attempts", second item: the example does not show what is said.**
The text says that a kernel whose elements are long can be invisible, and that the example on the page about free kernels shows this. In that example the kernel is generated by `(1,t)` and `(1,u)`. These are products of two generators, for example `(a,1)^-1 (a,t)`. So the kernel has very short elements.
Repair: "A kernel can be invisible. The page about free kernels has an example, there with short elements. A kernel with only long elements may be invisible too, because a good set need not contain long closed paths." The last sentence is a remark, not a result.

**R5. Claim page, "Status": the word READER_LINE is a placeholder.** Replace it.

**R6. The page about free kernels still lists as open whether the Cheeger constants take continuum many values.** If this page is published, that item must be changed. The two pages contradict each other otherwise.

## Smaller points of wording

- "Kassabov and Pak ask whether it takes continuum many values." They do not ask it as a question. They prove it from a conjecture and say that the conclusion remains open. Better: "They derive from a conjecture that it takes continuum many values."
- "It has exponentially many points in the girth, and the seam has few." The bound for the seam is also exponential in the girth, `2 * 2^(15 lambda g)`. Only the exponent is much smaller. Say this.
- The claim page and the title of the route say that the average degrees increase to `d`. Section 1 only says that they converge from below. Say "increasing" in Section 1, or change the title. The proof needs only `d_j < d` and `sup d_j = d`.
- The title says "between `1 - 8/k` and `1 - 6/k`". The lower end is included and the upper end is not. The theorem says it correctly.
- "Do four generators suffice" should say whether an inverse is counted. In the theorem `k` counts the symmetric set.
- "A chain with strict inequalities would give continuum many values": the chain must be uncountable.
- In (2) and after it, `d/2 > 3` is true, so every vertex has at least 4 neighbours. The text uses only 3. This is no error.
- The case `W = Y` cannot occur. The point `o` is in `Y`, and every point of `W` has height above `4 lambda g`. The text treats the case correctly anyway.

## 1. Literature

**Osajda, Theorem 1 (the precise form is at the end of his Section 2).** The standing hypotheses are: finite disjoint connected graphs, degrees at most `D`, girth to infinity, diameter at most `A` times girth, `lambda <= 1/6`, and `1 < floor(lambda g_n) < floor(lambda g_(n+1))`. Section 1 of the proof arranges all of them. The last one follows from `lambda g_1 > 10` and growth by at least 1. The text of Section 2 names only three of them. It could add the last one, because this is why the growth by 1 is there.
The conclusion is: the labelling is reduced, and no label of a path of length at least `lambda g_n` in `Theta_n` is the label of another path in the union. Up to backtracking (R1) this is (P).
The numbers of labels are `L = ceil(2 D e^4 D^(2A/lambda + 1))` and `L' = ceil((4 D e^4)^(1/E))` with `E = lambda/(16 lambda + 8A)`. They depend only on `D`, `A`, `lambda`. The labelling is the product of two labellings, so the number of letters is bounded by a function of `L` and `L'`. This supports "k does not depend on d". The same finite alphabet can be fixed for all `d`; letters that do not occur do no harm.
I followed the proof of the theorem in outline: both uses of the local lemma, and the list of cases. The paths in the bad patterns are simple when they come from two equal labels, so the count of bad labellings is meant for simple paths. I found no obstacle.

**(F1).** This is the lemma on convex embedding. It needs `Gr'(1/6)`. (P) gives `Gr'(lambda)`: two essentially distinct lifts are different paths, so a piece is shorter than `lambda` times the girth. (P) also excludes label preserving automorphisms and isomorphic components.

**(F2).** This is the basic lemma on diagrams and the remark after it. It needs `Gr(6)`. The stronger bound by the girth follows from (P). Correct with R1.

**(F3).** Correct with R1. The common path has two lifts with equal labels. By (P) they are the same path, so the two copies are equal.

**Strebel's formula.** Quoted correctly. I derived it again from Euler's formula for a disc: `2(3V - 2E) + 6F - 2E = 6`.

**Bourgain and Gamburd.** The use is right: a fixed finite set in `SL_2(Z)` gives expanders mod `p`, for large `p`, exactly if it generates a group that is not elementary. `b` and `b'` are free generators of a free group of rank two. I did not have the paper itself. I compared with a search result that reports the authors' announcement of 2006.

**Kassabov and Pak.** The quoted sentence is printed exactly so, in Section 6, after the proposition that depends on the conjecture. The definition of the Cheeger constant is the same. The question about the spectral radius is printed there, in the introduction and as an open problem.

## 2. The steps

**Section 1.** `M` is well defined mod `n` and has `m` elements. A path without backtracking in the cover spells a reduced word, because each letter and direction gives one edge at a vertex. A reduced word that is trivial mod `p` but not in `SL_2(Z)` has an entry of size at least `p - 1`. So `g >= c_1 log p`. The diameter is at most `C_1 log p + n`. The constants `c_1`, `C_1` do not depend on `d`, `m`, `n`, and `n` is absorbed by large `p`. So `A_0 = C_1/c_1 + 1` works and is universal.
The shares: a vertex receives `2` from `b, b'`, `1_M(i)` from `c`, and `s_i + 1 - s_(i-1) = 1 + m/n - 1_M(i)` from `a`. The sum is `3 + m/n`. All shares are at least 0. So property 4 holds for every subgraph.
The order of choices is: fractions, then primes one after the other. The gap `d - d_j` is positive and fixed before `p_j`, and `g_j` tends to infinity with `p_j`. So (1) is possible. No circle.

**Section 2.** Closed paths and simple closed paths give the same normal subgroup. `D(G) >= d` is clear from (F1).

**Counting in Section 3.** After vertices of degree 2 are forgotten, all degrees are at least 3. Boundaries of faces are cyclically reduced, so there are no vertices of degree 1. Two exterior arcs of one face cannot follow each other directly, since the vertex between them would have degree 2. So `i >= e` for `e >= 2`, and such a face contributes at most `6 - 3e <= 0`. A face with `e = 0` has more than 1000 interior arcs. A face with `e = 1` has `i >= 1` when there are two faces. The sum over good faces is at least 6, each gives at most 3. So there are at least two, and if exactly two, both have `i = 1`. A face whose boundary touches itself does not disturb this.

**Lemma 1.** `v` is not on `p_2`, because `h(v_2) <= h(v)` and `v_2 != v`. The parts after `o'` are disjoint. If `o' = v_1` or `o' = v_2` the path has length at least 3, because `v_1 != v_2`. An inner point of an exterior arc lies on one face only. So at most one good face is at `o'` and one at `v`. This gives exactly two, with `i = 1`. The numbers `(1/2 - lambda)|boundary| - 1` are right, also for a single face, where one gets `(1/2)|boundary| - 1`. The copy contains `v_2`, because `v` is an inner point of the arc.
The case that `o` lies in the copy makes no difference.

**Lemma 2.** If `o` is in `Theta`, all entries are `o`. Otherwise `o'` is not in `Theta`, so `o' != x, x'`. The closed path is simple when `t` is. With R2 the rest holds: a good face away from `o'` has at most `(1/2 + lambda)` of its boundary on `t` and one geodesic. This is less than `1 - 3 lambda`. So its arc meets both geodesics and contains `t`. The single face case: equal lifts would put both geodesics into `Theta`, which is impossible. So `t` has two different lifts and is short.

**Section 4.** (2) is a subtraction and is right with the strict sign.
`C` is finite: heights on `Y` are bounded, so the girth is bounded, and a copy is given by `j` and the position of one point.
Finding members of `C`: `z` has a neighbour in `Y` off `gamma`, since `gamma` contains only one neighbour of `z`. The distance from `x_0` is at least `(1/2 - 2 lambda) g - 1 > 5 lambda g` for `g > 10000`.
(3), first case: the two last pieces of `gamma` have a common part of length at least `min(4 lambda g, (1/2 - lambda) g' - 1)`, which is at least `lambda min(g, g')`. Right.
(3), second case: a geodesic that has left a convex set does not return. So `z'` is in `Z`. The point `z` is not `o`, because the geodesic passes through `w'` at height above `4 lambda g`. The common part of the two pieces ends where `gamma` leaves `Theta`. So its start is at `x''`, and `h(x'') > h(x) + 3 lambda g`. If the pieces do not meet, `h(x'')` is even larger. With Lemma 2, `m(Theta) < h(x) + lambda g < h(x'') <= m(Theta'')`. Right.
Edges between two points of `Theta` lie in `Theta` by convexity.
Size of `W`: two neighbours of `w` have geodesics to `x_0` of length at most `r`. These do not pass through `w`. So there is a cycle of length at most `2r + 2`. The paths of length `s` stay at distance at least `g/6 - 1 > 5 lambda g` from `x_0`. There are at least `2^s` of them with different end points.
Final inequality: `2^(-g/12) * 2^(g/3 - 1) < 16 * 2^(g/12)` gives `2^(g/6) < 32`. The bound `|B| <= 2 * 8^(5 lambda g)` is right for degree at most 8, and `15 lambda <= 1/12`. Contradiction for `g > 10000`.

## 3. Attempts to break the theorem

- *Two copies glued along a path of length `l`.* This gains about `(d - 2) l + d` against the average `d`. The loss is `(d - d_j)` times the number of points of the copy. By (1) and the size of the copy the loss is larger. A condition like (1) is needed: if `d_j = d` were allowed, two different copies that meet would together be denser than `d`. The proof uses (1) at the right place.
- *Letters that do not occur, or a free factor.* Two dense pieces joined by a free edge gain 2 in `2E`. By (1) this is less than the loss in one copy. The proof covers this case, because it does not use that all letters occur.
- *Free group.* No relators give `D = 2`. No conflict.
- *Spectral radius.* The inequality `1 - rho <= phi` gives `rho >= d/k`. The general lower bound for `rho` is much larger for large `k`. The other inequality gives an upper bound near 1/2. No conflict.
- *Few generators.* The numbers of labels in the source are at least `10^900` and `10^13000` here. Nothing is claimed for small `k`.
- *Overlaps of copies.* Two different copies meet in a convex set without a path of length `lambda` times the smaller girth, so in a tree. A copy may meet many other copies. The proof avoids this problem by choosing the outermost copy.
- *Is `d` attained?* No. The argument of Section 4 also works for a smallest nonempty set with `2E(Y) >= d|Y|`: then (2) holds with "at least", every vertex still has at least 3 neighbours in `Y`, and the final inequality has the same contradiction. So `d` is a supremum and not a maximum. This is consistent with the page, which says "in the limit".

**A small program of my own.** It checks these things exactly:
- The side conditions in Sections 3 and 4 hold for `g >= 10000`.
- All 22408 reduced words of length 1 to 5 in `a, b, b', c` give different matrices for each length, never the identity.
- `b, b'` generate `SL_2(p)` for `p = 3, 5, 7, 11, 13`.
- For `p = 3` and `m/n = 0, 1/2, 2/3, 2/5, 3/4` a flow computation, which does not use the shares of the proof, shows that no subgraph is denser than the whole.
It does not check the group or the geometry.

## 4. Does the claim page promise too much?

The theorem on the page is what the proof gives. "In a stronger form" is right. "The proof gives no good value for `k`" is right.
"What stays open" is fair. Item 2 is correctly attributed.
The item on free products is marked as a rough computation, and I agree with it for the simplest case: with an infinite amenable factor the best sets reach only the degree of the factor.
The sentence about the program is right. The program checks the shares exactly, and this gives property 4 for all sets in the graphs that it builds.

## 5. Weakest point

The weakest point of the text is Lemma 2, because everything in Section 4 uses it and its minimality argument is the only one that does not close as written.
The weakest point of the whole is the dependence on the labelling theorem. The result needs its full strength: long labels differ between all graphs, with one finite alphabet.

## 6. What I did not check

- The proof of the labelling theorem in every constant, and the proofs of Bourgain and Gamburd.
- The proof on the page about free kernels. I read only the claim page, for the quotation and for R4 and R6.
- Whether the result is new. I made one web search on the topic and saw no earlier answer. This is weak evidence.
- I did not open the earlier reviews in the folder.
