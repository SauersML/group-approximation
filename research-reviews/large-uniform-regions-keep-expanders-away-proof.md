VERDICT: correct
REVIEWER: fresh-ai-reader-2
PROVER: op-lists-graphs

This verdict is for the second version of the page. The first version got the verdict "correct-after-changes". Everything from here to the last section was written about the first version.

## Short form

Items 1 and 2 are true, and the proof of both is complete. I tried to break every step and found no gap. Section 4 of the proof is also right, with one small step left unsaid.

The text around the statement needs changes, and three of them matter:

* **The printed question already had an answer.** A paper of October 2025 contains an ergodic unimodular random tree and says that it is not a local limit of expanders. The page says "We found no earlier answer to the question". That must go.
* **One credit is wrong.** Elek proved the theorem on limits of finite graphs for all unimodular random trees with bounded degrees, not "for a special case".
* **Open problem 2 is not open.** It follows from a theorem of Amit and Linial of 2006.

In addition, one sentence of the plain-words part is false as it stands, because it leaves out the bound on the degrees.

How I worked: all steps by hand; the two cited texts read at the places used; a few web searches by topic; one small program of my own (about a second). I did not run the authors' program.

## What I checked, section by section

**Section 1, the test.** Correct.

* Whether a vertex is in `A_L` can be read from a ball of radius `L` plus the radius of `P`. So the shares converge, also if the degrees of the finite graphs are not bounded.
* Let `vw` be an edge with `w` in `A_(L+1)` and `v` outside. The ball of radius `L` around `v` lies in the ball of radius `L+1` around `w`. So `v` is in `A_L`, has `P`, and has at most `D` edges. The number of edges is at most `D` times the size of `A_L` without `A_(L+1)`. This count needs no assumption on the size of `A_(L+1)`.
* Case `a_(L+1) < 1/2`: the supposition holds for large `n`, and the limit gives the inequality.
* Case `a_(L+1) = 1/2`: then `a_L = 1/2`, because `a_(L+1) ≤ a_L ≤ a_0 ≤ 1/2`. The smaller of the two sides has a share that goes to 1/2. So there are at least `(c/2 - o(1))|G_n|` edges, but only `o(|G_n|)` are allowed. The contradiction is real, so this case never occurs.

**Section 2, the sequence.** Correct. The pairs (block of twos, next block of threes) are independent and equally distributed, so their shift is ergodic. The set "a block of twos begins at 0" has this shift as its first-return map. The mean height is finite. A tower over an ergodic map is ergodic. `P(d_0 = 2) = 1/2` follows since both kinds of blocks have the same length distribution.

**Section 2, the tree.** Correct. Between the levels `i` and `i+1` each vertex on both sides has `d_i` edges across. So the rule is consistent. The tree is built outward from any vertex in only one way. This gives uniqueness, and it gives an automorphism that keeps the levels and takes any vertex of a level to any other, and any edge between two neighbouring levels to any other.

**Section 2, unimodular.** Correct. I redid all four terms.

* Neighbours above: `d_0` of them, value `f(ω)` on the left side and `g(ω)` on the right side.
* Neighbours below: `d_(-1)` of them. In `S^-1 ω` the levels are raised by 1, so the lower end of the edge has level 0. The value is `g(S^-1 ω)` on the left side and `f(S^-1 ω)` on the right side.
* With `d_(-1)(ω) = d_0(S^-1 ω)` and stationarity both sides are `E[d_0 f] + E[d_0 g]`.
* Proposition 2.2 of Aldous and Lyons says exactly what is used.
* `F` sees only the unlabelled tree, so the passage from the sequence to the tree without levels costs nothing.

**Section 2, ergodic.** Correct. A set that ignores the place of the root pulls back to a set of sequences that is invariant under the shift. By Theorem 4.7 of Aldous and Lyons this is the same as "extremal", that is, "not a mixture".

**Section 2, the regions.** Correct. All levels from `-L` to `L` occur within distance `L`. The degree 4 occurs only as 2 + 2. So the condition is `d_i = 2` for the `2L + 2` positions from `-L-1` to `L`. A block of length `t` holds such a window in `t - 2L - 1` places, which gives the formula. In the lower bound there are `4L + 4` terms, each with `t - 2L - 1 ≥ 2L + 3`. So the bound holds.

Numbers: the mean block length is 1.1106. The formula gives `a_0 = 0.0498`, `a_1 = 0.0073`, `a_2 = 0.0027`, `a_3 = 0.0014`. A simulated sequence of a million levels gave 0.0499, 0.0071, 0.0026, 0.0013. `(L+1)² a_L` stays between 0.017 and 0.050 for the values of `L` up to 99 that I tried. The balance of edges between degrees 4 and 5, and between 5 and 6, also came out equal in both directions.

**Section 3.** Correct. A forest on `k` vertices has at most `k - 1` edges.

**Section 4.** Correct, with one unsaid step (small change 4). The left side changes by at most `2D P(A Δ A')`; unimodularity is used in the right way. Balls of radius `r` with disjoint vertex sets have independent labels, so the variance is `O(1/|G_n|)` because the degrees are bounded. The edge count can be read from radius `r + 1`. The use of the minimum is right: `P(A')` may be slightly above 1/2, and at the end `min(P(A), 1 - P(A)) = P(A)`.

**The picture.** It shows what the page says: layers of random thickness, a ball inside a thick layer, and the three kinds of places with 4, 5 and 6 links. The colours agree with the rule "the layer above decides the links up".

**The quotation.** Word for word right, and so are the number, the date and the remark about questions that may have been solved. In the list, question 22 carries no other person's name, so it is right to give it to Abért.

**The reading of the question.** Fair. A network without marks is a special network. If one also asks that an expander family has bounded degrees, the answer stays "no", since item 1 does not need that. The trivial answer (the infinite path) is described fairly: in an expander family a path without branching cannot be arbitrarily long.

## Errors in the text around the statement

**1. "We found no earlier answer to the question" (status), and "What was known".** There is an earlier answer: H. Jardón-Sánchez and L. M. Tóth, *Skeletons and Spectra: Bernoulli graphings are relatively Ramanujan*, arXiv:2510.13323, October 2025, Section 3.2.

* Theorem 1.3 there is credited to M. Frączyk. It gives an ergodic unimodular random graph with spectral radius below 1 whose version with random labels is not strongly ergodic.
* The graph is a tree. One takes the 4-regular tree, the map from the free group on two generators to the integers that sends both generators to 1, and a random colouring of the integers that is pulled back to the tree. The colours are then written into the tree by hanging a short path on each vertex.
* Remark 3.6 says that these examples, "even though they are non-amenable in a strong sense, they are not local limits of expander sequences".

This is a negative answer to question 22 as printed, although the paper does not mention the question. I checked that it is right with the page's own Section 4. Let `A` be the event that most of the colours on the levels within distance `N` of the level of the root are red. Then `P(A)` is about 1/2, and the expected number of edges that leave `A` is of order `N^(-1/2)`. (One detail there: the root must be chosen with a weight proportional to the length of the hanging path. This changes nothing else.)

The mechanism is the same as here: a tree over a random sequence. What remains of this page:

* an elementary test with an explicit rate;
* a tree in which all degrees are at least 4, while the older example has end points and short hanging paths;
* a complete proof on one page, where the older text refers to an argument sketched for another theorem.

Repair: name the paper in "The question" or first in "What was known"; change the status line; say in the plain-words part that the answer "no" was known since 2025 and that the page gives a simple test and a tree that branches everywhere. Section 4 of the proof should also point to this paper, since the idea of placing random labels on the finite graphs is the one sketched there in Section 2.1.7.

**2. The credit to Elek.** The page says that he proved the limit theorem "for a special case". His abstract (arXiv:0811.1149) says: "We prove that any involution-invariant probability measure on the space of trees with maximum degrees at most d arises as the local limit of a convergent large girth graph sequence." That is the full statement for bounded degrees. Benjamini, Lyons and Schramm call their result a new proof of Elek's theorem. Repair: "(G. Elek, ...; another proof by I. Benjamini, R. Lyons and O. Schramm, ...)".

**3. Open problem 2 is solved.** Take a tree with finitely many types and fixed numbers `m_ij` of neighbours.

* It is unimodular exactly with weights `w_i` such that `w_i m_ij = w_j m_ji`. The weights have rational ratios.
* So there is a finite simple connected graph `H` with these types and numbers. Take suitable even numbers of vertices of each type, join them regularly, and keep one component. The tree is the universal cover of `H`.
* Random lifts of `H` converge locally to this tree, with the right distribution of the type of the root.
* A. Amit and N. Linial (*Random lifts of graphs: edge expansion*, Combin. Probab. Comput. 15, 2006, Theorem 2.1): if `H` is connected and has more edges than vertices, then there is a positive constant such that almost every random lift of `H` has at least this expansion. I read this theorem as quoted in arXiv:1607.01330, Theorem 2.2, not in the original.
* An infinite tree of this kind has a graph `H` with at least as many edges as vertices. Equality holds only if `H` has one cycle. Then the tree is a line with finite pieces attached, which is the trivial case.

So the answer is yes for all trees of this kind except the trivial ones. Repair: delete the problem, or turn it into a remark with this proof, or ask it for random numbers of neighbours. In the last case search first, since much is known about random graphs with given degrees.

**4. A false sentence in the plain-words part.** "In a limit of expanders the chance that all places within distance `L` of you have this property must go down exponentially in `L`." This needs that the places with the property have a bounded number of links. Item 1 says so with its `D`, the plain words do not, and the definition of an expander family on the page has no bound on the degrees. Without the bound the sentence is false. Here is an example.

* Types `k = 0, 1, 2, ...`. Type 0 has the share 3/4. Type `k ≥ 1` has the share `1/(k(k+1)(k+2))`; these add up to 1/4.
* Edges only between neighbouring types, placed as random regular two-sided graphs. A vertex of type `k ≥ 1` has `Mk` neighbours of type `k+1` and `M(k+2)` of type `k-1`. A vertex of type 0 has `2M/3` neighbours of type 1. `M` is a large multiple of 3. For finite graphs stop at a type that grows slowly.
* Let `P` be "not of type 0". It can be read from the degree. Then `a_L = 1/(2(L+1)(L+2))`, which is not exponentially small, and `a_0 = 1/4`.
* It is an expander family. Let `A` have the share `α_k` in type `k`. Let `e_k = M/((k+1)(k+2))` be the edges between the types `k` and `k+1`, per vertex of the whole graph. If `M` is large, at least `(1/2) e_k (α_k(1-α_(k+1)) + α_(k+1)(1-α_k))` of them leave `A`. The bracket is at least `|α_k - α_(k+1)|`, and the types above `k` have the total share `e_k/(2M)`. Adding up bounds the share of `A` outside type 0 by `α_0/4` plus a constant times the boundary. If `A` is at most half of everything, then `α_0 ≤ 2/3`, and the bracket for `k = 0` is at least `α_0/2`. So the boundary is at least a constant times the size of `A`.

Repair: "Suppose that no place has more than `D` links", or "in a limit of expanders with a bounded number of links". The title has the same omission. The example could also go on the page, since it shows that `D` in item 1 cannot be dropped.

## Smaller changes

1. Plain words, second sentence: the question is about *unimodular* trees that are not mixtures. Without this word the question has a cheap negative answer, since each limit of finite graphs is unimodular. A half sentence is enough: "that passes the obvious balance test for limits of finite graphs".
2. The page never says what "ergodic" means. Add: each event that does not depend on the place of the root has probability 0 or 1; this is the same as not being a mixture (Aldous and Lyons, Theorem 4.7).
3. Section 2, unimodular: say that `F` is measurable and depends only on the tree up to isomorphism, and that the ball of radius `r` in `T_ω` depends only on finitely many `d_i`. Then `f`, `g` and the random tree are measurable.
4. Section 4: the variance only gives that the share is close to its mean. Add why the mean converges to `P(A)`: the unlabelled balls have finitely many types, whose shares converge, and given the type the labels are independent and uniform in `G_n` and in `G`. The same for the edge count. Add at the end that `P(A) ≤ 1/2` turns the minimum into `P(A)`.
5. "What was known", third point: "Here the almost invariant sets are visible as uniform regions" mixes two things. The almost invariant sets of Jones and Schmidt have a probability that stays away from 0 and 1. The uniform regions have a probability that goes to 0; only their boundary is small compared with their size. Better: "Here already single regions have a small boundary for their size."
6. Same point: the tree without levels determines the sequence only up to reversal. So the factor is "the sequence of its layers, up to reversal". The conclusion does not change.
7. "What it is not": the test is stronger than it looks, because `c` is the same for all properties `P`. For a fair coin sequence `d_i` each run of twos is exponentially rare, so the property "the degree is 4" alone may not suffice. But the tree is still no limit of expanders of any expansion: use properties read from larger and larger balls, or Section 4. The thick layers make one single property enough. One sentence on this would help the reader, and it would explain the relation to the older example.
8. Item 1: say that "every vertex with `P` has degree at most `D`" is meant for vertices of all graphs, not only for the limit. If it is known only for the limit, replace `P` by "`P` and degree at most `D`".
9. Open problem 1: the condition is the natural one, and I found neither an answer nor this exact question in print. Theorem 1.1 of the paper named above suggests that the labels matter little once the tree is non-amenable. It may be worth asking the problem without labels for trees with all degrees at least 3.
10. Caption: "two links up" is right, but the picture also shows links down. Add "and, inside the layer, as many down".

## Is there a reason why an item must be false?

No. Item 1 is a direct count. Item 2 agrees with the known general picture: a tree over an ergodic sequence that is not periodic has a hyperfinite quotient, so it is not strongly ergodic, and limits of expanders with bounded degrees must be. It also agrees with Sarkar's theorem, which gives only the other direction (limits of expanders with bounded degrees are ergodic), and with Elek's theorem (the tree is a limit of finite graphs, only not of expanders).

## After the changes

I read the new versions of both pages in full. The numbered points above refer to the first version. The four errors are repaired, and the smaller changes were taken up.

**The statement page.** The earlier answer is now named in the plain words, in the section on the question and in the list of what the page is not. The credits to Elek and to Amit and Linial are right. The plain words and the title now have the bound `D`. "Ergodic" and "unimodular" are explained. Item 1 asks for the degree bound in all graphs. The sentence on almost invariant sets is right now. The remark that `D` cannot be dropped rests on the example under point 4 of the errors above. There the inequality of item 1 fails for every fixed rate.

**Sections 1 to 4 of the proof.** Sections 1 and 3 are unchanged. The new sentence on measurability in Section 2 is right. In Section 4 the convergence of the mean and the last step with the minimum are now written out, and both are right.

**Section 5, the proof of the new item 3.** I read it line by line. It is correct.

* *Weights.* The isomorphism classes of `T` with a root are the orbits. So the random root is given by the `w_i`, and unimodularity gives `w_i m_ij = w_j m_ji`. One `w_i` is positive, and `T` is connected, so all are positive. The ratios are quotients of whole numbers.
* *The graph `H`.* The simple two-sided graphs exist, because the edge counts agree and each degree is at most the size of the other side. The regular graphs inside a type exist, because the number of vertices is even and larger than the degree. Each component contains all types, in the right proportions. A tree with these types and numbers is unique once the type of one vertex is given, and `T` is such a tree.
* *Edges and vertices.* Fewer edges than vertices would make `H` a tree, and then `T` would be finite. Equal numbers give one cycle and a tree with two ends. So the theorem of Amit and Linial applies. I know it only as quoted in arXiv:1607.01330.
* *Short cycles.* If the ball around `v` is not a tree, take an edge outside a tree of shortest paths from `v`. Go to one end, cross the edge, and go back until the two shortest paths meet. This is a walk of at most `2r + 1` steps that never turns back at once and meets a vertex twice. Before the first repetition the walk is at a vertex that it has reached only once. So the only used edge there is the one it came from, and the next edge is new. At most `2r` pairs of its matching are known. So the bound `(2r+1)/(n-2r-1)` for one step is right. There are boundedly many walks and steps, so the probability is `O(1/n)`.
* *The limit.* The types have exactly the shares `w_i` in each lift. A ball that is a tree is the ball in `T`. So the chosen lifts converge to `T` with its random root.

Three wishes about words, none of them needed for the truth of the page:

1. Last sentence of Section 5: say "for all large `n`", and let the radius `r` grow slowly with `n`, so that one choice works for all radii.
2. In the older example not only the colours but also the level modulo 3 is written into the tree.
3. "In print since October 2025": it is a preprint, so "public since October 2025" is more exact.
