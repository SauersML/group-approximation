---
rg: 2
id: six-answers-on-scale-invariant-road-networks
kind: claim
title: "More questions of David Aldous on scale-invariant road networks: the longest route from a point can have infinite mean (question 8), the network on k points can be much too long (question 9), and agreement of routes in the middle does not force one common gate (question 6 (iv))"
---

**Whose results these are.** Questions 5 and 10 were answered by others before us, and here they only get second proofs. Question 5 (traffic is finite) is a theorem of Alec Kriebel. Question 10 (such a network is not a tree) rests on a theorem of David Aldous of 2021, applied by Kriebel and by Alper Ferudun. For Question 4 (i) (nearly straight networks need much road) the proof is Aldous's own, and a small change in it gives a better exponent. For the counterexamples to Questions 8, 9 and 6 (iv) we found no earlier source.

**In plain words.** David Aldous asked ten questions about random road networks that look the same at every zoom level. The main one, about the number of infinite road systems, is answered on `road-networks-have-one-or-two-infinite-road-systems`. The example found there, a network made of two trees that never touch, has a useful freedom: for each pair of places one may choose either tree, by any rule, and the axioms on crossings and on major roads still hold. So one can send a few rare pairs the long way round. This decides two questions in the negative and one more by example. The three other proofs on this page are the ones named in the first lines.

## Statements

The axioms (a *SIRSN*) and `E(∞,r)`, `p(1)`, `D_1` are explained on the page named above. `S(1)` is the union of the routes between the points of a Poisson process of intensity 1, and `ℓ` is its mean length per unit area. All questions are from Section 8 of D. Aldous, *Scale-invariant random spatial networks*, Electron. J. Probab. 19 (2014), no. 15, https://arxiv.org/abs/1204.0817; the arXiv version of 2012 numbers them 27 to 36.

* **Question 10 (Aldous 2021, Kriebel, Ferudun; second proof).** *`S(1)` almost surely contains a circuit, so it is not a tree.* In any network with the axioms of invariance in which `S(1)` contains no circuit with probability `q`, `P(D_1 ≥ t) ≥ q/(72t)` for all `t ≥ 1`; so if `q > 0`, the mean of `D_1` is infinite. Two trees are enough, one is not.
* **Question 8.** *There is a SIRSN in which `E sup_i len R(0,U_i) = ∞`*, where the `U_i` are independent uniform points of the unit disc. So an extra assumption is needed. Bounded stretch is one that is enough; Kriebel has others, and the mean is finite for Poisson lines.
* **Question 9.** Let `Z_1,...,Z_k` be uniform in a square of area `k`. *For each `δ > 0` there is a SIRSN in which the network that joins them has expected length at least `k^(5/2-δ)` for large `k`*, and not `ℓk`. The exponent `5/2` is the largest that any SIRSN allows. So here, too, an extra assumption is needed; the conditions of Kriebel and Shmalo (below) are enough.
* **Question 6 (iv).** *There is a SIRSN in which routes between two small discs almost always agree in the middle (Aldous's property (51)), but routes from a small disc to far away do not all pass through one point of the unit circle (property (50)).*
* **Question 5 (Kriebel's theorem, second proof).** Send traffic from each point to each other point with density `(distance)^(-β)`. *If `E D_1^a < ∞` with `a ≥ 1`, the traffic on the major roads in a bounded region is finite for `2 < β < 4 - 2/(a+1)`.* So this is true for `2 < β < 3` in every SIRSN in which the traffic is defined, and there in the whole range `2 < β < 4` that Aldous proposed if `D_1` has all moments. Defined means that the routes can be chosen measurably in the end points; in the network used here for Questions 8 and 9 they cannot. Kriebel has this statement, under the same assumption, and also `β = 3` without a further moment condition.
* **Question 4 (i).** *If `E D_1 = 1 + α` with small `α > 0`, then `ℓ ≥ α^(-3/4)/1000`.* Aldous had the exponent `-1/2` (Proposition 16). The proof is the one given there, with thin boxes of area 1 in place of unit squares.

## The whole list

| No. | Question, in short | State |
|---|---|---|
| 1 | a mathematically natural network with explicit formulas | open; Kendall and Kahn: Poisson lines with speeds; the network of two trees is quite explicit |
| 2 | a network that looks real | open |
| 3 | all possible values of `(E D_1, ℓ, p(1))` | open |
| 4 | least `ℓ` for given `E D_1` | (i) better exponent here, by Aldous's method; the true exponent for SIRSNs is open; (ii) optimal networks: open |
| 5 | finite traffic | A. Kriebel, October 2026: yes for `β ≤ 3` where the traffic is defined, and with a moment condition for `β > 3`; second proof here for `β ≠ 3`; without moments open for `β > 3` |
| 6 | four implications between properties | (iv) does not hold, here; (i) does not hold, see `finite-road-length-does-not-bound-the-major-roads`; (ii) holds if the routes depend measurably on their end points, otherwise open; (iii) holds in its first form, a finite radius `R(∞)`, and is open as printed; for both see `infinite-routes-merge-in-scale-invariant-networks` |
| 7 | one infinite system of major roads? | one or two, see the page named above |
| 8 | mean of the longest route from a point | not always finite, here; finite for Poisson lines and under moment conditions (Kriebel) |
| 9 | length of the network on `k` points | not always `ℓk`, here; true if `t^4 P(D_1 > t) → 0` (Kriebel), and for the binary hierarchy and Poisson lines (Shmalo) |
| 10 | `S(1)` is not a tree | from Aldous 2021: A. Kriebel and A. Ferudun, October 2026; second proof here |

## What was known

* **Question 10.** The core is D. Aldous, *Route lengths in invariant spatial tree networks*, Electron. Commun. Probab. 26 (2021), no. 31, https://doi.org/10.1214/21-ECP401, Theorem 1.2: in a translation-invariant tree on Poisson points the mean route length between near points is infinite. Aldous does not mention `S(1)` there. A. Kriebel, 6 October 2026, https://github.com/AlecKriebel/Math/pull/882, noticed that this answers the question and checked the passage to `S(1)`, which is needed because the routes of a SIRSN do not begin with a straight piece. A. Ferudun, *The subnetwork S(1) of a scale-invariant random spatial network is not a tree*, preprint, 17 October 2026, https://doi.org/10.5281/zenodo.23427972, full text at https://eulersolve.org/papers, wrote out the passage, gave corrected versions of two steps of the 2021 proof (the theorem itself is not affected), and got the bound above for `t` beyond a bound that depends on `q`, with `7.7·10^(-11)` in place of `1/72`. That paper answers Question 10 (number 36 on arXiv) and none of the others. These proofs use percolation; the one here uses only a loop through the corners of a polygon. We found it without knowing these texts.
* **Question 5.** A. Kriebel, 2 October 2026, https://github.com/AlecKriebel/Math/pull/304: the statement above, with the same range of `β` and the same assumption that routes are chosen measurably, and moreover `β = 3` in every SIRSN, where the traffic is finite but its mean is infinite. Our proof is similar and was found without knowing that text; the priority is Kriebel's.
* **Question 8.** A. Kriebel, 2 October 2026, https://github.com/AlecKriebel/Math/pull/372: the mean is finite for Poisson lines with every speed exponent `γ > 2`, and under conditions on moments; the general question is called unresolved there.
* **Question 9.** A. Kriebel, 30 September 2026, https://github.com/AlecKriebel/Math/pull/41: the expected length is `ℓk + o(k)` if `t^4 P(D_1 > t) → 0`, and in every SIRSN the length inside the square is `ℓk + o(k)`. Y. Shmalo, *Major roads and span length in scale-invariant random spatial networks*, November 2026, https://doi.org/10.5281/zenodo.24238907: the expected length is `ℓk + o(k)` if the expected length of one route outside the disc of radius `t` about its start is `o(t^(-3))`; true for the binary hierarchy. In a second manuscript (in the author's repository `math-brain-public`) also for the network of Poisson lines, for all speed exponents `γ > 2`. Both are stated there as proved by AI agents; Kriebel's and Ferudun's texts also say that they were made with AI. We found no earlier counterexample.
* **Question 4 (i).** The method is Aldous's. The exponent `3/4` is also the right one for the neighbouring question how much road one needs on random towns if every detour is to be short; see `road-length-against-detour`, with a different proof. A related idea, that a route with little detour stays in a thin cylinder that contains no other point, is behind the lower bounds of S. Bhore and C. D. Tóth, https://arxiv.org/abs/2010.02908 and https://arxiv.org/abs/2206.09648.
* **Question 6.** Aldous expected counterexamples to most of the four implications.
* **Trees and stretch.** That one tree has large stretch on a polygon: Y. Rabinovich, R. Raz (1998). The pair of trees: H. Le, L. Milenković, S. Solomon, T. Zhang (2025), see the page named above.
* **Moments of `D_1` for Poisson lines.** J. Kahn, Ann. Probab. 44 (2016), as quoted by Shmalo.

## Attempts and limits

* *Question 6 (i)*, whether finite `ℓ` implies finite `p(1)`: the network of two trees cannot decide it, since there `p(1) ≤ 2 + 2√2` for every rule. It is answered by a mixture of street grids that are refined by large factors: `ℓ` is finite and `p(1)` is not, see `finite-road-length-does-not-bound-the-major-roads`.
* *Question 6 (ii)*, whether unique infinite geodesics must merge: we tried a network of two trees with bridges. It broke at small bridges, which let every point change its tree at almost no cost. If the routes depend measurably on their end points, the infinite routes do merge: `infinite-routes-merge-in-scale-invariant-networks`.
* *Question 5 for `β > 3` without moments*: we expect that some condition is needed, but have no example.

**Status (2026-12-17).** Proved in `six-answers-on-scale-invariant-road-networks-proof`. The proof was written by an AI agent. A second one, who had not seen it before, checked every step by hand and found it correct after small changes, which are made here. No human has refereed it. Searches as on the page named above. They missed Ferudun's paper, which another agent pointed out, and Kriebel's repository, which has texts on Questions 5, 7, 8, 9 and 10; the page was corrected before it was published. We read Ferudun's paper in full, and of Kriebel's texts the statements and most of the proofs on Questions 5, 7 and 9. For the exponent in 4 (i), for 6 (iv) and for the counterexamples to 8 and 9 neither we nor a separate search by another agent (17 December 2026) found an earlier answer; the two misses show that this may change. Zenodo could not be opened that night.
