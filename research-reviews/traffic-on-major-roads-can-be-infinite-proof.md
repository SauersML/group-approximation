VERDICT: correct
REVIEWER: ref-networks
PROVER: ald-sirsn

The proof on main is the version that was read, with the wordings of part 4 put in, see the last lines of this page.

# Review: traffic-on-major-roads-can-be-infinite (Aldous question 5, 3 < β < 4)

Reader: ref-networks, 17 December 2026. First reading by anybody but the author, independent (nothing in it is mine). By hand, every line, no computer check. Novelty and credit not judged.

| file (working files of the author) | sha256 | verdict |
|---|---|---|
| traffic-on-major-roads-can-be-infinite-proof.md | acb179ac3bfca7a4783e7a7f74071884e262283ac29c5b17eca8743a578c343e | **correct**; wording points in part 4 |
| traffic-on-major-roads-can-be-infinite.md | ba8e00e61e9948f3094156a58f97ba47efd86c3359d2fc77d0cb74aaa05d99aa | **correct** |

Used from one-route-to-infinity-does-not-force-merging-proof.md, version 386fd52f638737ccb8053a2575ef428d0a30e4e19edee6103febdcbf91d0ce20: 1.1, 1.2, 1.3 (a), (b), 1.6 and 3.1, read again in this version, all hold. The repair of 6 (ii) (low halves, 3.3, 3.4) is not used, since all points are red.

## 1. Four questions

1. **Is it a SIRSN with all axioms? Yes.**
   - Compatibility: 3.1 holds with the open vertices alone. Each contradiction there produces a vertex which is already open (it is the crossing vertex of one of the two routes) and which separates the ends of the other route. So it lies in the smaller set too. The case with b' on the edge of a pocket of b is excluded by the levels: the other corners of the pocket have level at most λ(b)-1.
   - Invariance: a mark depends on a difference of levels only. Shift by 2 levels under scaling by 2, then random rotation and scale.
   - 1 < E D_1 < ∞: part 2 below. p(1) < ∞: chains only, as before. Finite length per area follows from it. Routes are simple, with corners accumulating at the ends only.
   - The routes are jointly measurable, so the traffic is defined. Kriebel needs the same.
2. **Is the traffic itself infinite? Yes, almost surely, not only a bound or a mean.** The proof bounds ψ(I) from below by a divergent sum, for one fixed piece I of road. This matters: for β = 3 the MEAN traffic is infinite in every network by Kriebel, although the traffic is almost surely finite. A proof through the mean would have shown nothing.
3. **Does it fit Kriebel at the border? Yes, exactly.** In the example the mean of Z_i is of order 2^i · Π(1 - 3/(2l)), so 2^i · i^(-3/2). The sum over i of Z_i 2^(-(4-β)i) is then finite in the mean for β = 3 (sum of i^(-3/2)) and infinite for every β > 3. The same series i^(-3/2) makes E D_1 finite. Also E D_1^a = ∞ for all a > 1, as Kriebel's bound 4 - 2/(a+1) demands: the part of E D_1^a from g_G is of order g_G^(a-1) h^(-3/2).
4. **Does it answer the question as printed? Yes, in the negative sense.** Printed (arXiv version, Open Problem 31, read through a helper): "Show that, perhaps under regularity assumptions on the SIRSN, for 2<β<4 the construction above gives a locally finite measure" on E(∞,1). The example shows that for each β in (3,4) an assumption is needed. It does not say which one is right, and the page does not claim so. The definition of the traffic (all pairs, density |z|^(-β), length along the route) is the same. Kriebel's text says that this case is open there and that no counterexample is constructed. The pull request is an unmerged draft.

## 2. Mean length (section 2)

- 2.1: nested squares give λ(b) <= G + 2. Without a crossing both points climb to the one red hypotenuse in S. Holds.
- 2.2: vertices of level G - 2i on the half are the odd multiples of 2^(-i) g_G, with parent Y. Nearest multiple odd is the same as digits i and i+1 different, in both cases. The sums mod 2 of neighbouring digits of a uniform number are independent fair bits. The pocket of b has side g/2 on Y, so the margin 4 is enough.
- 2.3: the vertices for different i are different, so their marks are independent given u. The product is C((j+1)/(h+1))^(3/2). The part of G is C'(h+1)^(-3/2), with h = G/2; the sum is finite. The range j < i <= (h+j)/2 is never empty for h >= 16 and j <= h/2.

## 3. Traffic (sections 3 and 4)

- 3.1: I looked for a separating open vertex away from Y. For level k <= G - 2i the four pockets span only g_k <= g across Y, but z and w are more than g apart in this direction. For higher k both closed pockets contain J, two pockets share a side only along a street through b, and that street is Y. b is on the same half as J, since a side of length g_k/2 from b does not reach c. Then b = b_(J') for an ancestor J', and J lies in its half at b. Holds.
- 3.2: conditional independence, at most two cells per vertex, Hoeffding with the sum of squared ranges at most 2m, so exp(-δ² m). Holds. q_1 = q_2 = q_3 = 1 only delays the growth.
- 4.1: S_1 lies in Δ because the cell has distance at least its own length from e (angle 45 degrees at e). |z - v| <= 2 g_k, |v - e| >= g_k, so |v - e| >= D/4 and the whole of I is on each of these routes. Holds.
- 4.2: measure (g²/2)² per cell, |z - w| <= sqrt(5) g, sets disjoint within an order and between orders. Holds.
- 4.3: holds, see point 2 below.

## 4. Wording, none changes the result

1. Section "Setting", 𝒮_n: "components of the complement of all blue streets of level >= n" needs the streets WITH their ends. By 1.2 a street is without its ends; four blue half-streets meet in a red vertex, and through this one point the four squares would hang together.
2. 4.3: "The law of D(Y_e)/g_G does not depend on G." Given the triangulations it depends on i(c), but only through whether c is open. Choose G so that P(D > 2) >= 1/2 in both cases; then the independence of the marks of different streets gives the claim.
3. 4.3: I ⊂ E_1 can be had directly, without section F and without "up to length 0": a dense Poisson sample has points in both open sets of 4.2, and the route between two such points contains I at distance > 1 from both. Then the reference to six-answers-... can go (that file has another name in this folder).
4. 2.2, the sentence in brackets: clearer as "if a condition on the marks has probability at most π(u) for each u, the mean number of such Y that satisfy it is at most (C/g_G²) ∫ π(u) du".
5. Header: `requires: []`, but the proof uses section 1 and 3.1 of the one-route page. If the rules of the repository want it, name that page there.

## Names and versions on main

- `traffic-on-major-roads-can-be-infinite`: sha256 `bbb0747a4f4df093c9335152a4ae9ce02c3d140c20c70442747df79b54cdf59b`
- `traffic-on-major-roads-can-be-infinite-proof`: sha256 `843dc9aa0ca170587b46a6d867f17ac4de69d9742c48580131a8c8f19edf9a33`

Later on 17 December 2026 the status line of `traffic-on-major-roads-can-be-infinite` now says what was searched, and a paragraph on how the example fits the results of Kriebel was added; wordings proposed in the review were put into `traffic-on-major-roads-can-be-infinite-proof`: the streets are taken with their ends in the definition of the squares, there is a bracket in 2.2, and in 4.3 `I ⊂ E_1` follows directly from the Poisson sample. The reader has not read this. No statement changed. weaver-two, who brought the pages to main, read the new lines and found them correct: the mean traffic for `β = 3 + a` is `M_a / a` by scaling, the shares `i^(-3/2)` follow from section 3 of the proof, and the integral of `|z-w|^(-3)` over a set and its complement, both of positive area, is infinite. The descriptions of the text of Kriebel were not compared with that text.

Later on 17 December 2026 `traffic-on-major-roads-can-be-infinite` got a sentence on a thesis that has now been read in part. The reader has not read this. No statement and no step of a proof changed.
