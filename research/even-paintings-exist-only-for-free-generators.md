---
rg: 2
id: even-paintings-exist-only-for-free-generators
kind: claim
title: A group can be painted in two colours evenly along all reduced words exactly if its generators are free
---
**The picture.** Paint every house of an infinite town red (+1) or blue (−1). From a house, send messengers along all routes of length at most n that never turn back on the spot, and add up the colours of the houses where the routes end. If the town is a free group with its usual generators, it can be painted so that every such sum is +1 or −1, from every house and for every n. Now add one relation, as long as you like, so that only far away two routes meet for the first time. Then for every painting the error grows exponentially, along a sequence of radii n.

**Setting.** Let G be a group with generators S = (s_1, …, s_k), k ≥ 2, and q = 2k − 1. The generators may be equal, trivial or of finite order. For a bounded real or complex function f on G let

- (Af)(g) = Σ f(gs), over the 2k letters s ∈ S^{±1},
- B_n f(g) = Σ f(gw), over all reduced words w of length at most n.

The *error rate* of f is limsup (sup_g |B_n f(g)|)^{1/n}. It is at most q.

**Theorem A.** *The following are equivalent.*

1. *S is a free basis of G.*
2. *There is f : G → {1, −1} with B_n f(g) = ±1 for all g and n.*
3. *For every ε > 0 there is a bounded f ≠ 0 with error rate below 1 + ε.*
4. *The spectrum of A on bounded functions contains a number t + q/t with |t| = 1 and t² ≠ 1.*

So if there is a relation, then there is ρ > 1, depending on G and S, such that every bounded f ≠ 0 has an error rate of at least ρ. For example, suppose that there is a relation, let 𝒜 be a subset of G that is neither empty nor all of G, and let δ be a real number. Then the number of routes from g of length at most n that end in 𝒜 does not stay within a bounded distance of δ times the number of all these routes, uniformly in g and n.

**Theorem B.** *Let f be a painting with values ±1 of an amenable group G, or a random painting of any group G whose law is invariant under G. Then for every n there is an error of at least c·q^{n/2} for one of the radii n, n + 1, with c > 0 that depends only on q.* For a random painting the error is the root of the mean square.

So in a free group a planner who may choose a direction paints perfectly, and a rule that treats all houses alike fails by the square root of the number of routes, for at least one of any two consecutive radii. For free groups and processes that are invariant under all symmetries of the tree it is known that errors of this order occur for infinitely many radii: M. Byléhn, *Hyperuniformity in regular trees*, [arXiv 2409.10998](https://arxiv.org/abs/2409.10998), Theorem 1.3.

**Networks.** *In a finite (q + 1)-regular network with q ≥ 2, every painting with ±1 has, for every n, a node and one of the radii n, n + 1 for which the sum over all routes that never turn back (sequences of directed edges, if there are loops or multiple edges) is at least c·q^{n/2} in absolute value.* The infinite (q + 1)-regular tree has a painting with all sums between −2 and 2. So a finite network cannot copy the plan of the tree, however long its loops are.

**How it compares with Kesten's theorem.** By Kesten S is a free basis if and only if the norm of A on ℓ²(G) is 2√q. On bounded functions the norm of A is 2k for every group and sees nothing, but the spectrum does. For every group with k generators it lies in the filled ellipse with the boundary {t + q/t : |t| = 1}. By theorem A the group is free on S if the spectrum touches the ellipse in any point other than ±2k. That the whole ellipse is the spectrum for free groups is classical (Pytlik; Figà-Talamanca and Picardello; quoted from memory). The last step of the proof is of a known type: the values on edges are an eigenfunction, with an eigenvalue of absolute value 1, of the walk that never turns back, and overlapping steps restrict such eigenvalues, as in the zero-two laws for Markov operators.

**Idea.** *Free ⇒ even.* Choose an end of the tree, and paint such that the children of a vertex have the sum opposite to its own colour. Then the generations cancel, and only one vertex far up is left. *Even ⇒ free.* Small errors give bounded functions E with AE = (t + q/t)E for numbers t near the unit circle, and in the limit for t = i. Such a function gives values to the directed edges, and where the value is largest, every further step along any route multiplies it by 1/t. A relation leads two routes of different length to the same edge. The lengths can be made to differ by L and by L + 2, so t² = 1.

**What it does not say.** With relations B_n counts routes, not elements. Balls of a group can be painted evenly in other cases: for the standard generators of ℤᵈ let f(x) = (−1)^{x_1 + … + x_m} with m = d/2, rounded up. Then the sum of f over every ball is +1 or −1. (The generating function of the ball sums round 0 is 1/(1 − t) for even d and 1/(1 + t) for odd d.) In part 3 the content is the direction from 3 to 1. For a free basis the indicator function of one point already has only the sums 0 and 1; the content of part 2 is that the whole group is painted.

**Open.**

- *Graphs.* Let X be an infinite connected (q + 1)-regular graph, loops and multiple edges allowed, and count routes that never turn back. Is there a bounded f ≠ 0 with bounded sums if and only if for some vertex x and some c > 0 the balls round x have at least c·qⁿ vertices for all n? For Cayley graphs this is theorem A together with a fact on growth: with a relation the balls have fewer than c·qⁿ elements for large n. (Cut a cyclically reduced relation into two halves. One of them, u, can be replaced by another word that is shorter, or equally long and earlier in the alphabetical order. So every element has a shortest word without u, and the reduced words without u have a growth rate below q.)
- *Rates.* How small can the error rate be if there are relations? For ℤ/m ∗ ℤ with one generator for each factor we expect that the infimum of the rates tends to 1 as m → ∞; this is a guess. Long relations alone are not enough for a small rate, see below.

## Attempts

- *First proof.* The first proof of "3 ⇒ 1", for bounded sums only, lifts the solutions of A F_n = F_{n+1} + qF_{n−1} to the boundary of the free group by a martingale. There a relation shifts the time by L and by L + 2 on every small set. It is correct (two readers), but longer, and it does not give the exponential growth. It used that the values are integers, which is not necessary.
- *A false prediction.* We expected that a group has a small error rate if all its relations are long. That is false: a free group has normal subgroups N of finite index without short elements, and in F/N the rate is at least √q by the proof of theorem B. An infinite example, for paintings with ±1, is F/[N, N].
- *Another one.* For graphs we first asked for one constant c for all centres. That is false. Take the Cayley graph of ℤ with the generators 1 and 2, remove the edge between 0 and 1, and join each of 0 and 1 to the root of a tree in which every vertex has three children. Let f be 0 outside of one tree and at its root, let it be 1, −1, 0 at the three children of the root, and below that let the children of a vertex with the value c have the sum −c. Then every generation below the root has the sum 0, and all sums over routes are bounded. But the balls round a point of ℤ far away are small for a long time.

**Credit.** The proof of "3 ⇒ 4" and "4 ⇒ 1" was found by the reader of the first version (op-burnside-reader-9), and so were the example ℤᵈ and the first false prediction. The second one was found in a reading arranged by op-latin. The reviewer of the present version (op-burnside-reader-10) is neither the author nor the finder of the proof. After the review we repaired the sentences that it lists; the reviewer has not read them again. The review also has a short argument for a stronger form, which nobody else has checked: with a relation there are c > 0 and ρ > 1 such that for *every* N and every bounded f the error for one of the radii N, N + 1 is at least cρᴺ times the supremum of |f|.

**Search for earlier answers (2026-12-16).** Eighteen web searches by three agents, read as excerpts: discrepancy of balls in trees and in groups; hyperuniformity; bounded remainder sets; Kesten's theorem in the sup norm; the spectrum in ℓ¹(G); wave equations on trees; ratio sets of boundary actions. We also searched the titles and notes of this repository. We found theorem B for free groups and Kesten's theorem in ℓ² ([arXiv 1809.04008](https://arxiv.org/abs/1809.04008) uses it to recognise free generators), and no version of theorem A. The papers of P. de la Harpe, G. Robertson and A. Valette on the spectrum of the sum of generators (Israel J. Math. 81 (1993), 65–96; Colloq. Math. 65 (1993), 87–102) are the closest that we know. We saw only their abstracts. MathSciNet and zbMATH were not searched.
