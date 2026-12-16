---
rg: 2
id: op-crowd-moves-are-neighbour-swaps-up-to-flow
kind: claim
title: An infinite crowd can do a bounded move by finitely many rounds of swaps between neighbours exactly when the flow of the move consists of small whirls
root: true
---

**In plain words.** An infinite crowd stands on a network, one person at every place. At a signal everybody walks at most `r` steps, and afterwards every place is taken again. Can the crowd do the same in finitely many *rounds*, if in each round only neighbours may swap places? Many pairs may swap at the same time, but nobody takes part in two swaps of one round.

On an infinite line the answer can be no: if everybody goes one step to the right, no number of rounds is enough. In the plane something surprising happens. If one single row moves one step to the right and all others stay, four rounds are enough, with swaps between places that touch at a side or a corner. But if all rows move, it is impossible again.

The answer for every network: count for every edge how many people walk over it in each direction. The difference is the *flow* of the move. Finitely many rounds are enough if and only if the flow is a sum of small whirls, that is, of closed walks of bounded length which do not pile up anywhere. Nothing else matters.

## Definitions

Let `X` be a graph of bounded degree, finite or infinite, connected or not, without loops and multiple edges. `W(X)` is the group of all permutations `g` of the vertices for which the distance from `x` to `g(x)` is bounded. (It is called the *wobbling group* of `X`.) A *round* is an element of `W(X)` that is its own inverse and moves every vertex to a neighbour or not at all. `S(X)` is the subgroup of all products of finitely many rounds. It is normal, and it contains every element of `W(X)` that is its own inverse.

A *flow* gives every directed edge an integer, the opposite edge the opposite integer, such that the integers are bounded and at every vertex as much flows in as out. A flow *consists of small whirls* if there are a number `N` and a family of closed walks of length at most `N`, at most `N` of them through each vertex, such that the flow is the sum of these walks. Let `H(X)` be the group of all flows modulo the flows that consist of small whirls. This is the first uniformly finite homology group `H_1^{uf}(X; Z)` of J. Block and S. Weinberger (*Aperiodic tilings, positive scalar curvature and amenability of spaces*, J. Amer. Math. Soc. 5 (1992) 907–918). The description by flows is Proposition 2.4 of R. Bottinelli and T. Kaiser, arXiv:2001.04857.

For `g ∈ W(X)` let every person `x` walk along a shortest path to `g(x)`. The numbers of people that walk over the edges, one direction minus the other, form a flow. Other shortest paths change it only by small whirls. So `g` has a class `[g] ∈ H(X)`.

## Statement

**Theorem 1.** For every graph `X` of bounded degree the map `g ↦ [g]` is a homomorphism from `W(X)` onto `H(X)`, and its kernel is `S(X)`. So

    W(X) / S(X)  ≅  H_1^{uf}(X; Z).

**Theorem 2.** If `X` is also infinite and connected, `S(X)` is the commutator subgroup of `W(X)`. So the largest abelian quotient of `W(X)` is `H_1^{uf}(X; Z)`.

**Corollary 3 (the number of rounds).** For all `D, r, N` there is a number `n` with the following property. Let `X` be a graph with degrees at most `D`, finite or infinite, and let `g` be a permutation that moves every vertex by at most `r`. If the flow of `g`, for some choice of shortest paths, is a sum of closed walks of length at most `N`, at most `N` of them through each vertex, then `g` is a product of `n` rounds.

The theorems hold in the same way for every metric space of bounded geometry, that is, if every ball of radius `r` has at most `b(r)` points. In Theorem 2 "connected" then means *coarsely connected*: for some `R` any two points can be joined by a finite chain of steps of length at most `R`. (For `{1, 2, 4, 8, …}` Theorem 2 fails.) A round is then an element of order at most 2 in `W(X)`. In Corollary 3 the function `b` takes the place of `D`, the hypothesis is that the cycle `Σ_x (x, g(x))` is the boundary of a 2-chain with coefficients of absolute value at most `N` and simplices of diameter at most `N`, and the conclusion is that `g` is a product of `n` rounds that move the points by at most `n`.

## Example: how one row moves on alone

Take the half plane of all places `(x, y)` with `y ≥ 0`. Let the rows 0, 2, 4, … go one step to the right and the rows 1, 3, 5, … one step to the left. This needs only two rounds: first `(x, 2k)` and `(x, 2k+1)` swap, then `(x+1, 2k)` and `(x, 2k+1)`. Next let the rows 1, 3, 5, … go one step to the right and the rows 2, 4, 6, … one step to the left, again in two rounds. Every row from 1 on is back at its place, and row 0 has moved one step to the right. The debt was passed on from row to row, and there is no last row.

![Two rounds, two more rounds, and only the lowest row has moved](../notes/crowd/onerow.svg)

## What is new and what is known

*Known.*

- *The line.* The flow is one integer. G. Strang conjectured that every permutation of finitely many places in a row with displacement `w` is a product of `2w − 1` rounds. G. Panova proved this, showed that it is sharp, and extended it to cycles and to periodic permutations of the line, up to a power of the shift (*Factorization of banded permutations*, Proc. Amer. Math. Soc. 140 (2012) 3805–3812, arXiv:1007.1760). Her diagrams work for all bounded permutations of the line with flow 0. Independent proofs are due to C. Albert, C.-K. Li, G. Strang and G. Yu (*Permutations as products of parallel transpositions*, SIAM J. Discrete Math., 2011) and to M. F. Ezerman and M. D. Samson (arXiv:1007.3467). See also N. M. Suchkov and Yu. S. Tarasov, Sib. Elektron. Mat. Izv. 11 (2014) 345–353, on generators for the bounded permutations of `N` and `Z`.
- *With extra room.* `W(X)` is the topological full group of the coarse groupoid `G(X)` (V. Alekseev and M. Finn-Sell, arXiv:1912.10767, Proposition 8.8). For the amplified groupoid, in which every place is replaced by infinitely many copies, X. Li proved a stable version of Matui's AH conjecture for all ample groupoids (*Ample groupoids, topological full groups, algebraic K-theory spectra and infinite loop spaces*, Forum Math. Pi (2025), arXiv:2209.08087, Theorem 6.12 and Remark 6.15). C. Bönicke, C. Dell'Aiera, J. Gabe and R. Willett identified the homology of `G(X)` with uniformly finite homology (*Dynamic asymptotic dimension and Matui's HK conjecture*, Proc. London Math. Soc. 126 (2023), arXiv:2104.05885, Theorem G). Together this describes the abelianization of the group of all bounded moves that may use extra copies of `X`.
- *Almost finite groupoids.* H. Matui proved for every almost finite principal étale groupoid (second countable, with compact totally disconnected unit space) that the index map is onto `H_1` and that its kernel is generated by the elements of finite order (*Homology and topological full groups of étale groupoids on totally disconnected spaces*, Proc. London Math. Soc. 104 (2012), arXiv:0909.1624, Theorems 7.5 and 7.13, Corollary 7.16). Minimality is not assumed. Free actions of `Z^d` are almost finite (Lemma 6.3). Theorem 1 for `X = Z^d` can be deduced from this, if one replaces `βZ^d` by a metrizable quotient; the deduction is written out in the [second review](artifacts/op-crowd-moves-are-neighbour-swaps-up-to-flow-second-review.md) of this page.
- *With extra places, on compact spaces.* M. Freedman and M. B. Hastings sketch a proof that a local permutation of sites whose flux is 0 in `H_1(X; Z)` is, after adding sites, a composition of local transpositions of bounded depth (*Classification of quantum cellular automata*, Comm. Math. Phys. 376 (2020) 1171–1222, arXiv:1902.10285, Lemma 2.11).
- *Without extra room and beyond almost finite groupoids* Li needs that the groupoid is minimal and has comparison, and that its unit space has no isolated points. A coarse groupoid of an infinite space is not minimal, and all points of `X` are isolated.
- *Quantum versions.* For quantum cellular automata modulo circuits, with extra degrees of freedom allowed, see M. Ludewig, arXiv:2603.10501, and M. Ji and B. Yang, arXiv:2602.16572.

*New, as far as we know.* Theorem 1 holds for every graph of bounded degree and every space of bounded geometry, amenable or not, without extra room and without any other condition, with an elementary proof; and the number of rounds is uniform (Corollary 3). In the language of groupoids: V. Nekrashevych wrote that it would be interesting to understand when the kernel `K(G)` of the index map is equal to the subgroup `S(G)` generated by the obvious involutions (quoted by Li before his Corollary 6.17; Nekrashevych's paper, *Simple groups of dynamical origin*, Ergodic Theory Dynam. Systems 39 (2019) 707–732, assumes that the unit space is a Cantor set, and by Matui the equality holds for almost finite groupoids). Theorem 1 says that this is so for every coarse groupoid `G(X)`, and Theorem 2 that both are the commutator subgroup if `X` is infinite and coarsely connected.

## Who can use it

- *Group theory.* For an infinite finitely generated group `Γ`, the wobbling group `W(Γ)` is equal to its commutator subgroup if and only if `H_1^{uf}(Γ; Z) = 0`. This property does not depend on the generators, and it is invariant under quasi-isometry. Bottinelli and Kaiser characterise it (Theorem 6.10 of their paper); see op-crowds-on-lines-planes-trees-and-products.
- *Large-scale geometry.* The abelian group `H_1^{uf}(X; Z)` gets a direct meaning: it classifies the bounded moves of a crowd up to finitely many rounds of swaps.
- *Circuits.* A bounded permutation of the sites of a lattice can be done by a circuit of swaps of finite depth, without any auxiliary site, if and only if its flow consists of small whirls.

## Open questions

1. *Effective bounds.* Corollary 3 is proved by contradiction. How does `n` depend on `D`, `r` and `N`? For the line the answer is Panova's. For trees `M²` rounds are enough, with `M = 1 + D + … + D^{2r}`, and `n ≥ N − 1` if `D ≥ 2`, `r ≥ 1` and `N ≥ 3`. Both were proved by the second reader of this page, see the [second review](artifacts/op-crowd-moves-are-neighbour-swaps-up-to-flow-second-review.md).
2. *Normal subgroups.* Which normal subgroups does `S(X)` have? (The elements that move only few points, in different senses of "few", form such subgroups.)
3. *Continuous versions.* The proof chooses walkers by Hall's theorem, which has no continuous version in general. For which groupoids that are neither almost finite nor coarse is `S(G) = K(G)`?

## Priority

Searched on 2026-12-16 on the web and arXiv: wobbling groups (abelianization, homology), bounded permutations as products of swaps, Matui's AH conjecture without minimality, homology of coarse groupoids, quantum cellular automata and coarse homology, factorization of banded permutations. The statements quoted above from Li's paper were read in the paper itself. The second reader searched independently. We found no earlier statement of Theorems 1 and 2 in this generality; for `Z^d`, Theorem 1 can be deduced from Matui's theorem. MathSciNet was not checked.
