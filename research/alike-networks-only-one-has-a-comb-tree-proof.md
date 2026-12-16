---
rg: 2
id: alike-networks-only-one-has-a-comb-tree-proof
kind: route
title: "A comb divides a cubic graph into two halves with one link from each place to the other half; two rings have such a division, random cubic graphs do not"
target: alike-networks-only-one-has-a-comb-tree
requires: []
---

## 1. Two rings

Let `k ≥ 3` and let `π` be a permutation of `Z_k = Z/kZ`. The graph `G(π)` has the vertices `(i,x)` with `i` in `{0,1}` and `x` in `Z_k`. Its edges are the *ring edges* from `(i,x)` to `(i,x+1)` and the *cross edges* from `(0,x)` to `(1,π(x))`. It is simple, connected and 3-regular, with `2k` vertices.

**For suitable `π_k` the graphs `G(π_k)` converge to `T_3`.** Let `π` be uniformly random. Let `l < k/2`. We bound the expected number of cycles of length at most `l`. Such a cycle is not a whole ring, so it contains `2s ≥ 2` cross edges, and between them it runs along the rings, in `s` pieces in each ring. A piece is given by its first vertex and by its length with a sign, so there are at most `k(2l+1)` possibilities for it. So there are at most `(k(2l+1))^(2s)` choices for all pieces in their order. For each choice that can come from a cycle, the cross edges are `2s` given different pairs. All of them are present with probability at most `1/(k(k-1)...(k-2s+1)) ≤ (2/k)^(2s)`, since `2s ≤ l < k/2`. So the expected number is at most `c(l) = Σ_(2s ≤ l) (4l+2)^(2s)`, which does not depend on `k`. By Markov's inequality, with positive probability the number of cycles of length at most `l` is at most `2^(l+1) c(l)` for all `l < k/2` at the same time. Choose `π_k` like this. For each `r`, all but a bounded number of vertices then have a ball of radius `r` without cycles, and this ball is the ball in `T_3`.

**The comb.** Let `T(π)` consist of the ring edges from `(0,x)` to `(0,x+1)` for `x = 0, ..., k-2`, and of all cross edges. This is a path through one ring with one tooth at each vertex. So it is a spanning tree, and for `k -> ∞` these trees converge to `C`.

## 2. Divisions of random cubic graphs

Let `H` be a 3-regular graph with `n` vertices and `V = X ∪ Y` a partition of its vertices. We call a vertex *good* for the partition if exactly one of its three edges leads to the other part, and *bad* otherwise.

**Lemma.** There is an `η > 0` such that with probability tending to 1 a random 3-regular graph with `n` vertices, `n` even, has no partition with at most `ηn` bad vertices.

*Proof.* We use the pairing model: each vertex has three half-edges, and we choose a uniformly random perfect matching of the `3n` half-edges. There are `(3n-1)!!` matchings. The result is a simple graph with probability tending to `e^-2 > 0`, and under this condition it is a uniformly random simple 3-regular graph (B. Bollobás, *A probabilistic proof of an asymptotic formula for the number of labelled regular graphs*, European J. Combin. 1, 1980). So it is enough to prove the lemma for the pairing model.

Let `0 < η < 1/20`. A partition with at most `ηn` bad vertices gives the following data: the set `X`, the set of the bad vertices, and for each vertex the set of those of its half-edges that lead to the other part. For a good vertex this is one of 3 sets, for a bad one, one of at most 8. So the number of possible data is at most

`2^n · 3^n · 8^(ηn) · Σ_(i ≤ ηn) binom(n,i) ≤ exp(n (ln 6 + ε_1(η)))`, where `ε_1(η) -> 0` for `η -> 0`.

Fix the data. Let `αn` be the number of the marked half-edges at `X`, that is, of those that lead to `Y`. It must be equal to the number of the marked half-edges at `Y`. Let `βn` and `γn` be the numbers of the other half-edges at `X` and at `Y`. So `2α + β + γ = 3`. A matching agrees with the data if and only if it matches the marked half-edges at `X` with those at `Y`, and the others at `X` and at `Y` each among themselves. There are `(αn)! (βn-1)!! (γn-1)!!` such matchings, or none if `βn` or `γn` is odd. The number `αn` differs from `|X|` by at most `2ηn`, and also from `|Y|` by at most `2ηn`. So `|X|`, `|Y|` and `αn` differ from `n/2` by at most `4ηn`, and `βn = 3|X| - αn` and `γn` differ from `n` by at most `16ηn`.

By Stirling's formula `ln m! = m ln m - m + O(ln m)` and `ln (m-1)!! = (m/2) ln m - m/2 + O(ln m)`. In the quotient of the number of the matchings that agree with the data and of `(3n-1)!!` the terms with `n ln n` and the linear terms `-m`, `-m/2` cancel, because `α + β/2 + γ/2 = 3/2`. So its logarithm is

`n (α ln α + (β/2) ln β + (γ/2) ln γ - (3/2) ln 3) + O(ln n)`.

The function in the bracket is continuous near `(α,β,γ) = (1/2, 1, 1)`, and there it is `-(1/2) ln 2 - (3/2) ln 3`. So the expected number of the data that occur in the random matching is at most

`exp(n (ln 6 - (1/2) ln 2 - (3/2) ln 3 + ε_2(η)) + O(ln n)) = exp(n ((1/2) ln(2/3) + ε_2(η)) + O(ln n))`,

where `ε_2(η) -> 0` for `η -> 0`. As `ln(2/3) < 0`, this goes to 0 for `n -> ∞` if `η` is small enough. QED

## 3. A comb gives a division

**Let `H_n` be connected 3-regular graphs whose number of vertices goes to infinity, and let `P_n` be spanning trees of `H_n` that converge to `C`. Then `H_n` has partitions with `o(|H_n|)` bad vertices.**

*Proof.* Let `X` be the set of the vertices of degree 3 in `P_n`, and `Y` the set of all other vertices. In `C` a root of degree 3 has exactly two neighbours of degree 3, and otherwise the root has degree 1 and its neighbour has degree 3. This is seen in the ball of radius 2. So all but `o(|H_n|)` vertices `v` are of one of two kinds.

* *`v` has degree 3 in `P_n`, and exactly two of its neighbours in `P_n` have degree 3 there.* All three edges of `H_n` at `v` are in `P_n`. So `v` has two edges to `X` and one to `Y`. It is good.
* *`v` has degree 1 in `P_n`, and its neighbour in `P_n` is in `X`.* Consider another edge of `H_n` at `v`. If it led to a vertex `x` in `X`, it would be in `P_n`, since all three edges at `x` are in `P_n`. But only one edge at `v` is in `P_n`. So the other two edges lead to `Y`, and `v` is good. QED

## 4. Item 1

Let `G_n = G(π_n)` and `T_n = T(π_n)` for `n ≥ 3`, as in section 1. Let `H_n` be a random 3-regular graph with `2n` vertices. With probability tending to 1 it is connected (this is standard, see N. Wormald, *Models of random regular graphs*, 1999), and it has no partition with at most `2ηn` bad vertices, by the lemma. For each `l` the expected number of its cycles of length at most `l` is bounded (Bollobás). So with probability at least 1/2 this number is at most a constant `C(l)` for all `l ≤ l(n)` at the same time, where `l(n)` goes to infinity slowly. So for all large `n` there is a graph `H_n` with all these properties. We fix such a sequence. It converges to `T_3`. (For the finitely many other `n` take any connected 3-regular graph.) If spanning trees `P_n` of `H_n` had a subsequence that converges to `C`, then by section 3 the graphs `H_n` in this subsequence would have partitions with `o(n)` bad vertices. This is a contradiction. QED

*The constant in item 1.* The proof in section 3 shows: if the ball of radius 2 around `v` in a spanning tree `P` of a 3-regular graph is a ball of radius 2 in `C`, then `v` is good for the partition given by `P`. So by the lemma, with probability tending to 1 each spanning tree of a random 3-regular graph with `N` vertices has more than `ηN` vertices for which this is not so. QED

## 5. Item 2

Let `G_n` be connected 3-regular graphs that converge to `T_3`, and `N = |G_n|`. The graphs `G(π_n)` of section 1 converge to `T_3` as well, and they have perfect matchings, namely the cross edges. By the theorem of Elek and Lippner the size of a largest matching divided by the number of vertices converges along the sequence `G_1, G(π_3), G_2, G(π_4), ...`. So the limit is 1/2, and `G_n` has a matching `M_n` that misses only `o(N)` vertices.

Delete `M_n` from `G_n`, and one more edge at each vertex that `M_n` misses. What remains has `N - o(N)` edges and all degrees at most 2. So its components are paths and cycles. The number of the paths is `N` minus the number of the edges, so it is `o(N)`. For each `R` only `o(N)` cycles of `G_n` have length at most `R`, since `G_n` converges to `T_3`; and at most `N/R` disjoint cycles are longer. So there are `o(N)` cycles. Delete one edge from each. We get `o(N)` disjoint paths that together contain all vertices. Add `o(N)` edges of `G_n` to get a spanning tree. For each `r`, all but `o(N)` vertices have distance greater than `r` in this tree from all ends of the paths and from all added edges. So the trees converge to the infinite path. QED

## 6. Item 3

We use local-global convergence in the sense of Hatami, Lovász and Szegedy: `G_n` converges in this sense if for all `q` and `r` the sets of the distributions of coloured `r`-balls, taken over all colourings of the vertices of `G_n` with `q` colours, converge in the Hausdorff metric. Their Corollary 10.6 says that for hyperfinite sequences with `|G_n| -> ∞` this is equivalent to local convergence, and by a theorem of O. Schramm (*Hyperfinite graph limits*, Electron. Res. Announc. Math. Sci. 15, 2008) a convergent sequence is hyperfinite if its limit is. The corollary needs no condition on atoms and compares only distributions, so the graphs may have different sizes.

Let `G_n`, `H_n`, `T_n` be as in item 3, with degrees at most `d`. The sequence `G_1, H_1, G_2, H_2, ...` converges locally and is hyperfinite. So it converges in the local-global sense.

*Subgraphs as colourings.* A colouring of the vertices with finitely many colours can describe a set of edges: first colour the vertices with at most `d² + 1` colours such that any two different vertices at distance at most 2 have different colours, then add to the colour of each vertex the list of the colours of those neighbours to which it is joined by an edge of the set. The set of edges is determined by this colouring, by a rule that looks at balls of radius 1. For `T_n` in `G_n` choose such a colouring. By the local-global convergence, `H_n` has colourings with the same finite set of colours such that for each `r` the distributions of the coloured `r`-balls in `G_n` and in `H_n` have distance `o(1)`. (For each fixed `r` this is the definition. A colouring that is good for one radius is good for all smaller ones, so let `r` grow slowly with `n`.) Let `F_n` be the set of the edges `vw` of `H_n` for which the colour of `v` lists the colour of `w` and the other way round. Then for each `r` the distributions of the `r`-balls in the pairs `(H_n, F_n)` and `(G_n, T_n)` have distance `o(1)`.

*From `F_n` to a spanning tree.* Let `N = |H_n|`. The mean degree of `T_n` is `2 - 2/|G_n|`. So `F_n` has `N + o(N)` edges. The component of a random vertex in `T_n` is all of `T_n`, and its size goes to infinity. So for each `R` only `o(N)` vertices are in components of `F_n` with at most `R` vertices, and `F_n` has at most `o(N) + N/R` components. As `R` is arbitrary, it has `o(N)` components. The least number of edges that one has to delete from `F_n` to destroy all cycles is (edges) - `N` + (components), which is `o(N)`. Delete them. The rest is a spanning forest of `H_n` with `o(N)` components. As `H_n` is connected, we can add `o(N)` edges of `H_n` and get a spanning tree `P_n`. We have changed `o(N)` edges, and the degrees are bounded, so for each `r` only `o(N)` balls of radius `r` have changed. So for each `r` the distributions of the `r`-balls in `(H_n, P_n)` and `(G_n, T_n)` have distance `o(1)`. QED

If `G` is an infinite Cayley graph of an amenable group, then sequences that converge to `G` are hyperfinite; this is well known; it follows from the theorem of D. Ornstein and B. Weiss (*Entropy and isomorphism theorems for actions of amenable groups*, J. Analyse Math. 48, 1987) and the theorem of Schramm.

## 7. A check of the count

It is not used in the proof. For even `n` the expected number of partitions without bad vertices in the pairing model is exactly

`binom(n, n/2) · 3^n · (n/2)! · ((n-1)!!)² / (3n-1)!!`.

This is 0.842 for `n = 4`, 0.384 for `n = 8`, 0.077 for `n = 16` and `4.6·10^-6` for `n = 64`. For `n = 4` the reader of the proof counted all 10395 pairings and found the same number. For `n = 8` the mean over 4000 random pairings was 0.399. For large `n` the number is about `2 (2/3)^(n/2)`.
