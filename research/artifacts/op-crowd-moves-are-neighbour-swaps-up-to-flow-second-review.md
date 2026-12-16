VERDICT: correct
REVIEWER: crowd-ref-2
PROVER: op-fluids

Attacks on the statement of *op-crowd-moves-are-neighbour-swaps-up-to-flow* (page A), and a check of its sources. This is not the line-by-line review of the proof.

sha256 of the files as reviewed (third version):

- claim: `496bba9e5f2546a8723f37f7a04472aa9ea00f9c6fe512b26a8634581cc5d175`
- proof: `8c29ac416c1ea1c50aa6941eb0d31d9045c95b7236cd443a2ecd9618dcaeb65a`

Read before: first version, claim `6310e2ef0350ec1df46eeeccd8b25d3fc7da55c334fa9e5e0b5d52a2a387b93b`, proof `c5174af4d630806e1ad0175955e366deb8c689588bae6c345598e74ddab5d61e`; second version, claim `f3b431b57ab4085afc1f6f308e20312fcc00b274cce680b4975b5a816614aa44`, proof `c5174af4d630806e1ad0175955e366deb8c689588bae6c345598e74ddab5d61e`.

**Result.** We found no counterexample to Theorem 1, Theorem 2 or Corollary 3 for graphs of bounded degree. Theorem 1 is confirmed in two ways that do not use the proof on page A: for trees by a short argument below, and for `Z^d` by a deduction from a theorem of Matui. In the first version the sentence that extends the theorems to metric spaces was false for Theorem 2, and the account of what is known left out two earlier results that are close: Matui (2012) and Freedman and Hastings (2020). Both are repaired.

## Attacks on Theorem 1 and Corollary 3

**Long cycles.** Here Corollary 3 claims a number of rounds that does not grow with the length. For flow 0 this is right: the hook diagram of Panova, used on the periodic lift, gives `2w − 1` rounds. We ran it on random permutations with displacement at most `w` and flow 0:

| displacement `w` | lengths tested | rounds needed by the method |
|---|---|---|
| 1 | 4, 11, 101, 1003 | 1 |
| 2 | 8, 21, 202, 2003 | 3 |
| 3 | 12, 31, 303, 3003 | 5 |
| 5 | 20, 51, 505, 5003 | 9 |

So there is no growth, and the values agree with the known result.

**The bound `N` on the walks is needed.** The rotation of a cycle of length `L` by one step is a single closed walk of length `L`. It needs at least `L − 1` rounds. Proof: follow the people on the lifted line during `k` rounds. Each round has total displacement 0, so the lifted displacements `δ_x` have the sum 0. They are all congruent to 1 modulo `L`, and they cannot all be positive, so some `δ_x ≤ 1 − L`. Each round moves a person by at most 1, so `k ≥ L − 1`. A complete search for `L = 4, …, 8` gives exactly `L − 1`. So the number in Corollary 3 satisfies `n(D, r, N) ≥ N − 1` for `D ≥ 2`, `r ≥ 1`, `N ≥ 3`.

**Trees, uniformly, without page A.** *Let `T` be a finite or infinite tree with degrees at most `D`, and let `g` move every vertex by at most `r` and have flow 0. Then `g` is a product of at most `M²` rounds, with `M = 1 + D + … + D^{2r}`.*

Proof. Choose a root and let `R = 2r + 1`. Cut the edges between the levels `kR − 1` and `kR`, for all `k ≥ 1`. For a vertex `u` at level `kR − r` let `F(u)` be the set of all vertices below `u`, with `u`, on the levels `kR − r` to `kR + r`. These sets are finite, connected and disjoint. A shortest path with at most `r` edges that crosses a cut edge at level `kR` stays in one set `F(u)`. For each cut edge `e` in `F(u)` as many people of `F(u)` cross `e` downwards as upwards. So for each piece `C` of the cut tree the number of `x ∈ F(u)` in `C` is equal to the number of `y ∈ F(u)` with `g(y)` in `C`. Hence there is a permutation `h` of each `F(u)` such that `g(h(x))` lies in the same piece as `x`. So `gh` keeps every piece, and `g = (gh)h^{−1}`. The pieces and the sets `F(u)` are connected and have at most `M` vertices. A permutation of a connected graph with `M` vertices is a product of at most `M(M − 1)/2` swaps of neighbours: bring the right person to a leaf of a spanning tree, remove the leaf, and repeat. The pieces are disjoint, so they can all work at the same time. ∎

A program carried this out on random trees with 200, 2000 and 12000 vertices, for `(D, r) = (3,1), (3,2), (4,2), (3,3)`. The numbers of people always matched, and the largest piece stayed below `M`.

This proves Theorem 1 for trees and Corollary 3 for trees with an explicit number. It covers dead ends (leaves), rays, trees with any number of ends, and finite trees, where every flow is 0. It also partly answers Open question 1.

**`Z^d`, without page A.** See "Matui" below.

**Small graphs, exact numbers.** For random permutations with displacement at most 2 and flow 0 we computed the exact number of rounds up to 4 (60 samples for each graph):

| graph | places | largest number of rounds |
|---|---|---|
| cycles | 6 to 13 | 3 |
| ladders `2 × k` | 6 to 12 | 4 |
| Petersen graph (girth 5) | 10 | 4 |
| comb trees | 6 to 14 | at least 5, in a few samples of each size |
| cubic trees | 7 to 14 | at least 5, in a few samples |
| Heawood graph (girth 6) | 14 | 4 samples not done with 4 rounds in a random search |

No growth with the size is visible. The samples are small and say nothing about large expanders. For these, Corollary 3 rests on the proof on page A alone.

**One place that many people pass.** In a star with `D` leaves a cyclic move of all leaves needs `D + 1` swaps with the centre, one in each round. So `n` must depend on `D`, as it does in Corollary 3.

**Disconnected graphs.** For a union of cycles of growing length the group `H` is not 0, and the rotation of all cycles by one step is not in `S(X)`, in agreement with the lower bound above. For infinitely many separate edges `W(X) = S(X) = (Z/2)^N` is abelian and not 0, so "connected" is needed in Theorem 2. For a finite connected graph with at least two vertices `W(X) = S(X)` is the symmetric group and the commutator subgroup is the alternating group, so "infinite" is needed too. The page assumes both.

**The formulas that carry the proof.** The first return formula `h'_A = h_A w` of step 2.2 was tested on 4000 random permutations with random stations and random swaps on separate segments, with all four cases present. It never failed. We also read Sections 0 to 6 once as a whole and found no gap; the line-by-line check is left to the other reader.

**The example.** Four rounds move one row alone: checked by hand and by program, with swaps between places that touch at a side or a corner, as the page says.

## Metric spaces: the extension of Theorem 2

The first version said: "The theorems hold in the same way for every metric space of bounded geometry". Theorem 2 assumes "infinite and connected", and for a metric space this has no fixed meaning. If it means that all distances are finite, the statement is false. Let `X = {1, 2, 4, 8, …}` with the usual distance. Each ball of radius `r` has a bounded number of points. A permutation with bounded displacement moves only finitely many points, because the gaps grow. So `W(X)` is the group of all permutations with finite support, and it is equal to `S(X)`. Its commutator subgroup is the group of even permutations, which has index 2. Theorem 2 needs "coarsely connected", and the second version says so. Theorem 1 and Corollary 3 are not affected.

**The new Section 7 of the proof** (third version) writes out both statements for spaces. We checked it.

- *Theorem 2.* Let `r' = max(r, R)`. The graph `X'` that joins points at distance at most `r'` is connected because the steps have length at most `R`. It has bounded degree by bounded geometry, and it is infinite. A permutation that moves by at most `k` edges of `X'` moves by at most `k·r'` in `X`, so `W(X') ⊆ W(X)`. The involution `σ` moves points by at most `r ≤ r'`, so it is a round of `X'`. Section 5 then puts it into the commutator subgroup of `W(X')`. This is right.
- *Corollary 3.* The disjoint union of the `X_n` has at most `b(ρ)` points in each ball of radius `ρ`. The chains `c_n` together form a chain of `C_2`, because all have the same bounds. By Theorem 1 the union of the `g_n` is a product of `k` involutions with displacement at most `k'`. They keep every `X_n`, because different parts have infinite distance. For `n ≥ max(k, k')` one fills up with the identity and has a contradiction. This is right.

**The bound on the coefficients.** The hypothesis of Corollary 3 for spaces is `|c| ≤ N`. A bound from above alone would be enough, with another number `n`. For let `c_g = ∂c` with `c ≤ N`, and let `p` be a point. Count for each `(x, y)` with `x ≠ y` how often `p` is one of the two points. This gives

    Σ_{x, z ≠ p} c(x, p, z) + Σ_{y ≠ p} c(p, y, p) = 1 if g(p) ≠ p, and 0 if g(p) = p.

The number of terms that are not 0 is bounded by the function `b`, and each is at most `N`. So each is also bounded from below. The coefficient of `(p, p)` in `∂c` is `Σ_{x ≠ p} c(x, p, p) + Σ_{z ≠ p} c(p, p, z) + c(p, p, p) − Σ_{y ≠ p} c(p, y, p)`, and it is 0 or 1. This bounds the other coefficients from below. A program confirmed both formulas on random chains.

**The new sentence in step 1.2** is right too. A window of consecutive points that contains no whole block has at most `(2m − 2) + (2m − 2)` points. This is less than `4m`.

## Sources

**Panova.** Read completely. Theorem 1 and Corollary 2: a permutation of `{1, …, n}` with bandwidth `w` is a product of at most `2w − 1` permutations of bandwidth 1, and this is sharp. Strang had conjectured this number; he did not only ask. Theorem 3: for cyclically banded permutations and for periodic permutations of `Z` the same number of rounds is enough up to a power of the shift, at most the `w`-th. The case of an arbitrary bounded permutation of `Z` with flow 0 is not printed there as a theorem (the abstract says "infinite"), but her diagram proves it without change. The paper names two independent proofs, and the second version names them too.

**Li.** Read: introduction, Theorem 6.12, Corollary 6.14, Remark 6.15, Corollary 6.17. The quotations are right. Theorem 6.12 holds for all ample groupoids with `F(R × G)` in place of `F(G)`; Remark 6.15 calls this the stable version of the AH conjecture; Corollary 6.14 needs minimality, comparison and no isolated points. The words of Nekrashevych stand directly before Corollary 6.17.

**Nekrashevych** (*Simple groups of dynamical origin*, arXiv:1511.08241). `S(G) = S_2(G)` is generated by the elements `F ∪ F^{−1} ∪ (rest of the unit space)` for compact open bisections `F` with disjoint source and range. For the coarse groupoid this is exactly the group generated by the bounded involutions. In one direction, let `σ` be a bounded involution and let `U` contain one point of each swapped pair. The closure of `{(σx, x) : x ∈ U}` is a compact open bisection, and the closures of `U` and `σU` in `βX` are disjoint. In the other direction, each generator restricts to a bounded involution of `X`. The index map sends `g` to the class of the graph of `g`. Under Theorem G of Bönicke, Dell'Aiera, Gabe and Willett this is `[c_g]`, up to the choice of direction. So "Theorem 1 says that `S(G) = K(G)` for every coarse groupoid" is right. One limit: Nekrashevych assumes throughout that the unit space is a Cantor set, and `βX` is not one. The definitions carry over, as in Li's paper.

**Coarse groupoids are not minimal, and the points of `X` are isolated.** Right. `X` is open in `βX`, and `βX ∖ X` is closed, invariant and not empty if `X` is infinite. That `W(X)` is the full group of `G(X)` is Proposition 8.8 of V. Alekseev and M. Finn-Sell, arXiv:1912.10767.

**Bönicke, Dell'Aiera, Gabe and Willett.** Theorem G (Theorem 5.2 in the text) is quoted correctly. It uses integer coefficients and the chains that page A uses.

**Block and Weinberger.** We did not have the paper itself. The definition on page A agrees with the one that Bönicke et al. and Whyte quote from it. That `H_1^{uf}` of a graph is the group of flows modulo sums of circuits of bounded length is Proposition 2.4 of R. Bottinelli and T. Kaiser, arXiv:2001.04857, with the same proof as in "Translation for graphs". The second version cites it.

**Matui: missing in the first version, and important.** *Homology and topological full groups of étale groupoids on totally disconnected spaces*, Proc. London Math. Soc. 104 (2012), arXiv:0909.1624. Let `G` be second countable, étale and principal with compact, totally disconnected unit space, and almost finite. Then the index map is onto `H_1(G)` (Theorem 7.5), and its kernel is generated by the elements of finite order; four of them are enough (Theorem 7.13, Corollary 7.16). Minimality is not assumed, and isolated points are not excluded; we looked through the proofs of 7.10 to 7.13 for this. Free actions of `Z^d` on compact, metrizable, totally disconnected spaces are almost finite (Lemma 6.3, where Matui points out that minimality is not needed). Nekrashevych says in his introduction and in Section 7 that by these results `S(G) = K(G)` for almost finite groupoids.

*This gives Theorem 1 for `X = Z^d`* (our deduction; we did not find it in print). Let `g ∈ W(Z^d)`, and if `[c_g] = 0`, let `b` be a bounded 2-chain with `∂b = c_g`. Take a countable, translation-invariant algebra `𝒜` of subsets of `Z^d` that contains the points, the sets `{x : g(x) − x = v}`, the level sets of `x ↦ b(x, x+v, x+w)`, and for every `v ≠ 0` the sets of a partition into three parts, none of which meets its translate by `v`. Its Stone space `Ω` is compact, metrizable and totally disconnected, contains `Z^d` as a dense open orbit, and `Z^d` acts freely on it. So the groupoid is almost finite. `g` and `b` extend to it, and the index of `g` is 0. By Theorem 7.13 `g` is a product of four elements of finite order in `W(Z^d)`. Their cycles have bounded length, so by step 0.1 of page A `g ∈ S(Z^d)`. In the same way Theorem 7.5 shows that the map is onto. With the exact tilings of T. Downarowicz, D. Huczek and G. Zhang (*Tilings of amenable groups*, arXiv:1502.02413, Theorem 4.3) in place of Lemma 6.3 the argument should work for every finitely generated amenable group.

So "no extra room is needed" is not new for `Z^d`. New are, as far as we know, all other spaces, among them all non-amenable ones, for which no almost finite groupoid is available; Theorem 2 in this generality; the uniform Corollary 3; and the elementary proof.

**Freedman and Hastings: missing in the first version.** *Classification of quantum cellular automata*, Comm. Math. Phys. 376 (2020) 1171–1222, arXiv:1902.10285. Lemma 2.11: a local permutation of sites on a graph in a compact manifold (or finite complex) `X` whose flux is 0 in `H_1(X; Z)` is, after adding sites, a composition of local transpositions of bounded depth. The proof is a sketch of a swindle. This is the statement of Theorem 1 in another setting (compact spaces with ordinary homology) and with extra places. It is the closest precursor that we found.

**Other earlier work that we looked at.**

- D. Gross, V. Nesme, H. Vogts and R. F. Werner, *Index theory of one dimensional quantum walks and cellular automata*, arXiv:0910.3675, Theorem 3 (5): a walk on the line has index 0 if and only if it is locally implementable, and then it is a product of two partitioned unitaries. A bounded permutation of `Z` is a walk and its index is its flow, but the factors are unitary and need not be permutations. No homology in higher dimensions.
- J. Haah, *Clifford quantum cellular automata*, arXiv:1907.02075, Theorem A.1: on a compact surface every automaton is a circuit followed by a shift, without ancillas and with depth independent of the size. This is not about permutations and does not say when a shift is a circuit.
- M. Ji and B. Yang, arXiv:2602.16572, and M. Ludewig, arXiv:2603.10501: automata modulo circuits after stabilization as a coarse homology theory. The page describes them correctly.
- K. Whyte, *Amenability, bilipschitz equivalence, and the von Neumann conjecture*, arXiv:math/9704202: a coarse equivalence is close to a bijection if and only if it respects the fundamental classes in `H_0^{uf}`. This is about degree 0 and the existence of bijections, also with Hall's theorem. It has nothing on the group of bounded bijections modulo swaps.
- M. Laczkovich's work on bounded distance between discrete sets also answers a question of degree 0, when a bijection exists. We know it only from papers that cite it.
- K. Juschenko and M. de la Salle, *Invariant means for the wobbling group*, arXiv:1301.4736: means and subgroups with property (T). Nothing on abelian quotients.
- N. M. Suchkov and Yu. S. Tarasov, *On generators of the permutation groups with finite dispersion parameters*, Sib. Elektron. Mat. Izv. 11 (2014) 345–353: by the abstract, such permutation groups of `N` and of `Z` are generated by the permutations with parameter 1. This seems to be Theorem 1 for the ray and the line without a bound on the number of rounds. We read only the abstract. A later paper of Tarasov, seen only in a search result, credits the statement for bounded permutations to N. M. Suchkov and N. G. Suchkova.

We found no earlier statement of Theorem 1 for general graphs or spaces, and none of Theorem 2.

## Weakest point

The number in Corollary 3 has no explicit bound in general, and for large expanders we have no check of the corollary that is independent of the proof on page A.

## Required corrections

None.

All eight corrections to the first version have been made. They were: "coarsely connected" in Theorem 2 for metric spaces, with the function `b` in Corollary 3; the credit for the line; Matui, and Freedman and Hastings, under "Known"; the first sentence of "New" and the remark on Cantor sets; Bottinelli and Kaiser for the description by flows; "circuit of swaps"; Open question 3; the last sentences of "Priority".

## Optional remarks

For infinite, coarsely connected `X` one has `H_0^{uf}(X; Z/2) = 0`; this is the content of step (iii) in the proof of Theorem 2. In the language of groupoids Theorem 2 is therefore the AH conjecture of Matui for `G(X)`, whose first term vanishes. If Theorem 7.2 of Nekrashevych holds for `βX` too, also `A(G) = S(G)`, and all four groups `A`, `S`, `K`, `D` are equal.

## Not done

Block and Weinberger's paper, Laczkovich's papers and the full text of the Russian papers were not read. MathSciNet and zbMATH were not searched. No test was made on large expanders.

## Queries used

- Ceccherini-Silberstein Grigorchuk de la Harpe, title of the paper, arXiv
- uniformly finite homology products of trees Diana Blank, vanishing, non-amenable product
- wobbling group abelianization uniformly finite homology bounded permutations
- Matui AH conjecture non-minimal ample groupoids topological full group index map kernel generated by involutions
- wobbling group W(X) coarse groupoid topological full group commutator subgroup simple alternating bounded displacement permutations metric space
- group of permutations of bounded displacement of a graph, products of matchings of edges, infinite graph, homology obstruction, reversible circuits swap gates finite depth
- Strang "groups of banded matrices with banded inverses" infinite banded permutation shift index (no result, the search failed)
- Suchkov Tarasov generators permutation groups with finite dispersion parameters (two queries)
- Freedman Hastings "Classification of quantum cellular automata" first homology group shifts circuits permutation of sites
- Block Weinberger "Large scale homology theories and geometry" uniformly finite homology degree one
- abelianization of topological full group of free Z^d action, piecewise translations of Z^d, index map first homology with bounded function coefficients
- homology of topological full groups without minimality ample groupoids homological stability isolated points
- Downarowicz Huczek Zhang "Tilings of amenable groups" exact tilings almost finite groupoid Matui
- locality preserving permutations lattice sites index theory shift swap finite depth circuit GNVW
- Laczkovich "Equidecomposability and discrepancy" bounded displacement bijection discrete sets criterion
- abelianization of wobbling group, commutator subgroup, perfect, uniformly finite homology, coarse groupoid AH conjecture
- Tarasov "On normal closures of involutions in the group of limited permutations" (no result, the search failed)
