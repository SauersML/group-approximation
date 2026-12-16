---
rg: 2
id: tree-defect-counted-by-rank
kind: claim
title: "In dimension two, if edges are replaced by chains and the damage is measured by a rank instead of a number of 2-cells, then the least damage is b_2^(2) for every group whose cost has the expected value"
distinct_from:
  tree-defect-equals-second-l2-betti-in-dimension-two: that asks for the number of broken 2-cells, with words; this proves the statement for chains and ranks, and so shows what is missing.
  few-broken-2-cells-make-a-group-cheap: that bounds the cost from above by the number of broken 2-cells; this goes in the other direction, from a cheap graph to a small rank.
  broken-2-cells-at-least-second-l2-betti-number: that has the lower bound for words.
---

*Reroutings*, *broken* 2-cells and the *tree defect* `td(P)` are defined in `broken-2-cells-at-least-second-l2-betti-number`.

**Setting.** Let `P = <S | R>` be a finite presentation of an infinite group `G` whose presentation complex is aspherical. Let `C_0, C_1, C_2` be the complex chains of its universal cover, and `d : C_2 -> C_1` the boundary map; it is injective. Take a free probability-measure-preserving action of `G` on `(X, mu)`, and let `C_i(X)` be the bounded measurable fields of `i`-chains over the orbits (exactly: `C_i(X) = A tensor C_i` over `CG`, where `A` is the algebraic crossed product of `L^infinity(X)` with `G`).

A *chain rerouting* is an `A`-linear map `h : C_1(X) -> C_2(X)`. It replaces the edge `e` by the chain `e - d h(e)`, which has the same boundary as `e`. After that the boundary of a 2-cell `r` is `d(r - h d r)`. So call `r` at `x` *broken* if `(1 - h d) r` is not zero at `x`. Let `n(h)` be the measure of the broken 2-cells, and `rank(h)` the von Neumann dimension of the image of `1 - h d` after the coefficients `A` are extended to the von Neumann algebra `M` of the orbit relation (so the image of `M tensor_A C_2(X) -> M tensor_A C_2(X)`).

A rerouting `a` by words with bounded detours gives a chain rerouting: `h(e)` is the only 2-chain with boundary `e` minus the detour of `e`. Every 2-cell that `a` saves is saved by `h`. Long detours can be cut off at a small cost, so the infimum of `n(h)` is at most `td(P)`.

**Theorem.** Let `cost` be the cost of `G`, and `b_n^(2)` its L2-Betti numbers.
1. `b_2^(2) <= rank(h) <= n(h)` for every chain rerouting `h`.
2. The infimum of `rank(h)` over all free actions and all `h` is at most `b_2^(2) + (cost - 1 - b_1^(2))`.

So if `cost = 1 + b_1^(2)`, the infimum of the rank is exactly `b_2^(2)`.

3. *Exact form.* `rank(h) = b_2^(2) + (rank(1 - d h) - 1 - b_1^(2))` for every `h`. The maps `1 - d h` are exactly the `A`-linear maps of `C_1(X)` to itself that keep the boundary. Let the *linear cost* of `G` be the infimum of their ranks. Then the infimum of `rank(h)` is exactly `b_2^(2) + (linear cost - 1 - b_1^(2))`, and `1 + b_1^(2) <= linear cost <= cost`.

**Idea of 2.** Take a graph on the orbits with almost the least number of edges, and send every edge of the Cayley graph along a path in this graph. Then the boundary of each 2-cell becomes a cycle in the cheap graph. A cheap graph has few cycles: their dimension is exactly the excess of its cost, plus `b_2^(2)` for the cycles that L2-homology does not see as independent. So the matrix `1 - h d` factors through a small module.

**What it means.** The question whether `td = b_2^(2)` in dimension two now splits into three steps.
- *Cost.* Is `cost = 1 + b_1^(2)`? This is Gaboriau's question. For the rank its linear form is enough: is the linear cost equal to `1 + b_1^(2)`?
- *From rank to 2-cells.* The matrix `1 - h d` has rank close to `b_2^(2)`. Can one change `h` such that the columns that are not zero have total measure close to `b_2^(2)`? For finite matrices this is choosing a basis among the columns. Here the inverse must again have finite columns. For amenable groups one can do it in large finite pieces; in general the supports are not under control. The least number of 2-cells for chain reroutings has a picture of its own: it is the least density of a random set of 2-cells that meets every infinite 2-cycle, while `b_2^(2)` is the same number for square-summable 2-cycles (`infinite-2-cycles-and-the-linear-tree-defect`). That page also says why this step is not continued here: for all matrices over `CG` at once it would contain an open statement on ranks.
- *From chains to words.* Suppose almost all 2-cells are saved as chains. Can they be saved as words? Compare the case where all 2-cells are saved. With an `h` as above, whose values are bounded, this happens only for free groups, by the theorem of Stallings and Swan that torsion-free groups of cohomological dimension one are free. If `h(e)` may be a finite chain without a common bound, then it says that the orbit relation has cohomological dimension at most one over `C` (in the sense of Sauer and Thom, arXiv:0707.0906, Section 6); if all 2-cells are saved as words, the relation is treeable. So this step contains an approximate form of a measured Stallings-Swan theorem. For Borel graphs of bounded degree and bounded chains such a theorem is due to Ishikura (arXiv:2504.17831, Theorem B).

For groups with enough order (leading edges, `leading-edges-save-2-cells`) all three steps are done at once.

**What is known and what is added.** The dimension count is the usual one for L2-Betti numbers of orbit relations (Gaboriau; Sauer), and the bound `cost >= 1 + b_1^(2)` is Gaboriau's. Li, Loeh, Moraschini, Sauer and Uschold (*The cheap embedding principle*, arXiv:2508.01347) already map the chain complex of a group over the crossed product ring into a complex built from a cheap graph, and back. They prove `b_1^(2) <= medim_1 <= cost - 1` for the measured embedding dimension of an action (Theorems 8.6 and 19.1), and ask if `medim_1 = cost - 1` (Question 19.2). Statement 2 follows from their Theorem 19.1 by a short count with the chain homotopy. Statement 3 was found by the reviewer of this page. We found no earlier source for the statement on 2-cells and ranks, or for the comparison with the tree defect (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `tree-defect-counted-by-rank-proof`.
