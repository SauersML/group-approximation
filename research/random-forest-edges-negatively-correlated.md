---
rg: 2
id: random-forest-edges-negatively-correlated
kind: claim
root: true
title: "In a weighted random forest of a finite graph any two edges are negatively correlated"
---
**Statement (Kahn; Grimmett-Winkler; Pemantle).** Give the edges of a finite graph weights `≥ 0` and choose an acyclic set of edges with probability proportional to the product of its weights. Then `P(e and f) ≤ P(e) P(f)` for any two different edges `e, f`.

**Status, checked 17 December 2026: open for two edges without a common endpoint.** The two statements of our own below were proved by an AI agent. Another AI agent has read both proofs and found no error. It did not check the papers quoted, the remarks after "Breaks at" or the search by computer.

## What is known

* **Edges with a common endpoint: true**, for all graphs and weights. Z. Chen, J. Zhan, Q. Wang and H. Tang (Zenodo 22856937, 20 September 2026); later also S. Schubr (Zenodo 24404884) and K. Purbhoo (arXiv:2612.21051). The edges at one vertex even have a real stable generating polynomial.
* **All pairs, with a constant:** `P(e and f) ≤ 1.018781 P(e) P(f)`. I. Kortchemski (Hexagon 2612.02026, 14 December 2026; formalized in Lean by its authors, which we have not rerun). Before: 9/8 (J. Basdekis, announced), 4/3 (J. Leake and A. Li, arXiv:2611.05228), 1.6952 (Purbhoo), 2 (P. Brändén and J. Huh).
* **Special graphs, all weights:** at most 7 vertices (A. Erickson, with a computer; known to us only through Schubr's table), a vertex cover of at most 3, `K_n` with weights `t_i t_j` (Schubr), edges that meet a fully symmetric set of vertices (Chen et al.).
* **Connected subgraphs instead of forests: false.** H. Guo (Hexagon 2611.01368, 29 November 2026): 8 vertices, 17 weighted edges. By its own statement the text is mainly AI-generated and was not checked by a human. The example does not break the statement for forests.

## Notation

`e = 12`, `f = 34`, and `H` is the graph without `e, f`. `F` is the total weight of the forests of `H`; `F_e, F_f, F_ef` are the weights of those that stay forests after adding `e`, `f`, both. Put `Δ(12,34) = F_e F_f - F F_ef`. The statement is `Δ ≥ 0`, and the weights of `e, f` play no role.

## Attempts

1. **On average over the three pairings it is true.** For every graph and all weights `Δ(12,34) + Δ(13,24) + Δ(14,23) ≥ 0`. For symmetric graphs this is in Chen et al., with the same identity; we did not find the general form in the papers above.
   *Proof.* Let `f_S` be the weight of the forests with the vertices of `S ⊂ {1,2,3,4}` in different trees. By the theorem on common endpoints, for an extra vertex joined to 1, 2, 3, 4, the polynomial `f(z) = Σ f_S z^S` is real stable. Counting partitions of the four vertices gives `Σ F_ef = Σ_i f_{jkl} - f_1234` over the pairings, so the sum of the three `Δ` is `Q/2` with `Q = Σ_S (-1)^{|S|} f_S f_{S^c}`. Apply `Π_i (∂/∂z_i + ∂/∂w_i)` to `f(z) f(-w)` and put all variables equal to `s`. This keeps stability, so the result `k(s)` has only real zeros. It is even in `s`, has degree 4 with leading coefficient `16 f_1234^2 > 0`, and `k(0) = Q`. Hence `k(s) = 16 f_1234^2 (s^2 - r^2)(s^2 - t^2)` with real `r, t`, and `Q ≥ 0`.
   *Breaks at:* one single pairing. `f` does not determine the weights of all partitions of the four vertices (also in Chen et al.), so other information is needed.

2. **What a smallest counterexample looks like.** Take one with the fewest vertices, then the fewest edges. Then for every edge `g` of `H` the correlation of `g` with `3 ~ 4` in `H/12` and that of `g` with `1 ~ 2` in `H/34` have the same strict sign, where `~` means "in one tree". For edges at 1, 2, 3 or 4 both are positive.
   *Proof.* All four functions are linear in the weight of `g`, and the derivative is the same function for `H/g`. For linear `X, Y, Z` one checks `(XY/Z)' = X'Y'/Z' - (Z^2/Z') (X/Z)' (Y/Z)'`. So `(Δ/F_ef)' = Δ(H/g)/F_ef(H/g) - (F_ef^2/F_ef(H/g)) (F_e/F_ef)' (F_f/F_ef)'`. The two last factors have the signs of the two correlations, for every weight of `g`. `H/g` has fewer vertices, so `Δ(H/g) ≥ 0`; if two of the four ends were identified, this is the theorem on common endpoints. If the signs were not strictly equal, `Δ/F_ef` would not decrease in the weight of `g`, and deleting `g` would give a smaller counterexample. An edge between 1 and 2, or 3 and 4, does not change `Δ` and can be deleted. For `g` at 1 or 2 the correlation with `1 ~ 2` in `H/34` is `≥ 0` by formula (3.5) of Kortchemski, and the same for 3 and 4. (It also follows from the theorem on common endpoints, for `g` and an additional edge between 1 and 2.)
   *Breaks at:* one edge at a time gives no contradiction. The four-cycle 1-3-2-4 has both signs positive on all edges, and at a minimum of `Δ/F_ef^2` the first and second derivatives in one weight are consistent with a negative value.

3. **Search by computer.** Maximising over the weights on 5, 6 and 7 vertices found no violation. *This is no evidence:* Erickson's theorem excludes these sizes, and the search ran into limits of huge weights, where the inequality is nearly an equality anyway.

4. **Does stability alone suffice?** Purbhoo and Kortchemski use a family of stable polynomials; restricted to the four ends, it depends only on the 15 weights of their partitions. Whether all these conditions together force `Δ ≥ 0` for arbitrary weights of the partitions is a finite-dimensional question. We wrote a test but have no result.

## Possible paths

1. **Decide the finite-dimensional question in 4.** If the stability conditions force `Δ ≥ 0`, this is a proof for all graphs. If not, the extremal weights show what a counterexample has to imitate, and the next question is whether graphs can do that.
2. **Induction with a stronger statement.** Kortchemski proves the inequalities for three and four vertices by raising the weights at one vertex one after the other. The same derivative formula is used in 2, but there the last term can have the wrong sign. Needed is a stronger inequality than `Δ ≥ 0` that survives this step, or an argument that changes two edges at once. *First step.* Look for a quantity `E ≥ 0` for which `Δ ≥ E` keeps its sign in the derivative formula of 2 when the weight of an edge at 1, 2, 3 or 4 is raised. `E` has to be 0 whenever one vertex separates 1, 2 from 3, 4, since then `Δ = 0`. So a multiple of the excess for three vertices in Kortchemski's paper is not enough: in the star with the leaves 1, 2, 3, 4 it is positive. *What would kill it:* graphs with `Δ = 0`, or with `Δ` very small, on which every such `E` is too large.
3. **A counterexample with at least 8 vertices**, all of whose edges satisfy the sign condition in 2. It is a necessary condition for a smallest counterexample and cuts down the graphs to look at. Limits of huge weights should be left out. *First step.* For graphs with 8 vertices look for weights that satisfy the sign condition on all edges, and look for `Δ < 0` only there. *What would kill it:* the condition may hold for suitable weights on most graphs, as it does on the four-cycle; then it cuts down nothing.

We have stopped here. Kortchemski's paper reports a large search for the full statement since October 2026 (721 recorded claims), so look there first.
