---
rg: 2
id: flow-approximation-exact-criterion
kind: claim
title: Edge bounds p/2 suffice to reach every real vertex target modulo 1 exactly when p dominates a fractional spanning tree
---
**Setting.** G is a finite connected loopless graph with a reference orientation, n ≥ 2 vertices and m edges. For h ∈ R^E let ∂h(v) be the outflow of h at v. A *target* is a map β: V → R whose values add up to an integer. For p ∈ R^E with p ≥ 0, say that *p reaches β* if there is h with |h_e| ≤ p_e/2 for every edge and ∂h ≡ β modulo 1 at every vertex. For a partition P of V, |P| is the number of parts and E(P) the set of edges between different parts.

**Theorem.** The following are equivalent.
1. p reaches every target.
2. p(E(P)) ≥ |P| − 1 for every partition P of V.

By the theorem of Nash-Williams and Tutte in its fractional form, 2 says that p dominates a fractional spanning tree: there is a probability distribution on the spanning trees in which every edge e has probability at most p_e.

**Consequence.** Let τ be the least value of |E(P)|/(|P| − 1) over partitions with at least two parts. The smallest δ such that every target can be reached with |h_e| ≤ δ on all edges is exactly 1/(2τ). In geometric words, the zonotope spanned by the edge vectors of a graph has covering radius 1/τ with respect to the lattice of integer vectors with sum 0.

**What blocks the approximation method for flows.** Let G be bridgeless, so τ > 1. For real r ≥ 2, G has a circular r-flow exactly when the single target deg/2 can be reached with |h_e| ≤ 1/2 − 1/r on all edges. An argument that reaches all targets with a bound δ therefore gives a circular flow with r = 2/(1 − 2δ), and by the theorem never less than r = 2τ/(τ − 1). This is the bound of Jafari and Naserasr, so arguments that reach all real targets cannot improve it for any bridgeless graph. For a cubic graph τ ≤ 3n/(2(n − 1)), and the bound is at least 6 − 12/(n + 2). So arguments of this kind stop at 6 in the limit, while Tutte's conjecture asks for 5. For a 5-regular graph τ ≤ 5n/(2(n − 1)), and the bound is at least 10n/(3n + 2), which tends to 10/3, while the 3-flow conjecture asks for 3.

**What is left open.** Tutte's 5-flow conjecture says that in a bridgeless graph the target deg/2 can always be reached within 3/10. In every cubic graph with more than ten vertices some other target cannot, for example the one with value −1/n at every vertex. For the Petersen graph and for K_4 the target deg/2 is itself a worst one: both have a circular flow number equal to 2τ/(τ − 1), namely 5 and 4 (noted by Jafari, v3, Section 4.3). So a proof has to use fewer than all real targets, for instance deg/2 alone or a finite set. The theorem says nothing against that. The conjecture that 3-edge-connected graphs are Z_5-connected concerns finitely many targets, and for them the necessary edge count is smaller and always holds.

**Credit** (search of 2026-12-16: arXiv, Zenodo, the web, and the text of the papers named here). That 2 implies 1 is due to Jafari (arXiv 2610.07034v3, Proposition 2.3, for integer matrices; v4, Lemma 26) and Naserasr (arXiv 2611.08862v1, Theorem 10 and Corollary 13), after Alon, Bucić and Davies (arXiv 2609.36220). That 1 implies 2 is the real form of a known exact criterion: by Jafari's Theorem 9 (v4) every prescription modulo q has a strongly connected realization if and only if every partition with r ≥ 2 parts has more than q(r − 1) crossing edges. Replacing every edge by about q·p_e parallel edges and letting q grow gives 2; a theorem of Li, Lai and Luo (SIAM J. Discrete Math. 31, 2017) can be used in the same way. We did not find it stated for real targets. The direct proof here is short, and the reading as a limit of the flow method is the point of this page.
