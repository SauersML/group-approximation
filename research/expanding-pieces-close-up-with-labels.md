---
rg: 2
id: expanding-pieces-close-up-with-labels
kind: claim
title: An expanding piece of a labelled sofic approximation of an infinite group can be closed up to a labelled expander by changing few edges
---

**Setting.** `P` is an infinite group and `S` a finite set of generators, `1` not in `S`. A finite *`S`-set* is a finite set `V` with a permutation `sigma(s)` for each `s` in `S`. Its graph has one edge from `x` to `sigma(s)x`, labelled `s`, for each `x` in `V` and `s` in `S`; distances and boundaries ignore the direction. For `T` in `V`, `dT` is the set of edges with exactly one end in `T`. A vertex is *`R`-good* if its `R`-ball, as a rooted labelled graph with all edges between its vertices, is isomorphic to the `R`-ball of the Cayley graph of `P`.

**Statement.** For every `gamma > 0` there are `alpha > 0` and `R`, depending only on `gamma` and `|S|`, with the following property. Let `V` be a finite `S`-set and `V_0` a nonempty subset such that

- `|dT| >= gamma |T|` for every `T` in `V_0` with `|T| <= |V_0|/2`;
- `|dV_0| <= alpha |V_0|`;
- all but `alpha |V_0|` vertices of `V_0` are `R`-good.

Then there are permutations `tau(s)` of `V_0`, `s` in `S`, such that `tau(s)x = sigma(s)x` for all but at most `|dV_0|` pairs `(s,x)` in `S x V_0`, and `|d_tau T| >= (gamma/10) |T|` for every `T` in `V_0` with `|T| <= |V_0|/2`.

If `S` contains pairs `s != s^(-1)` and `sigma(s^(-1)) = sigma(s)^(-1)` on `V`, one can keep this relation for these pairs: apply the statement to a set `S'` with one generator from each pair, for which `|dT|` is at least half as large, with `gamma/2` in place of `gamma`, and let the other generator act by the inverse permutation. The expansion over `S` is then at least `gamma/20`. For a generator `s` of order 2 the construction does not make `tau(s)` an involution.

**Why it is recorded.** This is the step from (3) to (4), with labels, in Kun's theorem that sofic approximations of Kazhdan groups are essentially unions of expanders, https://arxiv.org/abs/1606.04471, Section 3. The labelled form is used in later papers, for example Alekseev and Thom, https://arxiv.org/abs/2608.05362, Theorem 2.5. The proof is by Kun's method of rerouting edges; here all conditions on the rerouted edges are written out. A Lean proof of the decomposition by another arrangement is in
`kun-expander-decomposition-formalized`.
