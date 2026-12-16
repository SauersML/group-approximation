---
rg: 2
id: long-cyclic-amalgams-are-sofic
kind: claim
title: A cyclic amalgam of at least five groups along abelian subgroups is sofic when each group maps, with residually solvable kernel, to an amenable group that retracts onto one glued subgroup and kills the other
distinct_from:
  higman-group-is-sofic: that is the cyclic amalgam of four copies of BS(1,2), which this theorem does not reach; it needs at least five groups.
  bs1m-higman-sofic-quotients-iff-exponential-permutations: that translates sofic quotients of cyclic amalgams into permutations of Z/n; this proves soficity of the amalgams themselves for cycles of length at least five.
---
**Theorem.** Let `k >= 5`. For every `i` in `Z/k` let `G_i` be a group with abelian subgroups `A_i` and `B_i`,
and let `phi_i : B_i -> A_(i+1)` be an isomorphism. Suppose that for every `i` there are an amenable group
`L_i` and homomorphisms `r_i : G_i -> L_i` and `rho_i : L_i -> A_i` such that

* (H1) the kernel of `r_i` is residually solvable;
* (H2) `r_i` is injective on `B_i`;
* (H3) `rho_i(r_i(a)) = a` for every `a` in `A_i`;
* (H4) `rho_i(r_i(b)) = 1` for every `b` in `B_i`.

Then the cyclic amalgam

`Gamma = (G_1 * ... * G_k) / << b^(-1) phi_i(b) : i in Z/k, b in B_i >>`

is sofic, and every `G_i` embeds in it.

**Comments.**

* If each `G_i` is itself amenable, take `L_i = G_i`. The hypothesis then says that `G_i` retracts onto `A_i`
  with `B_i` in the kernel. Kassabov, Kuperberg and Riley (arXiv:1712.07191, Theorem 1.1) treat `k` copies of one
  residually solvable group `G` that has a homomorphism to `A x B` extending the two inclusions, and prove that the
  cyclic amalgam is residually solvable for `k >= 4`. That two-sided hypothesis fails for `BS(1,2)`. The one-sided
  hypothesis here holds for it.
* The number five is needed for this proof. The cycle is cut along the free product of `A_1` and `A_3` into a
  chain of two groups and a chain of `k - 2` groups. The proof puts the wreath product of `A_3` by `A_1`, with
  `A_3` as the lamps, on the cut. Its construction for the longer chain uses that this chain has at least three
  groups. For `k = 4` both chains have length two, and the construction for chains of length two gives the two
  opposite wreath products, which do not match. The case `k = 4` with `BS(1,2)` is `higman-group-is-sofic`, open.
  For `k = 3` the embedding statement is false: the three-cycle of `BS(1,2)` is trivial.
* Literature check on 2026-12-15 (this graph, arXiv listings, the papers citing arXiv:1712.07191 and arXiv:1512.02135, the
  catalogue of github.com/openai/math, Tao's blog, web search): we found no earlier proof of soficity, or of its negation, for a
  cyclic amalgam of Baumslag--Solitar groups `BS(1,m)`, `m >= 2`, of length at least four. Kassabov--Kuperberg--Riley (2017) state that
  the question was open for `BS(1,m)`, `m >= 2`, and every length at least four.
