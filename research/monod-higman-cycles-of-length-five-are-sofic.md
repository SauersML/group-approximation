---
rg: 2
id: monod-higman-cycles-of-length-five-are-sofic
kind: claim
title: Monod's Higman-type groups over a group K with cycles of length at least five are sofic exactly when K is
distinct_from:
  higman-groups-on-five-or-more-generators-are-sofic: that is the case where K is infinite cyclic; this attaches an arbitrary group K to each generator.
---
Let `K` be a group, `x` in `K` an element of infinite order and `n >= 1`. Monod (*Variations on a theme by Higman*, Expo. Math. 35 (2017), 226--235, arXiv:1604.05454, Section 1.A) defines

`K^(n,x) = < K_i (i in Z/n) : [x_(i-1), x_i] = x_i >`, `[a,b] = a b a^(-1) b^(-1)`,

where `(K_i, x_i)` are copies of `(K, x)`.

**Theorem.** Let `n >= 5`. Then every `K_i` embeds in `K^(n,x)`, and `K^(n,x)` is sofic if and only if `K` is sofic.

**Corollary.** For `n >= 5` and `d >= 3` the groups `K^(n,x)` with `K = SL_d(Z)` or `K = St_d(Z)` (the Steinberg group) and `x` an elementary matrix with coefficient `1`, respectively a standard generator `x_pq`, are
sofic. By Monod's Proposition 1 and the Remark after it they are finitely presented, have no nontrivial amenable quotient and no nontrivial quotient with the Haagerup property, and
every countable group embeds in a quotient of them.

**What this is about.** Monod recalls that Higman's groups were suggested as candidates for groups without approximation properties, that a nonsofic group would not be
residually amenable, "a statement we do not know for the Higman groups" (page 1), and gives variations with no nontrivial amenable quotients at all. For `n >= 5` the variations of Section 1.A are
sofic. The paper does not ask for this in the form of a numbered question. The groups `G_n` built from copies of `Z` in Section 1.B, which Monod says might be "a better candidate", are not covered, and
nothing is said here about shorter cycles.

**Literature check.** On 2026-12-15 we looked at this graph, the papers that OpenAlex and Semantic Scholar list as citing Monod's paper, and the web, and found no earlier statement.
