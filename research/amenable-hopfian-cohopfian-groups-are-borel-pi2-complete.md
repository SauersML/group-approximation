---
rg: 2
id: amenable-hopfian-cohopfian-groups-are-borel-pi2-complete
kind: claim
title: In the space of n-generated marked groups, n at least 2, the amenable, the Hopfian and the co-Hopfian groups are each Pi^0_2-complete, and the residually finite groups are Pi^0_3-complete
distinct_from:
  simple-marked-groups-are-borel-pi2-complete: that is the same statement for simple groups, by hyperbolic groups; this treats the four other properties named in the same printed question, by soluble groups and by covers of the lamplighter group.
  amenability-two-generator-recursive-is-pi2-complete: that is about index sets of recursive presentations and many-one reductions; this is about Borel sets of marked groups and continuous reductions. In that family amenability is a closed condition on the marked group, so it does not give this.
  residual-finiteness-two-generator-recursive-is-pi3-complete: that is residual finiteness for recursive presentations; part 4 here is the Borel version, due to Rauzy for n at least 4.
---

Let `𝒢_n` be the space of `n`-generated marked groups: the normal subgroups `N` of the free group `F_n`, as a closed subset of `2^(F_n)`; the point `N` stands for `F_n/N` with the images of the `n` free generators. A subset is
`Π^0_2`-complete if it is `G_δ` and every `G_δ` subset of a zero-dimensional Polish space is a continuous preimage of it. A group is *Hopfian* if every surjective endomorphism is injective, *co-Hopfian* if every injective endomorphism is surjective.

**Theorem.** Let `n >= 2`. In `𝒢_n`,
1. the set of amenable groups is `Π^0_2`-complete;
2. the set of Hopfian groups is `Π^0_2`-complete;
3. the set of co-Hopfian groups is `Π^0_2`-complete;
4. the set of residually finite groups is `Π^0_3`-complete. For `n >= 4` this is a theorem of E. Rauzy, see below.

So none of the first three is `F_σ`, and the fourth is neither `F_σ` nor `G_δ`. (`Π^0_3`-complete is defined in the same way, with `Π^0_3` in place of `G_δ`.)

**More precisely.**
- For 1: there is a continuous map `f` from `2^ω` to `𝒢_n` such that `f(x)` is amenable if `x` has infinitely many ones, and is virtually a nonabelian free group otherwise. So every set of marked groups that contains all amenable ones and no group with a nonabelian free
  subgroup is `Π^0_2`-hard; for example the set of groups without nonabelian free subgroups, which is also `Π^0_2`-complete.
- For 2, 3 and 4: the hardness holds already among soluble groups of derived length at most 3, namely the quotients of one group. Let `K = F_3[s, 1/s]` and let `G` be the group of upper triangular matrices of size 3 over `K` with diagonal `(±1, s^i, 1)`. It has 2 generators. For every `F_3`-subspace `N` of `K` the matrices `1 + z e_13`, `z` in `N`, form a normal
  subgroup, so each `N` gives a quotient `Γ_N`. Among all `N` both the Hopfian and the non-Hopfian `Γ_N` are dense; among the `N` of codimension at most 1 both the co-Hopfian and the not co-Hopfian ones are dense; and `Γ_N` is residually finite iff `N` is closed in the topology on `K` given by the ideals `(s^M - 1)K`.

**The question it answers.** M. G. Benli and B. Kaya, *Descriptive complexity of subsets of the space of finitely generated groups*, [arXiv:1909.11163v2](https://arxiv.org/abs/1909.11163v2) (Expo. Math. 40 (2022), 1116--1134; the arXiv version was read).
- p. 15: "What are the descriptive complexities of the sets of simple groups, amenable groups, residually finite groups, Hopfian groups and co-Hopfian groups in `𝒢_n`? In particular, are the sets of simple groups, amenable groups and co-Hopfian groups `Π^0_2`-complete?"
- p. 13, on amenable groups: "We currently do not know whether or not this set is `Π^0_2`-complete. We strongly suspect that this is the case." They prove that it is `G_δ`.
- p. 13, on residually finite groups: "We do not know whether or not this set is in `Σ^0_2` or `Π^0_2`." It is in neither. They prove the bound `Π^0_4`.
- p. 14: they prove the bounds `Π^0_3` for Hopfian and `Π^0_2` for co-Hopfian groups, and "do not know whether or not the set of Hopfian groups (respectively, co-Hopfian groups) is in `Π^0_1` (respectively, in `Σ^0_1`)". The bound for Hopfian groups improves to `Π^0_2` by a remark: for a given endomorphism of a finitely generated group, surjectivity is an open condition.

For simple groups see `simple-marked-groups-are-borel-pi2-complete`. Together the two pages answer the first printed question for all five properties and every `n >= 2`.

**Credit.** Part 4 is due to E. Rauzy, [arXiv:2605.30138v2](https://arxiv.org/abs/2605.30138v2), Theorem H and Proposition 10.13, who says that it answers a problem of Benli and Kaya. The space there is the union of the spaces of `k`-marked groups over all `k`, and the groups in the proof, from a construction of Dyson, have 4 generators; so as printed it gives `n >= 4`. The
proof here uses other groups and gives `n >= 2`. Category arguments in the space of marked groups are standard; for amenable groups that are not elementary amenable, one is credited to Stepin in arXiv:1909.04575. That nonamenable groups converge to the lamplighter group is well known, and Benli and Kaya say so. The groups `Γ_N` are a variant in characteristic 3 of P. Hall's
example of a finitely generated soluble non-Hopfian group. Each proof is short.

**How hard the answers are.** By a theorem of Wadge, a `G_δ` set in a zero-dimensional Polish space is `Π^0_2`-complete as soon as it is not `F_σ`, and by Baire's theorem it is not `F_σ` if it and its complement are both dense in some nonempty closed set. With this, part 1 is about ten lines for a reader who knows that the lamplighter group is a limit of virtually free groups. Parts 2 and 3 need the groups `Γ_N` as well, and take about a page. Part 4 for `n >= 4` is Rauzy's theorem. We do not see parts 2 and 3 in a few lines from known theorems.

**What it does not say.** The second question on p. 15 (is there a Borel property `P` such that "residually `P`" or "just-non-`P`" is not Borel?) is not treated. For countable groups that need not be finitely generated the Hopfian ones are `Π^1_1`-complete (arXiv:2303.00839), a different space and a different answer.

**Search** (2026-12-16): this repository; the four papers that cite the source according to Semantic Scholar, three of them (arXiv:2605.30138v2, 2111.01179v6, 2101.09508) searched in full text for these properties, the fourth by title only; arXiv:2604.15843 (Section 12 says that the rank for Hopfian groups is not established there) and arXiv:2006.14048; eight web searches, four of them by the reviewer. No earlier answer was found. Zenodo was not searched. This is not a priority claim.
