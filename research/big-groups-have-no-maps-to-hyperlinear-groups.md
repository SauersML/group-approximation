---
rg: 2
id: big-groups-have-no-maps-to-hyperlinear-groups
kind: claim
title: Sym(N), the unitary group of Hilbert space, Homeo of the Cantor set, Aut of Lebesgue space and U(M) for some separable II_1 factor M have no nontrivial homomorphism to a locally hyperlinear group
distinct_from:
  binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear: that is the countable group used as input; this concerns uncountable groups and all their abstract homomorphisms.
  infinite-symmetric-groups-miss-a-unimodular-root: that is about solving equations inside Sym(Omega); this is about homomorphisms out of Sym(N).
---

Call a group *locally hyperlinear* if all its countable subgroups are hyperlinear.

**Statement.** Let `Gamma` be one of the following groups, without topology.

1. `Sym(N)`, all permutations of a countable infinite set.
2. `U(l^2)`, all unitary operators on a separable infinite-dimensional Hilbert space.
3. `Homeo(C)`, all homeomorphisms of the Cantor set.
4. `Aut([0,1], lambda)`, all measure-preserving automorphisms modulo null sets.
5. `U(L(H))`, where `H` is the unit group of the binary Leavitt algebra over `F_2` and `L(H)` its group von Neumann algebra, a separable II_1 factor.

Then every homomorphism from `Gamma` to a locally hyperlinear group is trivial. No continuity is assumed.

**Which targets are covered.** Unitary groups of finite von Neumann algebras `(N, tau)`, `tau` a faithful normal tracial state, that embed in a tracial ultraproduct of matrix algebras, in particular those ultraproducts themselves; metric ultraproducts of finite symmetric groups with the normalized Hamming metric; compact Hausdorff groups;
groups of invertible matrices of finite size over fields; residually finite groups.

**Content.** For each of the groups 1 to 4 the conclusion is equivalent to the existence of a nonhyperlinear countable group. If all countable groups were hyperlinear, the group would be locally hyperlinear and its identity map a counterexample; conversely the proof works with any nonhyperlinear countable group in place of `H`. For item 5 the
conclusion is equivalent to the nonhyperlinearity of this particular `H`.

For *separable* targets the case of `U(l^2)` was known without any nonhyperlinear group: Tsankov, https://arxiv.org/abs/1109.1200, after Corollary 2, excludes nontrivial homomorphisms to Polish groups with a left-invariant complete metric, which covers `U(N)` for every finite `N` with separable predual. Tracial ultraproducts of
matrix algebras along nonprincipal ultrafilters, with sizes tending to infinity, are not separable.

**Trust.** Everything rests on the prerequisite. Its nonhyperlinearity input is a preprint of J. Liu (September 2026) together with deductions in this repository; see that node.

**What item 5 adds.** That `L(H)` does not embed in an ultrapower of the hyperfinite II_1 factor is immediate from the nonhyperlinearity of `H`. Item 5 says more: even the abstract group `U(L(H))` has no nontrivial image there.

**What does not follow.**

- A separable II_1 factor that is not Connes embeddable need not have the property in item 5 by this argument. The argument needs a nonhyperlinear group inside the unitary group.
- Nothing is said about subgroups. The finitary permutations in `Sym(N)` are locally finite, hence hyperlinear.
- Nothing is said about operator-norm approximation. The proof for 1 to 4 works for any class of groups closed under subgroups and isomorphism that misses some countable infinite simple group. So if Brin's group 2V, which is simple, has no nontrivial homomorphism to the unitary group of `prod M_n / sum M_n`, then neither have the groups 1 to 4. That
  sentence is conditional on the claim about 2V and is not part of the statement.

Literature searched on 2026-12-15; no earlier statement was found. This is not a priority claim.
