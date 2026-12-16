---
rg: 2
id: total-collapse-holds-for-every-matrix-ideal
kind: claim
title: "All or nothing: a finitely generated group without a nontrivial hyperlinear quotient has only trivial homomorphisms to the unitary group of every quotient of a product of matrix algebras"
distinct_from:
  total-collapse-finite-test: "That is the inequality for singular value counts on finite tuples. This draws the conclusion for arbitrary proper ideals, closed or not, and records the converse."
  infinite-simple-group-hs-stable-iff-nonhyperlinear: "That compares nonhyperlinearity of a simple group with stability in the normalized Hilbert-Schmidt norm. This says that nonhyperlinearity already excludes every other ideal of negligible matrices."
artifacts:
  - research/artifacts/two-tapes-illustrated/ideal.tex
---

**Setting.** Let `(d_i)` be a family of positive integers, over any index set, and let `A` be the algebra of families `x_i` in `M_{d_i}(C)` that are bounded in operator norm. Let `J` be a proper two-sided *-ideal of `A`. It need not be closed.
Examples: families that tend to 0 in operator norm (the quotient decides MF), in normalized Hilbert-Schmidt norm along an ultrafilter (hyperlinear), in normalized rank, or in a Schatten norm; families that vanish outside finitely many indices. (The index set is infinite in these examples.)

**Theorem.** For a finitely generated group `G` the following are equivalent.
1. `G` has no nontrivial hyperlinear quotient.
2. For all `A` and `J` as above, every homomorphism from `G` to the unitary group of `A/J` is trivial.

**Corollary 1.** A finitely generated simple group is either hyperlinear, or it has no nontrivial homomorphism to any `U(A/J)`. There is nothing in between: nonhyperlinearity alone excludes MF, unitary rank approximation, and approximation in every unnormalized Schatten norm.

**Corollary 2.** Let `N` be a group that is the normal closure of a subgroup `H`, and let `H` be finitely generated without nontrivial hyperlinear quotient. Then every homomorphism from `N` to any `U(A/J)` is trivial, whether or not `N` is finitely generated. This applies to every simple group that contains Brin's group 2V. (This last sentence uses `brin-2v-tracial-collapse`, a research proof with a review by an AI agent. The theorem and Corollary 1 do not.)

Only unitary groups are considered, not the group of all invertible elements of `A/J`.
