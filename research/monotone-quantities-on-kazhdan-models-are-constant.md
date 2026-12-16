---
rg: 2
id: monotone-quantities-on-kazhdan-models-are-constant
kind: claim
title: On the finite models of an infinite Kazhdan group, a positive function that almost never decreases along a generating semigroup almost never increases either
distinct_from:
  kun-expander-decomposition-formalized: that is Kun's theorem, the only deep input here; this is a consequence for functions on the models that can only grow in the directions of a semigroup.
  soficity-of-monoids-depends-on-nonunit-products: that is the first application, where the function is the size of the fibres of one non-unit.
  one-sided-compression-nonsofic-criterion: that is about a subgroup conjugated into itself and concludes that a group is LEF; this is about an arbitrary function and has no subgroup in it. The mechanism is the same, see Credit.
---
**Theorem.** Let `Q` be an infinite group with property (T), generated as a group by `k_1, ..., k_r`. Let `σ_1, ..., σ_r` be the permutations for `k_1, ..., k_r` in a sofic approximation of `Q` on finite sets `Y_n`. Let `c_n : Y_n -> (0, ∞)` be arbitrary functions such that for every `η > 0` and every `j`

    c_n(σ_j y) >= (1-η) c_n(y)    for all but o(|Y_n|) points y.

Then for every `ζ > 0`:
1. `c_n(σ_j y) <= (1+ζ) c_n(y)` for every `j` and all but `o(|Y_n|)` points `y`;
2. there are partitions of the sets `Y_n`, which depend only on the permutations `σ_j`, and a number `m_V > 0` for every part `V`, such that `m_V/(1+ζ) <= c_n(y) <= (1+ζ)m_V` for all but `o(|Y_n|)` points `y`, where `V` is the part of `y`.

In words: a quantity that never decreases along a generating semigroup does not change at all. No bound on `c_n` is assumed. The route has a version of part 1 with explicit constants.

**Where property (T) is used.** For `Q = Z`, `k_1 = 1` the theorem is false: take `Y_n = Z/n` and `c_n(y) = 2^y` for `0 <= y < n`.
If there are constants `s_n` such that `log c_n - s_n` stays bounded outside sets of small proportion, then part 1 holds for any permutations of finite sets, without a group: `arctan(log c_n - s_n)` has the same sum over `Y_n` before and after `σ_j`, so if it almost never decreases, it almost never changes. Property (T) excludes the other case, a function that drifts through more and more scales. It does this through the expanders in Kun's theorem.

**How to use it.** Look for a positive number attached to the points of a finite model (the size of a fibre, of an orbit, of a set of solutions) that some elements of the group can only increase. If these elements generate the group, the number is almost constant along the group, and an inclusion behind the inequality is almost an equality. Then relations known for the semigroup also hold for the inverses of its elements.

**What it rests on.** G. Kun, *On sofic approximations of Property (T) groups*, [arXiv:1606.04471v5](https://arxiv.org/abs/1606.04471), Theorem 1. This repository has a Lean proof of it, `kun-expander-decomposition-formalized`.

**Does it follow in a few lines from known theorems?** From Kun's theorem it follows in about half a page: level sets of `c_n` between two close scales are almost invariant, so in an expander they are almost empty or almost everything. When the ratios `c_n(σ_j y)/c_n(y)` are bounded outside sets of small proportion, one should also get part 1 from the known fact that real cocycles of measure-preserving actions of Kazhdan groups are coboundaries. We did not write this out.

**Credit.** The mechanism is not new. The proof of `one-sided-compression-nonsofic-criterion` uses it for one quantity, the size of the component of a point under a compressed subgroup: a one-sided estimate, conservation of sums under a permutation, and concentration at a median on each expander (in Lean: `Matching/MedianNormalization.lean`, `Matching/PermutationConservation.lean`, `Matching/ComponentPinning.lean`). This page only states it for an arbitrary quantity. We noticed this after the page was first landed on 2026-12-16.
That proof is also shorter than the one in our route: with a median `m` of `c` on a piece, the function `c/(c+m)` has values in `(0, 1)`, almost never drops by more than `η`, and has the same sum before and after `σ_j`; so its total variation is small, and on an expander it is close to its median `1/2`.

**What it does not say.** Nothing for models in unitary matrices, and nothing for groups without property (T). We did not search the literature for this statement by itself.
