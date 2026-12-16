---
rg: 2
id: order-k-exponential-permutations-for-k-at-least-five
kind: claim
title: For every k at least five and every base m at least two, permutations of Z/n of order dividing k satisfy f(x+1) = m f(x) almost everywhere, for all large n prime to m
distinct_from:
  order-four-exponential-permutations-exist-for-base-two: that is the case k = 4 and m = 2, which stays open; this is every k at least five, base two included.
  bs1m-higman-sofic-quotients-iff-exponential-permutations: that is the equivalence with sofic quotients; this is the existence statement it yields.
---
**Theorem.** Let `k >= 5` and `m >= 2`. For every `eps > 0` there is `C` such that for every `n > C` prime to `m` there is
a permutation `f` of `Z/nZ` with `f^k = id` and `f(x+1) = m f(x)` for at least `(1 - eps) n` values of `x`.

**What was known.** Kassabov--Kuperberg--Riley (arXiv:1712.07191), Theorem 1.4 and Remark 6.14, cover fixed bases `m > 2`
and even `k >= 4`. We found no earlier proof (2026-12-15) for base two and
`k >= 5`, or for odd `k >= 5` and fixed `m > 2`. For `k <= 3` and a
fixed base `m >= 2` such permutations do not exist for all `eps`, because the corresponding cyclic group is
finite. (Their Theorem 1.3 has `k = 3`, but there the base grows with `n`.) So for base two the only undecided exponent
is `k = 4`, which is `order-four-exponential-permutations-exist-for-base-two`.

Helfgott and Juschenko (arXiv:1512.02135) give a counting heuristic against such `f` for `k = 4`. It was already known to
fail for `m > 2`. This theorem shows that the same kind of count also fails for base two when `k >= 5`.

No bound for `C` and no explicit `f` is claimed.
