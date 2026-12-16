---
rg: 2
id: midpoints-and-finite-dimension-leave-no-holes-at-all
kind: claim
title: A group of finite asymptotic dimension with stable middles for pairs has no large holes over any field, not only modulo 2; so in finite dimension holes modulo 3 already forbid middles for pairs
distinct_from:
  stable-midpoints-leave-no-holes-modulo-two: there no dimension is assumed, and middles for k points exclude holes only modulo the primes that divide k; here finite asymptotic dimension is assumed, and holes over every field are excluded.
---
**Setting.** Let `G` be a finitely generated group with a word metric `d`, and `k >= 2`. *Stable middles for `k` points* and *type `FP_infinity` over a field* are defined in `stable-midpoints-leave-no-holes-modulo-two`. `G` has *asymptotic dimension at most `n`* if for every `r` there are a number `b` and a cover of `G` by nonempty sets of diameter at most `b` such that every ball of radius `r` lies in one of the sets, and every point lies in at most `n+1` of them.

**Statement.**

1. If `G` has finite asymptotic dimension and stable middles for `k` points, for one `k >= 2`, then `G` is of type `FP_infinity` over every field.
2. Without a condition on the dimension: let `G` have stable middles for `k` points, for one `k >= 2`, let `F` be a field over which `G` is not of type `FP_infinity`, and let `i` be the lowest degree `i >= 1` in which `G` has large holes over `F`. Then `G` has large holes over `F` in all degrees `i, 2i, 3i, ...`. Here `G` *has large holes over `F` in degree `j`* if there is an `s >= 1` such that `H_j(R_s(G);F) -> H_j(R_t(G);F)` is not zero for any `t >= s`, where `R_s(G)` is the Rips complex: its simplices are the finite nonempty subsets of `G` of diameter at most `s`. By Brown's criterion `G` is of type `FP_infinity` over `F` if and only if it has no large holes over `F` in the degrees `j >= 1`.
3. Let `L` be a finite connected flag complex whose homology in positive degrees is not zero over some field, and `H_L` its Bestvina-Brady group. Then `H_L` has no stable middles for `k` points, for any `k >= 2`. For example, let the reduced integral homology of `L` be only `Z/3` in degree 1. Then `H_L` is of type `FP_infinity` over the field with two elements, but it has no stable middles for pairs.

**What it says.** Two points running over a sphere around a hole show that the hole is twice something. Modulo 2 this excludes the hole. Modulo 3 it does not, since there everything is twice something. But now there is a second argument. With a middle one can combine holes of the lowest dimension: let one point run over a sphere around such a hole, and another point over a sphere around a second, independent one. The middle then runs over something of twice the dimension, and this is a new hole. The same works with three holes, four holes, and so on. There are always infinitely many independent holes to combine: finitely many could all be filled at one larger scale, and then they would not count. So one gets holes of higher and higher dimension. So with middles holes never come alone. In a group of finite dimension this must end, so there was no hole at the beginning. (The theorem speaks about fields. We do not claim type `FP_infinity` over the integers.)

This is the large-scale version of a known fact: a finite complex with a continuous symmetric mean is contractible.

*A correction.* On the page `stable-midpoints-leave-no-holes-modulo-two` we first suggested to look for a group with middles for pairs, but not for triples, among groups with holes modulo 3 and none modulo 2. By parts 1 and 2 such a group must have infinite asymptotic dimension, and holes modulo 3 in infinitely many degrees. The Bestvina-Brady groups that were named there do not work, by part 3.

**What we do not know.** Is there a finitely generated group with stable middles for pairs, but not for triples? Can one do without the dimension in part 1? We know no group that has stable middles for `k` points, for some `k >= 2`, and is not of type `FP_infinity` over some field.

**Known before.** Checked 16 December 2026 (web searches, this repository; the papers were read in part). That a finite complex with a continuous symmetric mean for one fixed number of points is contractible is attributed to Weinberger (*On the topological social choice model*, 2004) in [arXiv:1807.07841](https://arxiv.org/abs/1807.07841); we could not read Weinberger's paper itself. That a complex with a mean for two points is contractible or has infinite dimension is stated by Farber and Grant ([arXiv:math/0610857](https://arxiv.org/abs/math/0610857), section 5), who refer to Eckmann (1954) for the subject. To multiply classes and look at the diagonal is the old idea of Hopf for spaces with a multiplication. We found no version for groups or for large scales.
