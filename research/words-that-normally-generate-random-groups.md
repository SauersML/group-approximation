---
rg: 2
id: words-that-normally-generate-random-groups
kind: claim
title: "Every nontrivial word w normally generates random groups above a density c(w) < 1/2, and does not below it if w is a free generator or F/<<w>> is non-elementary torsion-free hyperbolic"
distinct_from:
  near-critical-random-quotients-have-no-shadow: "that gives an upper bound for the density at which a normal subgroup fills a random quotient of any torsion-free hyperbolic group; this gives the exact density when the base group is free and the quotient is non-elementary hyperbolic, and torsion-free or a free product of a free group and finite groups"
---

**Setting.** Let `F` be the free group on `M >= 2` generators, `q = 2M - 1`, and let `Q` be the random group at density `d`: the quotient of `F` by `q^(dl)` random reduced words of length `l`, where `l → ∞` through the odd numbers. Gromov proved that `Q` is infinite and hyperbolic for `d < 1/2` and trivial for `d > 1/2`, with
probability tending to `1`. For a normal subgroup `N ≠ 1` of `F` let `η(N)` be its growth exponent: `N` has `q^(η(N) l + o(l))` reduced words of even length `l`. This is the cogrowth of `F/N`. One has `1/2 < η(N) <= 1`, with `η(N) = 1` exactly when `F/N` is amenable (Grigorchuk). Put

```text
c(N) = 1 - η(N),      0 <= c(N) < 1/2 .
```

This is the value of a formula. By Theorem 1 it is, for every `N`, an upper bound for the density at which `N` fills the random group. By Theorems 1 and 2 together it is that density when `F/N` is as in Theorem 2.

**Theorem 1 (every `N`).** If `d > c(N)`, then with probability tending to `1` the image of `N` is all of `Q`.

**Theorem 2 (Ollivier, in other words).** Suppose `F/N` is non-elementary hyperbolic, and torsion-free or a free product of a free group and finite groups. If `d < c(N)`, then with probability tending to `1` the image of `N` in `Q` is a proper normal subgroup, and the quotient of `Q` by it is infinite and hyperbolic.

So for such `N` there are two transitions. At density `c(N)` the quotient `F/N` dies under the random relations. At density `1/2` the random group itself dies. For other `N` the quotient can die before `c(N)`: `large-centralizers-lower-the-critical-density`, `critical-densities-obey-a-maximum-law`.

**One word.** For a word `w ≠ 1` let `N` be its normal closure, and write `c(w)` for `c(N)`. So `w` normally generates the random group at densities above `c(w)`, and `c(w) < 1/2`. For every `d < 1/2` there is a word with `c(w) > d`.

**The formula for generators.** Let `N` be the normal closure of `n >= 1` of the `M` generators, and suppose at least two are left, so `m = M - n >= 2`. Put `b = n + sqrt(2m-1)`. Then both theorems apply, with

```text
c(N) = 1 - log( b + sqrt(b^2 - q) ) / log q .
```

| generators `M` | one generator normally generates `Q` above | two of them together above |
|---|---|---|
| 3 | 0.0935 | |
| 4 | 0.1628 | 0.0489 |
| 5 | 0.2065 | 0.0999 |
| 10 | 0.3017 | 0.2245 |

For example, take a random group on three generators at density `0.09`. Setting one generator equal to `1` leaves an infinite hyperbolic group. At density `0.1` it leaves nothing, although the random group is still infinite, hyperbolic and residually finite. (Both with probability tending to `1`.)

**Credit.** Both theorems are Ollivier's, *Sharp phase transition theorems for hyperbolicity of random groups*, GAFA 14 (2004), https://arxiv.org/abs/math/0301187: Theorem 2 is the lower half of the theorem on random quotients by reduced words, applied to the group `F/N` with the images of the `M` generators, some of which may be trivial, and for
the upper half there is a remark that the argument works for any group. Ollivier also notes that trivial generators move the critical density. The companion question, when some of the generators generate the random group as a subgroup, was answered by Tsai, https://arxiv.org/abs/2111.08958. We have not found the statement about words, or the table (searched
2026-12-16).
