---
rg: 2
id: words-that-normally-generate-random-groups-proof
kind: route
title: Find relators that are an element of N times one letter; below the density read the quotient as a random quotient in Ollivier's sense
target: words-that-normally-generate-random-groups
requires: []
---

**Published facts used.** `F/N` is taken with the images of the `M` basis elements as generators; trivial and repeated generators are allowed. Both facts are in Ollivier, https://arxiv.org/abs/math/0301187, in the theorem on random quotients by reduced words (label `reducedmain`) and in the section on growth and cogrowth.
- (O) If `H` is non-elementary hyperbolic with harmless torsion and `η` is its cogrowth, then for `d < 1 - η` the quotient of `H` by `q^(dl)` random reduced words of length `l` is, with probability tending to `1`, non-elementary hyperbolic. Torsion-free groups, and free products of free groups and finite groups, have harmless torsion.
- (G) Grigorchuk: for `N ≠ 1` (whatever the group `F/N` is, also if it is free and some generators are trivial) the limit that defines `η(N)` along even lengths exists, `1/2 < η(N) <= 1`, and `η(N) = 1` exactly when `F/N` is amenable. If `ρ` is the spectral radius of the simple random walk on `F/N` with the `2M` steps `x_i^(±1)`, then `2Mρ = q^η + q^(1-η)`.

**Theorem 1.** Let `a` be a letter, that is, a generator or its inverse. *There are at least `|N ∩ S_(l-3)|` elements `t` of `N` of length `l-1` that do not end in `a^-1`.* Let `s ∈ N` have length `l-3`. Choose a letter `y` different from the inverse of the first letter of `s`, from the last letter of `s`, and from `a`. This is possible, since there are
`2M >= 4` letters. Then `t = y s y^-1` is in `N`, is reduced of length `l-1`, and its last letter `y^-1` is not `a^-1`. Since `t` determines `y` and `s`, different `s` give different `t`.

So there are at least `|N ∩ S_(l-3)| = q^(η(N) l - o(l))` reduced words `ta` of length `l` with `t ∈ N`, and a random relator is one of them with probability at least `p = q^((η(N) - 1) l - o(l))`. With `K = q^(dl)` independent relators the probability that none is of this form is at most `e^(-pK)`, which tends to `0` for `d > 1 - η(N)`. If `ta` is a relator, then in
`Q` the letter `a` equals the image of `t^-1`, which lies in the image of `N`. This holds for all letters `a` at once with probability tending to `1`. Then `N` maps onto `Q`.

If the relators are a random set of `K` different words, use that a set of `K` independent words has at most `K` elements, and that more relators keep `N` onto.

**Theorem 2.** Let `R` be the set of relators. Then

```text
Q / (image of N)  =  F / (N⟨⟨R⟩⟩)  =  (F/N) / ⟨⟨image of R⟩⟩ .
```

The right side is a random quotient of `F/N` in the sense of (O). For `d < c(N)` it is non-elementary hyperbolic, so infinite.

**One word.** The first statement is Theorem 1, and `c(w) < 1/2` is (G). Let `d < 1/2`. By Ollivier, *Cogrowth and spectral gap of generic groups*, Ann. Inst. Fourier 55 (2005) 289--317, https://arxiv.org/abs/math/0401048, for every `ε > 0` there are random groups `F/⟨⟨R⟩⟩` with `R ≠ ∅` and cogrowth at most `1/2 + ε`. Let `w ≠ 1` be one of the relators. Its normal
closure is contained in that of `R`, so `η <= 1/2 + ε` for it as well, and `c(w) >= 1/2 - ε`.

**The formula.** Here `F/N` is the free group on `m` generators, and `n` of the `M` generators are trivial. One step of the walk stays in place with probability `n/M`, and is a step of the simple random walk on the free group of rank `m` with probability `m/M`. The spectrum of the latter is symmetric with top `sqrt(2m-1)/m` (Kesten). So `ρ = (n + sqrt(2m-1))/M`, and
`2Mρ = 2b`. With `x = q^η`, (G) says `x + q/x = 2b`. Since `η >= 1/2`, `x` is the larger root `b + sqrt(b^2 - q)`. The root is real: `b^2 = n^2 + 2n sqrt(2m-1) + 2m - 1 > 2n + 2m - 1 = q`. The table is this formula, rounded.

**The example.** `0.09 < c(N) = 0.0935 < 0.1 < 1/6`. Below density `1/6` random groups are residually finite (Ollivier and Wise, Trans. AMS 363 (2011) 4701--4733; Agol).
