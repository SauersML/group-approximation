---
rg: 2
id: dimension-of-a-target-bounds-its-last-map
kind: claim
title: "Random relators kill every map to a class of groups once their number exceeds a constant times the VC dimension of its kernels"
distinct_from:
  random-groups-have-no-fixed-degree-linear-representations: "that is the theorem of Kozma and Lubotzky for representations of one fixed degree; this is a bound for every class of targets, and representations are one example"
  near-critical-random-quotients-have-no-shadow: "that needs an element of the base group that no map to the class detects, so it says nothing about free groups and finite targets; this counts kernels and applies when the base group is free"
---

**Question.** Take random relators one after the other. After how many does the random group lose its last nontrivial homomorphism to a group in a given class `P`?

**Setting.** `F` is free on `M >= 2` generators, `q = 2M-1`, `l >= 3` is odd, `S_l` is the set of reduced words of length `l`, and `Q = F/⟨⟨r_1, ..., r_K⟩⟩` for independent uniform `r_j ∈ S_l`. Let `Φ` be a set of normal subgroups `N ≠ F`; for a class `P` these are the kernels of the nontrivial homomorphisms from `F` to groups in `P`. A map survives in `Q` exactly when some `N ∈ Φ`
contains all `r_j`.

**Dimension.** A subset `Φ'` of `Φ` is *cofinal* if every `N ∈ Φ` lies in some member of `Φ'`. For survival only `Φ'` matters. The *dimension* `v_l(Φ)` is the smallest VC dimension of the family `{N ∩ S_l : N ∈ Φ'}` over all cofinal `Φ'`. So `v_l(Φ) >= v` means: for each cofinal `Φ'` there are `v` words of length `l` such that every choice of which of them become trivial, and which do not, is made
by some quotient `F/N` with `N ∈ Φ'`.

**Theorem 1.** Let `t >= 1` and

```text
K  >=  16 q log_2(16 q) · v_l(Φ)  +  4 q (t+1) .
```

Then `Q` has a quotient `F/N` with `N ∈ Φ` with probability at most `2^-t`.

**Theorem 2 (representations).** Fix a characteristic, `0` or `p`. The probability that `Q` has a nontrivial representation of degree at most `s` over some field of this characteristic is, for `K >= 8q`, at most

```text
2 (2 K l s^3 + 1)^(M s^2) · 2^(-K/(2q)) .
```

So a constant times `s^2 log(l s)` relators are enough, with a constant that depends on `M` only. At density `d > 0`, that is for `K = ⌊q^(dl)⌋`, there is no nontrivial representation of degree below `q^((d/2-ε) l)` over any field of this characteristic, with probability tending to `1`, for every `ε > 0`.

**Theorem 3 (perfectness).** `Q` is perfect with probability tending to `1` as soon as `K / log log l → ∞`. We do not claim that `log log l` is needed.

**What is known.** Theorem 1 is the ε-net theorem of Haussler and Welzl (*ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987) 127–151), after Vapnik and Chervonenkis, applied to kernels. The only group theory in it is that a nontrivial map kills a random relator with probability at most `1 - 1/q`. This is essentially the first lemma of Section 3 of Kozma and Lubotzky, with the same bound. For representations, Kozma and Lubotzky
(https://arxiv.org/abs/1810.01529) proved that for fixed degree `s` a constant times `s^4 log l` relators suffice for one algebraically closed field, and `(3l)^(7 M^2 s^4)` for all fields at once. Theorem 2 has `s^2` instead of `s^4`, which matters when `s` grows with `l`; it does not treat all characteristics together. For unitary almost representations the scale `q^(dl/2)` is in `density-random-groups-no-small-nondegenerate-almost-reps`. We
have not found the VC dimension of a family of kernels in the literature (arXiv search, 2026-12-16).

**The bound can be far from the truth** if one forgets the word cofinal. The kernels of all maps to finite 3-groups have VC dimension at least `c q_1^(l/4)`, `q_1 = 2M-3`, for `M >= 3` (proof on the route page). But the kernels of the maps onto `Z/3` are cofinal, and there are fewer than `3^M` of them.

**Even `l`.** Let `E` be the kernel of the map that sends every generator to the element of order 2. For even `l >= 2` this map kills every relator. The lemma holds for every normal `N ≠ F, E`, so Theorem 1 holds with `Φ \ {E}` in place of `Φ`. One has to remove `E` before one chooses a cofinal family. Theorem 2 then holds for representations with image of order greater than 2. In Theorem 3, "perfect" is replaced by "has abelianization `Z/2`".
