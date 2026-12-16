---
rg: 2
id: lasting-degree-3-class-via-non-residually-finite-group
kind: route
title: Glue a hyperbolic homology sphere to a group that is not residually finite along an element that no finite quotient sees
target: lasting-degree-3-class-on-torsion-free-hyperbolic-group
requires:
  - torsion-free-non-residually-finite-hyperbolic-group
---

**The two pieces.** Let `G` be a torsion-free hyperbolic group that is not residually finite (OpenAI, as cited in the prerequisite), and let `c ≠ 1` be an element of `G` that lies in every subgroup of finite index.

Let `N` be the closed 3-manifold obtained by `1/2`-surgery on the figure-eight knot in the 3-sphere, and `M = π_1(N)`. The slopes for which surgery on this knot does not give a hyperbolic manifold are `0, ±1, ±2, ±3, ±4, ∞` (Thurston; Theorem 1.2 in Y.-Q. Wu,
[*Dehn surgery on arborescent knots and links -- a survey*](https://arxiv.org/abs/math/9704221)). So `N` is a closed orientable hyperbolic 3-manifold (`1/2` is only a convenient choice), and `M` is an infinite torsion-free hyperbolic group. The group of a knot is the normal closure of a meridian, and `M` is a quotient of it. So `M` is
the normal closure of the image `μ` of a meridian, and `μ ≠ 1`. In a torsion-free hyperbolic group every nontrivial element lies in a unique maximal cyclic subgroup, and this subgroup is malnormal. Let `m` generate the one that contains `μ`. (If `μ` is not a proper power, this is `μ` itself or its inverse; otherwise it is a root of `μ`.) Since `μ` is a power of `m`, `M` is also the normal closure of `m`.

**The group.** Let `H = M *_{m = c} G`, amalgamated along infinite cyclic groups. `H` is torsion-free, because every element of finite order in an amalgam is conjugate into a factor. `H` is hyperbolic, because `M` and `G` are torsion-free hyperbolic and the amalgamated cyclic group is
malnormal in `M`. This is the combination theorem of M. Bestvina and M. Feighn (*A combination theorem for negatively curved groups*, J. Differential Geom. 35 (1992), 85--101, with the addendum in 43 (1996), 783--788); see also O. Kharlampovich and A. Myasnikov, *Hyperbolic groups and
free constructions*, Trans. Amer. Math. Soc. 350 (1998), 571--613, Corollary 2. It is used in the same form in `monod-shalom-group-without-loxodromics-pf`, Step 4(b).

**Every subgroup of finite index contains `M`.** Let `W` have finite index in `H`, and let `K ≤ W` be a normal subgroup of finite index in `H`. Then `K ∩ G` has finite index in `G`, so `m = c ∈ K`. The normal closure of `m` in `M` is `M`, so `M ≤ K ≤ W`.

**The class.** Let `p` be a prime. The Mayer--Vietoris sequence of the amalgam contains

    H^3(H; F_p) → H^3(M; F_p) ⊕ H^3(G; F_p) → H^3(Z; F_p) = 0.

`N` is aspherical, closed and orientable, so `H^3(M; F_p) = F_p`. So some `x ∈ H^3(H; F_p)` restricts to a generator of `H^3(M; F_p)`. If `W` has finite index in `H`, then `M ≤ W`, and the restriction of `x` to `M` passes through its restriction to `W`. So the restriction of `x` to `W` is not zero. ∎
