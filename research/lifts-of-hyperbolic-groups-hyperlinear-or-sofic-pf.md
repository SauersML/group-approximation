---
rg: 2
id: lifts-of-hyperbolic-groups-hyperlinear-or-sofic-pf
kind: route
title: Divisors and least common multiples give one supernatural number, limits lead from the quotients to the lift, and Thom's lemma on central quotients leads back
target: lifts-of-hyperbolic-groups-hyperlinear-or-sofic
requires:
  - central-quotients-preserve-hyperlinearity
  - sofic-quotients-by-finite-normal-subgroups-are-sofic
  - central-cyclic-quotient-can-destroy-soficity
  - two-generator-form-of-the-hyperlinear-question
---

Notation as in the claim. `P` is one of the properties "residually finite", "sofic", "hyperlinear". We use the following facts.

- **(a)** `P` passes to subgroups and to finite direct products.
- **(b)** `P` is local in the following sense. Let `E` be a countable group such that for every finite subset `F` of `E` there is a homomorphism from `E` to a group with `P` that is injective on `F`. Then `E` has `P`. For "sofic" and "hyperlinear" this holds because the definition speaks about finite subsets only: compose the homomorphism with a good approximation of the image of `F`. For "residually finite" take `F = {1, g}`. In the same way a group has `P` ("sofic" or "hyperlinear") if all its finitely generated subgroups do.
- **(c)** If `G` has `P` and `F` is a finite central subgroup, then `G/F` has `P`. *Residually finite:* let `g` be outside of `F`. There is a homomorphism `h` from `G` to a finite group such that `h(gf)` is not `1` for all `f` in the finite set `F`. Then `h(g)` is not in `h(F)`, and `G/F -> h(G)/h(F)` does not kill the image of `g`. *Sofic:* `sofic-quotients-by-finite-normal-subgroups-are-sofic`. *Hyperlinear:* `central-quotients-preserve-hyperlinearity`, due to Thom.
- **(d)** If `G` is hyperlinear and `C` is any central subgroup, then `G/C` is hyperlinear (the same lemma of Thom).
- **(e)** A group `G` with a finite normal subgroup `F` is hyperbolic if and only if `G/F` is, since `G -> G/F` is a quasi-isometry (for finitely generated `G`; an extension of a finitely generated group by a finite group is finitely generated).

## Part 1

*Divisors.* Let `d` divide `n`. Then `E_d` is the quotient of `E_n` by the finite central subgroup `<z^d>/<z^n>`. By (c), if `n` is in `A_P(E)`, then so is `d`. In particular `A_P(E)` is empty if `Q = E_1` does not have `P`.

*Least common multiples.* Let `m`, `n` be in `A_P(E)`, and let `l` be their least common multiple. The kernel of `E -> E_m x E_n` is the intersection of `<z^m>` and `<z^n>`, which is `<z^l>`. So `E_l` is a subgroup of `E_m x E_n`, and by (a) `l` is in `A_P(E)`.

Let `Q` have `P`, so `1` is in `A_P(E)`. For each prime `p` let `e(p)` be the supremum of all `e` such that `p^e` divides some element of `A_P(E)`, and let `N` be the product of all `p^e(p)`. Every element of `A_P(E)` divides `N`. Conversely let a number `n` divide `N`. For each prime power `p^e` that divides `n` exactly, `p^e` divides an element of `A_P(E)`, so it is in `A_P(E)`. As `n` is the least common multiple of these prime powers, it is in `A_P(E)`.

*Infinite sets.* Let `A_P(E)` be infinite and `F` a finite subset of `E`. Let `K` be the finite set of all `k`, not `0`, such that `z^k = f^-1 g` for some `f, g` in `F`. Take `n` in `A_P(E)` that is larger than all `|k|` with `k` in `K`. Then `E -> E_n` is injective on `F`: if `f` and `g` have the same image, then `f^-1 g = z^(nj)` for some `j`, and `nj` is not in `K`, so `nj = 0`. By (b), `E` has `P`.

## Part 2

*Hyperlinear.* If `E` is hyperlinear, then all `E_n` are, by (d). If all `E_n` are, or only infinitely many, then `E` is, by part 1. So if `A_P(E)` is infinite, it contains all numbers.

*Residually finite.* Let `E` and `Q` be residually finite, and let `m >= 1`. There is a homomorphism `h` from `E` to a finite group with `h(z^j)` not `1` for `j = 1, ..., m`. Let `n` be the order of `h(z)`. Then `n > m`. The homomorphism `h` factors through `E_n`, and it is injective on the image `<z>/<z^n>` of `<z>` in `E_n`. So an element of `E_n` that is not `1` is seen by `h`, or it has a nontrivial image in `Q`, which is residually finite. Hence `E_n` is residually finite. (This is the argument of Stover and Toledo.)

*Not for all `n`.* Let `E` be the abelian group with generators `z, x_1, x_2, ...` and relations `2^i x_i = z`. Then `E/<z>` is the direct sum of the groups `Z/2^i`, which is residually finite. The homomorphism from `E` to `Z[1/2]` with `x_i -> 2^-i` takes `z` to `1`, so it is injective on `<z>`, and `Z[1/2]` is residually finite. So `E` is residually finite. For odd `n` it induces a homomorphism from `E_n` to `Z[1/2]/nZ[1/2] = Z/n` that is injective on the image of `<z>`, so `E_n` is residually finite. In `E_2` the element `z` is not `1`, its order is 2, and it is a multiple of `2^i` for every `i`. So it dies in every finite quotient of `E_2`, and `E_2` is not residually finite. By part 1 `E_n` is not residually finite for even `n`.

*Sofic.* Let `R = Z[1/2]`, and let `E = K_0(R)` and `z = z(1)` be as in `central-cyclic-quotient-can-destroy-soficity`. The group `E` is residually finite, and `z` is central and has infinite order. The group `E_1 = E/<z>` is not sofic. By part 1, `A_P(E)` is empty for "sofic". The group `Q = E_1` is not hyperbolic: it contains the infinite torsion group `z(R)/z(Z)`, which is isomorphic to `Z[1/2]/Z`, and every torsion subgroup of a hyperbolic group is finite.

## Part 3

Let `Q` be hyperbolic, torsion-free and not trivial. An element of finite order in `E` has trivial image in `Q`, so it lies in `<z>`, which is infinite cyclic; so it is trivial. The kernel of `E_n -> Q` is cyclic of order `n`. So `E_n` is hyperbolic by (e), and it has torsion for `n >= 2`. The group `E` is not hyperbolic: in a hyperbolic group the centralizer of an element of infinite order is virtually cyclic, so `E`, which centralizes `z`, would be virtually cyclic, and `Q = E/<z>` would be finite. But `Q` is torsion-free and not trivial.

The three statements are equivalent by part 2 and part 1. If they fail, then `A_P(E)` is finite for "hyperlinear".

## Part 4

If `Q` is hyperbolic, then it is finitely presented, and its finite central extensions are hyperbolic by (e). Now let `Q` be finitely presented, and suppose that all its finite central extensions are hyperlinear. Let `1 -> C -> H -> Q -> 1` be a central extension with `C` countable and abelian.

*First case: `H` is finitely generated.* As `Q` is finitely presented, `C` is the normal closure of a finite set in `H`. As `C` is central, `C` is generated by this set. So `C` is a finitely generated abelian group. For `j >= 1` let `C_j` be the set of all `c^(j!)` with `c` in `C`. These subgroups have finite index in `C`, they decrease, and their intersection is trivial. The group `H/C_j` is a central extension of `Q` by the finite group `C/C_j`, so it is hyperlinear. Let `F` be a finite subset of `H`. For large `j` no element `f^-1 g`, not `1`, with `f, g` in `F` lies in `C_j`. So `H -> H/C_j` is injective on `F`. By (b), `H` is hyperlinear.

*General case.* `Q` is finitely generated. So every finitely generated subgroup of `H` is contained in a finitely generated subgroup `H'` that maps onto `Q`. The group `H'` is a central extension of `Q` by a subgroup of `C`, so it is hyperlinear by the first case. By (b), `H` is hyperlinear.

The statement on quotients by central subgroups is (d).

## Part 5

A hyperbolic group has only finitely many conjugacy classes of finite subgroups. Conjugation by an element of `G` acts trivially on `H^2(G; Z)`. So if a class restricts to a nonzero class on `C`, then it does so on every conjugate of `C`. Therefore finitely many classes `c_1, ..., c_k` are enough for all subgroups of prime order. Let `G^` be the central extension of `G` by `Z^k` with the class `(c_1, ..., c_k)` in `H^2(G; Z^k)`.

*`G^` is torsion-free.* If not, it has an element `x` of prime order `p`. The kernel `Z^k` is torsion-free, so the image `y` of `x` in `G` is not `1`, and it has order `p`. Let `C = <y>`. The homomorphism `C -> G^` that takes `y` to `x` splits the extension over `C`. So all `c_i` restrict to zero on `C`. This contradicts the choice of the classes.

If `G^` is hyperlinear, then so is `G`, by (d). If all finite central extensions of `G` are hyperlinear, then so is `G^`, by part 4.

## Part 6

The exact sequence `0 -> Z -> Z -> Z/n -> 0`, whose first map is multiplication by `n`, gives an exact sequence `H^2(Q; Z) -> H^2(Q; Z/n) -> H^3(Q; Z) = 0`. So every class in `H^2(Q; Z/n)` is the reduction of a class in `H^2(Q; Z)`. If `E` is the central extension of `Q` by `Z = <z>` with the second class, then `E_n` is the extension with the first one.

If all finite central extensions of `Q` are hyperlinear, then all central extensions by `Z` are, by part 4. Conversely let all central extensions of `Q` by `Z` be hyperlinear, and let `H` be a central extension of `Q` by a finite abelian group `C`. Write `C` as the direct product of cyclic groups `C_1, ..., C_r` with `r >= 1` (they may be trivial), and let `D_i` be the product of all `C_j` with `j` not `i`. The intersection of the `D_i` is trivial, so `H` is a subgroup of the product of the groups `H/D_i`. The group `H/D_i` is a central extension of `Q` by `C_i`. By the first paragraph it is a central quotient of a central extension of `Q` by `Z`, so it is hyperlinear by (d). By (a), `H` is hyperlinear. The central extensions of `Q` by `Z` are torsion-free, as in part 3.

## Part 7

By consequence 1 of `two-generator-form-of-the-hyperlinear-question`, which uses the theorem of Sandhu and Thom, there is a nontrivial torsion-free hyperbolic group `Q_0` with a finite aspherical 2-complex `K_0` and without nontrivial finite quotients. Apply the theorem on that page with `G = T = Q_0` and with `C` the class of finite groups. It gives a torsion-free hyperbolic group `Q`, not cyclic, that is generated by two elements, has no nontrivial finite quotient, and has a finite aspherical complex `K` made from two copies of `K_0`, joined at a point, by attaching `m` cells of dimension 2.

*`m >= 1`.* If `m = 0`, then `Q = Q_0 * Q_0`. The group `Q_0` is not cyclic, so by Grushko's theorem this free product needs at least four generators. But `Q` has two.

*The second Betti number.* A nontrivial finitely generated abelian group has a nontrivial finite quotient. So `H_1(Q_0; Z) = 0` and `H_1(Q; Z) = 0`. The Euler characteristics are `1 + b_2(Q_0)` and `1 + b_2(Q)`, and that of `K` is `2(1 + b_2(Q_0)) - 1 + m`. So `b_2(Q) = 2 b_2(Q_0) + m >= 1`.

*The class.* As `H_1(Q; Z) = 0`, the group `H^2(Q; Z)` is `Hom(H_2(Q; Z), Z)`, which is free abelian of rank `b_2(Q)`. Let `c` be an element of a basis, and `E` the central extension of `Q` by `Z = <z>` with the class `c`. By part 3, `E` is torsion-free and every `E_n` is hyperbolic. Let `n >= 2`. The kernel of `H^2(Q; Z) -> H^2(Q; Z/n)` is `n H^2(Q; Z)`, and `c` is not in it. So the extension `E_n -> Q` does not split.

*No torsion-free subgroup of finite index.* Let `S` be one in `E_n`. The kernel of `E_n -> Q` is finite, so `S` is mapped injectively to `Q`, and its image has finite index. A subgroup of finite index contains a normal one, and `Q` has no nontrivial finite quotient. So the image is `Q`, and the inverse map `Q -> S` splits the extension. This is a contradiction. []

Part 5 applies to `G = E_n` with `k = 1` and gives `E` back: it is the central extension of `E_n` by `<z^n>`. A subgroup of prime order of `E_n` lies in the image of `<z>`, since `Q` is torsion-free, and its preimage in `E` is infinite cyclic.

## The main example

A maximal compact subgroup of `PU(n,1)` is isomorphic to `U(n)`, so for `n >= 1` the fundamental group of `PU(n,1)` is infinite cyclic. It is the kernel of the universal covering and is central there. A torsion-free cocompact lattice `Gamma` acts freely, properly and cocompactly on complex hyperbolic space, so it is hyperbolic and torsion-free. It is infinite, since `PU(n,1)` is not compact. The preimage of `Gamma` in the universal cover is a central extension `E` of `Gamma` by this infinite cyclic group, and `E_m` is the preimage in the `m`-fold connected cover. So part 3 applies. A residually finite group is hyperlinear.

## Why this proof stops at "sofic"

Everything in part 1 holds for all three properties. The only difference is (d). For "sofic" fact (d) is false in general, by the example in part 2. For hyperbolic `Q` we do not decide whether `E_n` is sofic for all `n`, or even for one `n > 1`, if `E` and `Q` are sofic.
