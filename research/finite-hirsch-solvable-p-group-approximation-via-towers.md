---
rg: 2
id: finite-hirsch-solvable-p-group-approximation-via-towers
kind: route
title: Descend by elementary abelian p-quotients until an infinite cyclic quotient or an abelian subgroup appears, and climb back by wreath products
target: finite-hirsch-solvable-p-group-approximation
requires:
  - finite-groups-approximable-by-p-or-nilpotent-groups
---

"Property (P)" means: every finitely generated nonabelian subgroup maps onto `Z/p`. "Property (P+)" means: every finitely generated
nontrivial subgroup maps onto `Z/p`. Both pass to subgroups.

## Necessity

If `G` is in `A_p`, (P) holds by item 1 of `finite-groups-approximable-by-p-or-nilpotent-groups`. Let `G` be in `S_p`. The Hamming length shows that `G` is
in `A_p`, so (P) holds. A nontrivial finitely generated abelian group without a homomorphism onto `Z/p` is finite of order prime to `p`, so it has
an element `g` of prime order `r != p`. In a `p`-group of permutations a point fixed by `phi(g)^r` lies in a `phi(g)`-cycle of length dividing `r`
and equal to a power of `p`, so it is fixed by `phi(g)`. For good approximations `phi(g)^r` fixes almost all points, and `phi(g)` almost none. This is a
contradiction, so (P+) holds.

## Normalization and closure

*Normalization.* If `G` is in `A_p`, then for every finite `S` and `eps > 0` there is a model with `l <= 1` and `l(phi(g)) = 1` for all `g != 1` in `S`. Indeed
let `delta` be the minimum of `delta_g` over `g != 1` in `S`, take a model for `eps delta`, and replace `l` by `min(1, l/delta)`.

*Unions.* `A_p` and `S_p` are defined by finite subsets, and after normalization the constants `delta_g = 1` do not depend on the subgroup. So a countable group is in one of them iff all its finitely generated subgroups are.

**Lemma A.** *Let `N` be a normal subgroup of `G` with `G/N = Q` a finite `p`-group. If `N` is in `A_p`, so is `G`. If `N` is in `S_p`, so is `G`.*

*Proof.* Choose representatives `s_q`, `q` in `Q`. For `g` in `G` with image `h` put `f_g(q) = s_q^(-1) g s_(h^(-1)q)`, which is in `N`. Then
`f_(gg')(q) = f_g(q) f_(g')(h^(-1)q)`, so `g -> (f_g, h)` is a homomorphism to `N^Q x| Q`. Let `phi : N -> P` be a model for a large finite set.
Put `Phi(g) = (phi o f_g, h)` in the `p`-group `P^Q x| Q`. In the first case let `L(f,h) = 1` if `h != 1`, and `L(f,1) = max_q l(f(q))`, with `l <= 1`. This is a
conjugation-invariant length. The defect of `Phi` at `g, g'` lies in the base, and its coordinates are conjugates of defects of `phi`. If `g` is not in `N`,
`L(Phi(g)) = 1`. If `g != 1` is in `N`, all `f_g(q) = s_q^(-1) g s_q` are nontrivial, so `L(Phi(g)) = 1`. In the second case `P` acts on `X`, and `P^Q x| Q` acts on
`Q x X` by `(f,h)(q,x) = (hq, f(hq)x)`. The same formulas show that `Phi` is a sofic approximation: `Phi(g)` moves every point if `g` is not in
`N`, and almost every point if `g != 1` is in `N`. QED

**Lemma B.** *Let `N` be a normal subgroup of `G` with `G/N` infinite cyclic. If `N` is in `A_p`, so is `G`. If `N` is in `S_p`, so is `G`.*

*Proof.* `G = N x| <t>`. Let `tau(m) = t m t^(-1)`. Let the finite set `F` consist of elements `m t^j` with `m` in a finite set and `|j| <= J`. Let
`n = p^k > J` be so large that `J/n < eps/2`, and let `phi : N -> P` be a model with constant `eps_0 < eps/2` for the finite set of all `tau^(-i)(m)`,
`tau^(-i+j)(m_1)` and their products that occur below. Put
`Phi(m t^j) = (f, j)` in `P^(Z/n) x| Z/n`, where `f(i) = phi(tau^(-i)(m))` for `0 <= i < n`. The product is
`(f,j)(f_1,j_1) = (f . f_1(. - j), j + j_1)`. For `g = m t^j` and `h = m_1 t^(j_1)` the elements `Phi(g)Phi(h)` and `Phi(gh)` have the same second component. In
coordinate `i` the first components are `phi(tau^(-i)(m)) phi(tau^(-i')(m_1))`, with `i'` the residue of `i - j` in `{0,...,n-1}`, and
`phi(tau^(-i)(m) tau^(-i+j)(m_1))`. If `0 <= i - j < n`, then `i' = i - j`, and they differ by a defect of `phi`. This fails for at most `J` values of `i`. In the first
case take `l <= 1` normalized, and let `L(f,j) = 1` for `j != 0` and `L(f,0) = (1/n) sum_i l(f(i))`. This is a conjugation-invariant length. The defects are at most
`J/n + eps_0`. `L(Phi(m t^j)) = 1` if `0 < |j| <= J`. If `j = 0` and `m != 1`, all `tau^(-i)(m)` are nontrivial, and `L(Phi(m)) = 1`. In the second case let the group act on
`Z/n x X` by `(f,j)(i,x) = (i+j, f(i+j)x)`. The same count gives a sofic approximation. QED

In both lemmas `L` is subadditive because `l <= 1`: if `(f,h)(f',h')` lies in the base and `h != 1`, then both factors have length `1`. It is conjugation
invariant because conjugation by the base conjugates each coordinate and conjugation by the top group permutes the coordinates.

**Lemma C.** *A finitely generated abelian group is in `A_p`. If it has (P+), it is in `S_p`.*

*Proof.* It embeds in a torus `T^m`. The elements of `p`-power order are dense in the torus. Take a bi-invariant metric on the torus and move the images of
the elements of a finite set to nearby elements of `p`-power order. With (P+) the group has no torsion prime to `p`, so it is `Z^a x Q` with `Q` a finite
`p`-group. It acts on `(Z/p^k)^a x Q` by translations, and for large `k` the nontrivial elements of a finite set have no fixed points. QED

## Sufficiency

Let `G` be countable, virtually solvable, of finite Hirsch length `h(G)`, with (P). We show that `G` is in `A_p` by induction on `h(G)`. With (P+) instead of
(P) the same argument gives `S_p`. We may assume that `G` is finitely generated: its finitely generated subgroups have (P) and Hirsch length at most
`h(G)`.

Let `G_0 = G`, and let `G_(i+1)` be the intersection of the kernels of all homomorphisms `G_i -> Z/p`. Each `G_i` is finitely generated and characteristic in
`G`, and `G/G_i` is a finite `p`-group.

*Case 1: some `G_i` is abelian.* Then `G_i` is in `A_p` (or `S_p`) by Lemma C, and `G` is by Lemma A.

*Case 2: no `G_i` is abelian.* By (P) every `G_i` maps onto `Z/p`, so the `G_i` decrease strictly. The group `Ghat = lim G/G_i` is an infinite pro-`p` group.
Let `S` be a solvable subgroup of finite index in `G`. The closure `V_0` of the image of `S` in `Ghat` is solvable, closed and of finite index, so it is
open.

Some open subgroup `V` of `Ghat` has infinite abelianization `V / cl[V,V]`. Otherwise the closed derived series of `V_0` would consist of open subgroups. It
reaches `1`, so `1` would be open and `Ghat` finite.

Let `H` be the preimage of `V` in `G`. It has finite index, and its image is dense in `V`. So `H/[H,H]` has dense image in an infinite compact group, and it
is infinite. As `H` is finitely generated, it maps onto `Z`. The kernels of `Ghat -> G/G_i` form a basis of neighbourhoods of `1`, so `H` contains `G_i` for some
`i`. `G_i` has finite index in `H`, so its image in `Z` is nontrivial, and `M = G_i` maps onto `Z`.

Let `N` be the kernel of `M -> Z`. Then `h(N) = h(M) - 1 = h(G) - 1`, and `N` has (P). By induction `N` is in `A_p`. By Lemma B `M` is in `A_p`, and by Lemma A
`G` is in `A_p`.

If `h(G) = 0`, case 2 cannot occur, because it produces a subgroup that maps onto `Z`. So the induction starts. QED

## Examples

*Torsion-free abelian factors.* Intersect the series with a nontrivial subgroup `B`. The first nontrivial quotient of `B` is a finitely generated
torsion-free abelian group, if `B` is finitely generated, so `B` maps onto `Z`. So (P+) holds for every `p`.

*Infinite dihedral group.* Its abelianization is a `2`-group, so (P) fails for odd `p`. Its nonabelian subgroups are infinite dihedral, so (P) holds for
`p = 2`.

*Hantzsche--Wendt group `W`.* It is torsion-free, with translation lattice `Z^3`, holonomy `(Z/2)^2` and abelianization `(Z/4)^2`. So (P) fails for odd `p`.
Let `p = 2`, and let `B` be a nontrivial subgroup. `B` is a torsion-free crystallographic group of dimension at most `3` whose holonomy is a quotient of a
subgroup of `(Z/2)^2`, an elementary abelian `2`-group. If the holonomy is nontrivial, `B` maps onto `Z/2`. Otherwise `B` is free abelian. So (P+) holds for `p = 2`, and `W` is even in `S_2`.

*Quotient of Abels' group.* Let `A` be Abels' group over `Z[1/p]`, with diagonal entries `(1, p^m, p^n, 1)`, `Z(A) = z(Z[1/p])`, and `Gamma = A/z(Z)`. Then `Gamma` is solvable of finite Hirsch length. The group `A/Z(A)` has a
series with factors `Z` or `Z[1/p]`, so by the first example each of its nontrivial finitely generated subgroups maps onto `Z`. The kernel of `Gamma -> A/Z(A)` is
`Z[1/p]/Z`, a central group in which every finitely generated subgroup is a cyclic `p`-group. Let `B` be a nontrivial finitely generated subgroup of `Gamma`. If its image in `A/Z(A)` is
nontrivial, `B` maps onto `Z`. Otherwise `B` is a nontrivial cyclic `p`-group, which is abelian and maps onto `Z/p`. So `Gamma` has (P) for every prime `q` and
(P+) for the prime `p`.
