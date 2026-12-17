---
rg: 2
id: when-is-the-full-p-shift-direct-prime-pf
kind: route
title: "A splitting of a full shift is a finite table, so it passes to every group with the same finite pieces; idempotents give splittings; surfaces are reduced to free groups by finite covers"
target: when-is-the-full-p-shift-direct-prime
requires: [direct-factors-of-full-shifts-over-free-groups]
---
`G` acts on `A^G` by `(gx)(h) = x(g^-1 h)`. For a subgroup `L` let `X^L` be the set of points that `L` fixes.

**(a) A splitting is a finite table.** Let `A^G = X x X'`. Put `m(z,w) = (x,y')` for `z = (x,x')` and `w = (y,y')`, and write `zw` for `m(z,w)`. Then

    zz = z,     (zw)u = zu = z(wu)     for all z, w, u in A^G.                                    (1)

Conversely, let `m` be a continuous equivariant map `A^G x A^G -> A^G` with (1). Fix a constant configuration `o`. Then `A^G` is the product of the closed invariant sets `{zo}` and `{oz}`, by `z -> (zo, oz)` with the inverse `(u,v) -> uv`: by (1), `(zo)(oz) = z`, and for `u = zo`, `v = ow` we get `uv = zw`, `(zw)o = u`, `o(zw) = v`. The second factor is a point exactly if `zw = z` for all `z, w`, and the first exactly if `zw = w` for all `z, w`.

As `m` is continuous and equivariant, there are a finite set `W` in `G` with `1` in `W` and a table `μ: A^W x A^W -> A` with

    (zw)(g) = μ( (z(gs)) for s in W, (w(gs)) for s in W ).

The identities (1) at the site `g` speak about the letters at the sites `gst`, `s, t` in `W`. All patterns occur there. So (1) is a finite list of conditions on `μ`, and the list depends only on the question which of the products `st` are equal to each other and which are equal to an element of `W`. The condition `zw = z` says that `μ(a,b) = a(1)` for all `a, b`, and `zw = w` says that `μ(a,b) = b(1)`. These two depend only on `μ`.

Now let `θ: WW -> H` be an injective map into a group `H` with `θ(st) = θ(s)θ(t)` for `s, t` in `W`. Then the same table with `θ(W)` in place of `W` splits `A^H`, and a factor over `H` is a point exactly if the same factor over `G` is one. So if the full shift over `H` is direct prime, the one over `G` is too. This proves (a). ∎

**(b) Finite `p`-groups.** Let `P` be a finite `p`-group and `[p]^P = X x X'`. Then `|X^P| |X'^P| = p`; let `|X'^P| = 1`. The other orbits in `X'` have lengths divisible by `p`, so `|X'| = 1` mod `p`. But `|X'|` divides `p^|P|`, so it is a power of `p`. So `X'` is a point. With (a) this proves (b). ∎

**(c) Idempotents.** Let `e` be an idempotent of `F_p[G]` other than 0 and 1. It acts on `[p]^G = F_p^G` from the side that commutes with the action of `G`, by a local rule. So `F_p^G` is the product of the image of `e` and the image of `1 - e`, and none of them is a point. If `c` in `G` has prime order `q`, not `p`, take `e = (1 + c + ... + c^(q-1))/q`. If `ST = 1` and `TS` is not 1 in `F_p[G]`, take `e = TS`; it is not 0, because `S(TS)T = 1`. ∎

*Periodic points.* For `e = (1 + c + ... + c^(q-1))/q` the first factor `X` is the set of the configurations that are constant on the cosets `g<c>`. So `|X^G| = p`. Let `N` be a normal subgroup of finite index that does not contain `c`. As `q` is prime, `N` meets `<c>` only in 1. So `<c>` acts freely on `G/N`, and `|X^N| = p^([G:N]/q)`. For a full shift with `m` symbols these numbers are `m` and `m^[G:N]`. So `X` is not periodically equivalent to a full shift. ∎

**(d) Surface groups.** Let `G` be the fundamental group of a closed orientable surface of genus at least 2; for genus 1 this is Meyerovitch's Theorem 3.10 for `Z^2`, and for genus 0 there is nothing to prove. Let `X` be a direct factor of `A^G`. All subgroups of finite index in `G` are groups of the same kind.

*Good steps.* Let `L' < L` be subgroups of finite index in `G`. Call the step from `L` to `L'` *good* if there is a homomorphism `f` from `L` onto a free group `F` such that `L'` contains the kernel `K` of `f`. Then

    |X^L'| = |X^L|^[L:L'].                                                                        (2)

*Proof.* `(A^G)^K` consists of the functions on `K\G`. The group `L/K = F` acts freely on `K\G`, with `[G:L]` orbits. So `(A^G)^K` is a full shift over `F`, with `|A|^[G:L]` symbols, and `X^K` is a direct factor of it. The points of `X^K` that `L'/K` fixes are those of `X^L'`. Now (2) is the theorem on free groups.

*Cyclic covers are good steps.* Let `L'` be normal in `L` with `L/L'` cyclic. The abelianization of `L` is free abelian, so the map `L -> L/L'` lifts to a homomorphism `L -> Z`. Its image is isomorphic to `Z` or trivial, and its kernel lies in `L'`. A chain of cyclic covers from `L` to `L'` also gives (2).

*Normal subgroups.* Let `N` be normal in `G` with finite quotient `S`. Among the subgroups `G_1` of `G` that a chain of cyclic covers reaches from `G`, take one whose image `S_1` in `S` is as small as possible. Then every cyclic cover `G_2` of `G_1` maps onto `S_1` too. Take one of degree `|S_1| k`. The homology class of `G_2 -> S_1` in `H_2(S_1; Z)` is `|S_1| k` times the class of `G_1 -> S_1`. As `|S_1|` annihilates `H_2(S_1; Z)`, it is 0. For large `k` the genus of `G_2` is as large as we like.

Dunfield and Thurston ([arXiv:math/0502567](https://arxiv.org/abs/math/0502567), Theorem 6.23) prove: for a finite group `Q` and all large genera, two epimorphisms from the surface group onto `Q` with the same class in `H_2(Q; Z)` differ by an automorphism of the surface group that comes from the mapping class group. (That the class alone decides after stabilization is a theorem of C. Livingston, *Stabilizing surface symmetries*, Michigan Math. J. 32 (1985), quoted there as Theorem 6.18.) One epimorphism with class 0 is the composition of the map onto the free group of a handlebody with a map from this free group onto `Q`: the genus is at least the number of generators of `Q`, and a free group has no second homology. So `G_2 -> S_1` also factors through a map of `G_2` onto a free group, and the step from `G_2` to `N_2 = N ∩ G_2` is good. So

    |X^N_2| = |X^G|^[G:N_2].

If `L'` is normal in `L` with cyclic quotient, then so is `N ∩ L'` in `N ∩ L`. So a chain of cyclic covers also leads from `N` to `N_2`, and `|X^N_2| = |X^N|^[N:N_2]`. The two equations give `|X^N| = |X^G|^[G:N]`.

*All subgroups `L` of finite index.* Let `N` be a normal subgroup of `G` of finite index inside `L`. Over `L` the shift `A^G` is a full shift with `|A|^[G:L]` symbols, and `X` is a direct factor of it. So the last statement holds for `N` in `L` and for `N` in `G`: `|X^L|^[L:N] = |X^N| = |X^G|^[G:N]`. So `|X^L| = |X^G|^[G:L]`. ∎

*Direct prime factors.* If `X^G` is a point, all points of `X` with a finite orbit are this point. As `G` is residually finite, they are dense in `X`. So `X` is a point. The numbers `|X^G|` of the factors of `[n]^G` have the product `n`. So `[n]^G` is direct prime exactly if `n` is prime, and every splitting has at most as many factors that are not points as `n` has prime factors. ∎
