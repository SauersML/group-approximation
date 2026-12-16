---
rg: 2
id: central-quotients-carry-no-balanced-system-proof
kind: route
title: Make the center uniquely divisible, lift the finite subgroups uniquely, and use that the enlarged group is still sofic
target: central-quotients-of-sofic-groups-carry-no-balanced-system
requires: [local-group-systems-obstruct-rank-models, sofic-quotients-by-finite-normal-subgroups-are-sofic, elek-szabo-sofic-permanence, amenable-quotient-preserves-metric-approximability]
---

## Part 1

**Step 1: no torsion in the center.** Let `C_t` be the torsion subgroup of `C`. It is an increasing union of finite subgroups `C_i`, which are central in `Lambda`. Each `Lambda/C_i` is sofic, and `Lambda/C_t` is their direct limit, so it is sofic. `C/C_t` is
torsion-free. Replace `(Lambda, C)` by `(Lambda/C_t, C/C_t)`; the quotient `Y` is the same group.

**Step 2: a divisible center.** Let `D` be the tensor product of `C` with the rational numbers. It is a countable rational vector space, and it contains `C`, because `C` is torsion-free. Let

`E = (Lambda x D) / {(c, c^-1) : c in C}`.

`Lambda` and `D` embed in `E`, `D` is central in `E`, `Lambda` is normal in `E` with `E/Lambda = D/C` abelian, and `E/D = Lambda/C`. So `E` is an extension of the sofic group `Lambda` with amenable quotient, hence sofic.

**Step 3: unique lifts.** Let `B` be a finite subgroup of `E/D`. Multiplication by `|B|` is an automorphism of `D`, and it kills `H^i(B, D)` for `i = 1, 2`, with trivial action. So these groups vanish. The preimage of `B` in `E` is a central extension of `B` by `D`. It
therefore splits, and two splittings differ by a homomorphism from `B` to `D`, which is trivial. So there is exactly one lift `s_B`. The restriction of `s_B` to a subgroup `B'` is a lift of `B'`, so it is `s_(B')`.

## Part 2

Let `theta_v : A -> Lambda/C` be a realization, `A = (Z/l)^2`. The images of the finitely many `theta_v` generate a finitely generated subgroup. Replace `Lambda` by a finitely generated subgroup that maps onto it, and `C` by its intersection with this subgroup. So
`Lambda` is countable, and part 1 gives `E` and the lifts `s_B`. Put `theta'_v = s_(theta_v(A)) theta_v`, an injective homomorphism from `A` to `E`. Let `v, w` be in `f`, and let `B'` be the common image of `theta_v i_(v,f) = theta_w i_(w,f)`. It is a subgroup of
`theta_v(A)` and of `theta_w(A)`, so

`theta'_v i_(v,f) = s_(B') theta_v i_(v,f) = s_(B') theta_w i_(w,f) = theta'_w i_(w,f)`.

So the `theta'_v` are a realization in the sofic group `E`. This contradicts part 1 of the first requirement.

## Part 3

Reduce to a countable `Lambda` as in part 2. Leave out Step 1 and take for `D` a divisible hull of `C`, which is countable. Every nontrivial subgroup of `D` meets `C` nontrivially, so `D` has no element of order `l`, and `x -> x^l` is an automorphism of the divisible group `D`. So Step 3 works for
all finite `l`-subgroups `B`, and these are the only ones that the construction in part 2 uses. It remains to see that `E` is linear sofic over the same field `K`. This is the fourth requirement; here is a direct argument, which works over every field. (Stolz, arXiv:1309.7830, Theorem 5.3, is the general statement over every field.)

Every nontrivial element of `D` has a nontrivial power in `C`, so `D/C` is a torsion abelian group. Let `S` be a finite subset of `E`. Its image in `E/Lambda = D/C` generates a finite subgroup `F`. Choose representatives `r_x` in `D` of the elements `x` of `F`, with `r_1 = 1`.
For `g` in `E` with image `g'` in `F`, the element `a(g, x) = g r_x r_(g'x)^-1` is in `Lambda`, and `a(g, h'x) a(h, x) = a(gh, x)`, because the `r_x` are central. Fix an embedding of `Lambda` in a rank ultraproduct over `K`, and let `delta(g) > 0` be the rank distance
of the image of `g != 1` in `Lambda` from `1`. Let `eps > 0`. Now choose from this embedding a map `phi : Lambda -> GL(V)` that is multiplicative up to normalized rank `eps` on the finite set of all `a(g, x)` with `g` in `S` or in `SS` and `x` in `F`, and with
`phi(g)` at distance at least `delta(g)/2` from `1` for `g != 1` in `S` and in `Lambda`. Let `rho(g)` act on the direct sum of copies `V_x` of `V`, `x` in `F`, by mapping `V_x` to `V_(g'x)` through `phi(a(g, x))`. This is an invertible matrix.

- *Multiplicativity.* On `V_x` the matrices `rho(g) rho(h)` and `rho(gh)` differ by the error of `phi` at the pair `a(g, h'x), a(h, x)`. So the normalized rank of `rho(g) rho(h) - rho(gh)` is at most `eps`, for `g, h` in `S`.
- *Separation, `g` in `Lambda`.* Then `g' = 1` and `a(g, x) = g`. So `rho(g)` is a sum of copies of `phi(g)`, with the same normalized rank distance from `1`, at least `delta(g)/2`. This bound depends only on `g`.
- *Separation, `g` not in `Lambda`.* Then `x -> g'x` has no fixed point in `F`. A vector fixed by `rho(g)` is determined by its component at one point of each cycle, and all cycles have length at least `2`. So the rank distance from `1` is at least `1/2`.

`E` is countable. Let `S` run through an increasing sequence of finite sets with union `E`, and let `eps` tend to `0`. The maps `rho` then define a homomorphism from `E` to a rank ultraproduct over `K`, and it is injective by the two separation bounds. As in part 2, `E` would contain a realization, against part 1 of the first requirement.

## The consequence

The group of Theorem A is `K_0(Z[1/2])/z(Z)`, that of Remark 2.3 is `K_0(Z[1/q])/z(Z)` for a prime `q`. A nonzero element of `Z[1/q]` is divisible by only finitely many primes, so reduction modulo the primes other than `q` shows that `K_0(Z[1/q])` is residually finite. The groups of Theorem C are quotients of
`Sp(V) x| H(V)`, `V` a rational vector space of dimension `2n`, which is linear over the rational numbers, by the integers in the center; its finitely generated subgroups are residually finite by Malcev's theorem, so it is a direct limit of sofic groups. Residually finite groups are sofic, since they embed in products of finite groups. In all cases the big group is sofic and the kernel is central.
