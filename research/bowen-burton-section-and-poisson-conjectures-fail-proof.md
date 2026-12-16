---
rg: 2
id: bowen-burton-section-and-poisson-conjectures-fail-proof
kind: route
title: Both relations are, up to stable orbit equivalence, free actions of a residually finite group, and random colourings of finite quotients imitate them
target: bowen-burton-section-and-poisson-conjectures-fail
requires: [irrational-clock-groups-are-not-sofic, sofic-free-actions-are-soe-invariant]
---

**Notation.** `G = G_p`, `K = Z_p` its centre (compact and open), `Q = G/K = SL_3(Z) x| (Z^3 + Z^3)`, `K_i = p^i Z_p`, `E_i = G/K_i`, and `Z_i = K/K_i`, a central subgroup of order `p^i` of the discrete group `E_i`. So `E_i/Z_i = Q`. Haar measure is normalized by `vol(K) = 1`. (With another normalization the means `p^-i` below are multiplied by a constant, and so are the measures `nu`; nothing else changes.) `E_i` is the group of the matrices with `t` in `Z/p^i`; reduction modulo `p^l`, `l >= i`, of `g, x, y` gives finite quotients, and every nontrivial element of `E_i` survives in one of them for large `l`. So `E_i` is residually finite.

**What sofic means.** For a free action of a countable group `Q` on a standard probability space `(Y, mu)` that preserves `mu`, the orbit relation is sofic if and only if the action is sofic (Elek and Lippner, *Sofic equivalence relations*, [arXiv:0906.3619](https://arxiv.org/abs/0906.3619); Păunescu, [arXiv:1002.0605](https://arxiv.org/abs/1002.0605), Section 1). The action is sofic if for every finite `F < Q`, every finite measurable partition `(A_1, ..., A_r)` of `Y` and every `eps > 0` there are a finite set `V`, permutations `sigma(q)` of `V`, `q` in `F`, and a partition `(V_1, ..., V_r)` of `V`, such that
- `sigma(q) sigma(q') = sigma(qq')` on all but `eps|V|` points, if `q, q', qq'` are in `F`, and `sigma(q)` has at most `eps|V|` fixed points for `1 != q` in `F`;
- for all functions `a : F -> {1, ..., r}` the share of the intersection of the sets `sigma(q) V_a(q)`, `q` in `F`, in `V` differs from the measure of the intersection of the sets `q A_a(q)` by at most `eps`.

It is enough to check this for partitions from a family that is dense in the following sense: every finite partition can be approximated in measure by partitions of the family.

**Restriction.** Two relations are *stably equivalent* if after restriction to Borel sets of positive measure that meet almost every class they become isomorphic, with proportional measures. Soficity is the same for both (`sofic-free-actions-are-soe-invariant`, item 1, in both directions).

## Part 1: the section

`G -> L_p` is an injective homomorphism, and it is continuous. So `G` acts freely on `X = L_p` by left multiplication and preserves Haar measure `mu`. The subgroup `K` is the group of the central matrices with `g = 1`, `x = y = 0`, both in `G` and in `L_p`. Multiplication by an element `a` of `K` changes `t` to `t + a` and nothing else. So `K s ∩ S = {s}` for `s` in `S`, and `K S = X`. Since `K` is an open neighbourhood of the identity in `G`, `S` is a complete lacunary section in the sense of Bowen and Burton. With `V = K` in their formula the natural measure is `nu(A) = mu(KA)`.

The map `S -> Y = L_p/K` is a bijection which carries `nu` to Haar measure. Two points of `S` are in the same `G`-orbit if and only if their images in `Y` are in the same orbit of `Q = G/K`. So the relation is isomorphic to the orbit relation of `Q`, acting by left multiplication on the compact group `Y`, through the injective homomorphism `Q -> Y`. (`Y` consists of the triples `(g, x, y)` over `Z_p`.) This action is free. `Y` is the inverse limit of finite groups `Y_l`, reduction modulo `p^l`. The partitions into cosets of the kernels of `Y -> Y_l`, and unions of them, are dense. For such a partition take `V = Y_l'` with `l' >= l`, with `Q` acting by left multiplication, and the image partition. Then the first condition holds without errors in the multiplication, there are no fixed points for `q` in a given finite set if `l'` is large, and in the second condition both numbers are equal. So the relation is sofic. QED

## Part 2: the Poisson process

Let `Omega` be the space of locally finite subsets of `G` with the law `P` of the Poisson process of intensity Haar measure. `G` acts by `omega -> g omega` and preserves `P`.

**Step 1: the action on Omega is essentially free.** Almost surely `omega` is infinite. Suppose `g omega = omega`, `g != 1`. Choose `x` in `omega` and put `y = gx`, so `g = y x^-1` with `x != y` in `omega`. By the formula of Mecke, the expected number of pairs `x != y` in `omega` with `x, y` in a given compact set and `y x^-1 omega = omega` is an integral over `(x, y)` of the probability that `y x^-1` preserves `omega ∪ {x, y}`. For a fixed `g != 1` this probability is 0: let `C` be a subgroup `K_l` that does not contain `g` (take `C = K` if `g` is not in `K`). Then `g B` and `B` are disjoint for every coset `B = hC`, because `h^-1 g h` is not in `C`. `G` is not compact, so there are infinitely many disjoint cosets `B_1, g B_1, B_2, g B_2, ...`, away from `x, y` and `gx, gy`, `g^-1 x, g^-1 y`, and the events "`omega` has a point in `B_i` and none in `g B_i`" are independent and equally likely, with positive probability.

**Step 2: from Omega_1 to an action of Q.** `K` is compact, so `Y = Omega/K` is a standard probability space, with the image `mu` of `P`, and `Q = G/K` acts on it. The action is essentially free: if `qK omega = K omega`, then `g omega = omega` for some `g` in the coset `q`, so `g = 1`.

Let `Y_1` be the set of all `K omega` with `omega ∩ K` not empty. The map `theta : Omega_1 -> Y_1`, `omega -> K omega`, is onto. The points of `Omega_1` over `K omega` are the sets `x^-1 omega` with `x` in `omega ∩ K`. (If `1` is in `a omega` with `a` in `K`, then `a^-1` is in `omega ∩ K`.) So `theta` is finite-to-one, and by the theorem of Lusin and Novikov there is a Borel set `D` in `Omega_1` that `theta` maps bijectively onto `Y_1`. Two elements of `Omega_1` are equivalent if and only if they are in the same `G`-orbit, that is, if and only if their images in `Y` are in the same `Q`-orbit. In particular `D` meets every class of `Omega_1`, and `Y_1` meets almost every `Q`-orbit in `Y`, since almost surely `omega` is not empty.

The Palm measure is `nu(A) = E |{x in omega ∩ K : x^-1 omega in A}|`. For a Borel set `A` in `D` and almost every `omega`, the number inside is 1 if `K omega` is in `theta(A)`, and 0 otherwise: the sets `x^-1 omega`, `x` in `omega ∩ K`, are different by Step 1 and are exactly the points of `Omega_1` over `K omega`, and only one of them is in `D`. So `nu(A) = mu(theta(A))`.

Hence the relation on `(Omega_1, nu)`, restricted to `D`, is isomorphic to the orbit relation of `Q` on `Y`, restricted to `Y_1`. By the section on restriction it remains to show that the free action of `Q` on `Y` is sofic.

**Step 3: coarser pictures.** Let `N = {0, 1, 2, ...}`. For `omega` in `Omega` and `h` in `E_i = G/K_i` let `omega_i(h)` be the number of points of `omega` in the coset `h`. So `omega_i` is in `Omega_i = N^(E_i)`. Its coordinates are independent Poisson numbers of mean `p^-i`, and `E_i` acts by `(e f)(h) = f(e^-1 h)`. The map `Omega -> Omega_i` is equivariant for `G -> E_i`. As `i` grows these maps generate the Borel sets of `Omega`, since the cosets of the groups `K_i` form a basis of the topology.

Let `Y_i = Omega_i / Z_i`, with the action of `Q = E_i/Z_i`. So `Y -> Y_i` is equivariant for `Q`. *The measurable partitions of `Y` that come from some `Y_i` are dense.* Indeed, let `B` in `Omega` be invariant under `K`. The conditional probabilities of `B` given `omega_i` converge in `L^1` to the indicator function of `B`, and they are invariant under `Z_i`. So the set where they are greater than `1/2` comes from `Y_i` and approximates `B`. For partitions one takes the largest of the finitely many conditional probabilities, with a fixed rule for ties.

*Finitely many places.* Among the partitions that come from `Y_i`, those are dense whose parts are described by the numbers `f(h)`, `h` in `T`, for a finite set `T` in `E_i`. Indeed, let `B` in `Omega_i` be invariant under `Z_i`. Take a finite set `T` with `Z_i T = T` and the conditional probability of `B` given `f(h)`, `h` in `T`. It is invariant under `Z_i`, and for growing `T` it converges to the indicator function of `B`. Continue as before.

**Step 4: finite models.** Fix `i`, a finite set `F` in `Q`, and a finite partition `(A_1, ..., A_r)` of `Omega_i` whose parts are invariant under `Z_i` and described by `f(h)`, `h` in `T`, with `T = Z_i T` finite. Choose lifts `q^` in `E_i` of the elements `q` of `F`. Let `pi : E_i -> Phi` be a finite quotient, to be chosen later. Take a random function `xi : Phi -> N`, whose values are independent Poisson numbers of mean `p^-i`. For `a` in `Phi` define `f_a` in `Omega_i` by

    f_a(h) = xi(a^-1 pi(h)).

Then `(e f_a)(h) = f_a(e^-1 h) = xi(a^-1 pi(e)^-1 pi(h)) = f_(pi(e)a)(h)`, so `e f_a = f_(pi(e)a)` for all `e` in `E_i`.

Let `V = Phi/pi(Z_i)`. The group `Q` acts on `V` by `sigma(q)(a pi(Z_i)) = pi(q^) a pi(Z_i)`; this does not depend on the lift, because `pi(Z_i)` is central. Let `V_j` be the set of all classes `a pi(Z_i)` with `f_a` in `A_j`. This is well defined, because `A_j` is invariant under `Z_i`. The multiplication is exact. There are no fixed points for `1 != q` in `F` if `pi(q^)` is not in `pi(Z_i)`. This holds for a suitable `pi`, because `E_i` is residually finite and `q^ Z_i` is finite and does not contain 1.

For `a : F -> {1, ..., r}`, the class of `b` in `Phi` is in all the sets `sigma(q) V_a(q)` if and only if `f_(pi(q^)^-1 b) = q^^-1 f_b` is in `A_a(q)` for all `q` in `F`, that is, `f_b` is in `C`, the intersection of the sets `q^ A_a(q)`. The set `C` is described by the numbers `f(h)` with `h` in the finite set `T' = ` union of the `q^ T`. If `pi` is injective on `T'`, then the numbers `f_b(h)`, `h` in `T'`, are independent Poisson numbers of mean `p^-i`. So for each `b` the probability that `f_b` is in `C` is the measure of `C`. This is the measure in `Y_i` of the intersection of the sets `q A_a(q)`. The events for `b` and `b'` are independent if `b^-1 pi(T')` and `b'^-1 pi(T')` are disjoint, which fails for at most `|T'|^2` elements `b'` for each `b`. So the variance of the share of all `b` with `f_b` in `C` is at most `|T'|^2/|Phi|`. For large `Phi` there is therefore a choice of `xi` for which this share is within `eps` of the measure of `C`, for all of the finitely many functions `a` at once. The share in `V` is the same as the share in `Phi`, because all classes have the same number of elements.

So the action of `Q` on `Y` is sofic. QED

**Remark.** The proof shows more: the free action of `Q` on `Y` is a limit of actions on finite sets without any errors in the multiplication.
