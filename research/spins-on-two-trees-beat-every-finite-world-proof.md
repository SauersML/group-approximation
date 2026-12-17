---
rg: 2
id: spins-on-two-trees-beat-every-finite-world-proof
kind: route
title: Separate an invariant measure from the convex set of finite worlds, then code balls as spins
target: spins-on-two-trees-beat-every-finite-world
requires:
  - f2xf2-lacks-kechris-property-md
---

For a finite set `K` let `M(K)` be the compact convex set of translation-invariant probability measures on `K^G`, where `(g.x)(u) = x(g^(-1)u)`. For a finite
right `G`-set `V` and `x : V -> K` let `m(V,x)` be the law of `u -> x(vu)` for uniform `v` in `V`. It is in `M(K)`. Let `P(K)` be the closure of all `m(V,x)`.

**Step 1: `P(K)` is convex.** For pairs `(V,x)`, `(W,y)` and natural numbers `p`, `q` take `p|W|` copies of `V` and `q|V|` copies of `W`. The disjoint union has law
`(p m(V,x) + q m(W,y))/(p+q)`. So all rational mixtures are there.

**Step 2: some `K` has `P(K) != M(K)`.** Suppose `P(K) = M(K)` for all `K`. Let `G` act on `(X,mu)` preserving `mu`, let `A_1,...,A_k` be a partition and `F` a finite
subset of `G`. Name the parts of the partition as spin values. The law of `u -> (the part of u^(-1).z)`, `z` in `X` random, is in `M({1,...,k})`, so it is a limit of laws
`m(V,x)`. Turn the right action on `V` into a left one by `g.v = vg^(-1)`. Then the numbers `mu(g.A_i n A_j)`, `g` in `F`, are limits of the same numbers for the
partition of `V` into the level sets of `x`. This says that every p.m.p. action is weakly contained in the class of finite actions (the finite action may depend on the partition, on `F` and on the error), which is false for `G = F_2 x F_2` by the required claim.

**Step 3: a rule of finite range.** Take `mu` in `M(K)` outside `P(K)`. By Hahn-Banach there is a continuous function on `K^G` whose `mu`-integral is smaller than its
integrals over `P(K)` by a fixed amount. Functions that depend on finitely many coordinates are uniformly dense, so there are a finite `D` in `G`, a function `f` of `x|_D`, and
`delta > 0` with `mu(f) <= m(f) - delta` for all `m` in `P(K)`. Let `c` be the infimum of `m(f)` over `P(K)`.

**Step 4: nearest neighbours.** Let `S` be the generators with their inverses, and `B` the ball of radius `R` in the word metric, with `D` inside `B`. New spin values are the
maps `y : B -> K`. An edge is a pair `(v,s)`, `s` in `S`; `(v,s)` and `(vs,s^(-1))` count separately. Call the edge from `v` to `vs` *bad* for `y : V -> K^B` if `y_v(b) != y_{vs}(b')` for some `b`, `b'` in `B` with `b = sb'`. Put

`h = f(y_v restricted to D) + J * (number of s in S with a bad edge from v to vs)`, `J = 2 |f| |D| R`, `|f|` the supremum norm.

*The infinite system.* If `x` has law `mu` and `y_u(b) = x(ub)`, no edge is bad. The law of `y` is translation-invariant, because `y_(g^(-1)u)(b) = (g.x)(ub)`. So `e(h) <= mu(f) <= c - delta`.

*Finite worlds.* Let `y : V -> K^B` have `N` bad edges, and put `x(v) = y_v(1)`. For each `b` in `D` fix a shortest word `b = s_1...s_m`, `m <= R`. If no edge on the path
`v, vs_1, ..., vb` is bad, then `y_v(b) = y_{vs_1}(s_2...s_m) = ... = y_{vb}(1) = x(vb)`; all the elements that occur are in `B`. For fixed `b` and fixed position on the path,
different `v` give different edges, so at most `|D| R N` points `v` have a bad edge on one of their paths. At all other points `f(y_v|_D) = f(x(v.)|_D)`. Hence the total energy is at least
`|V| c - 2|f| |D| R N + J N = |V| c`. So `e_fin(h) >= c >= e(h) + delta`. The set of spin values of the theorem is `K^B`, for which we write `K` again.

**Complement 1.** `e` and `e_fin` are infima of averages of `h`, so each changes by at most `|h - h'|`. The gap for `h'` is at least `delta - 2 delta/4 = delta/2`.

**Complement 2.** For a diagonal `h` the energy of a state on the matrices over `V` depends only on its diagonal. That is a probability measure on the maps `x : V -> K`, and each `x` has
energy per site at least `e_fin(h)`.

**Complement 3.** Let `H = F_2 x F_2` be a subgroup of a finitely generated group `G`, and let `mu`, `f`, `D`, `delta` be as in step 3 for `H`. Write `G` as the disjoint union of cosets `t_i H`. Take
independent maps `x_i` of law `mu` and put `x(t_i u) = x_i(u)`. Left translation by `g` maps `t_i H` to some `t_j H` by `t_i u -> t_j wu` with `w` in `H`, and `mu` is `H`-invariant. So the law of `x` is
`G`-invariant. The rule `f`, read at the sites `gD`, has the same mean as under `mu`. A finite `G`-set is a finite `H`-set, so its energies are at least `c`. Hence the gap is at least `delta`.

The group `pi_1(M)` contains free groups of rank 2, so `pi_1(M) x pi_1(M)` contains `F_2 x F_2`. Its transitive finite sets are the fibres of the finite connected coverings of `M x M`.

**The sentence on amenable groups.** For these, `P(K) = M(K)`: residually finite amenable groups have property MD (Kechris). This is not used in the proof.
