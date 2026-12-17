---
rg: 2
id: priced-orbit-equivalence-is-not-classifiable-proof
kind: route
title: "One random rule for all trees: the new types of a node and of its parent decide the old type of the node, and an orbit equivalence can only match nodes with nodes"
target: priced-orbit-equivalence-is-not-classifiable
requires: []
---

**Conventions.** `φ` is nondecreasing and unbounded, and `φ_j(t) = φ(t/j)`. Trees are rooted; `t^-` is the parent of the node `t`, and `t^- = *` for the root. A *subtree* contains the root and with each node its parent. `[a] = {0, ..., a-1}`. If `f, g` are maps from `[a]` to a finite set, `dist(f, g)` is the total variation distance of the laws of `f(c)` and `g(c)` for uniform `c`. We always write `j = i + 1`.

## 1. A random rule

Let `I` be a large number; the levels are `i = I, I+1, ...`. Put `n_I = 2^(I^2)`, `n_j = n_i^(i+2)`, `δ_i = 2^(-i)`, `a_i = δ_i n_i`. All these are powers of 2. Let `Y_i` be a set with `n_i` elements and `Y_i* = Y_i ∪ {*}`. A *rule* of level `i` is a map `R: Y_j × Y_j* × [2a_i] -> Y_i` such that `y -> R(y, y'; c)` takes every value equally often, for all `y'` and `c`. For `p` in `Y_j × Y_j*` we write `R(p; c)`. For a finite tree `U` and `k` in `Y_j^U` let `R_U(k; c)` be the element of `Y_i^U` with the coordinates `R(k_u, k_(u^-); c)`.

**Lemma 1.** *If `I` is large, then for every `i >= I` there is a rule `R = R_i` with the following properties.*

- **(R1)** *Let `p, p'` be in `Y_j × Y_j*`, equal or not. For at most `40 δ_i a_i` of the `c` there is a `c'` with `R(p'; c') = R(p; c)` and `(p', c') != (p, c)`. In particular, if `p != p'`, then on `[a_i]` we have `dist(R(p; ·), R(p'; ·)) >= 1 - 40 δ_i`.*
- **(R2)** *For `c != c'` and all `y', v, v'` there are at most `(1 + δ_i) n_j/n_i^2` elements `y` with `R(y, y'; c) = v` and `R(y, y'; c') = v'`.*
- **(R3)** *Let `U` be a tree with at most `i` nodes and `F: Y_i^U -> Y_i` a map. Suppose that for uniform `z` the law of `F(z)` has distance at most `1/100` from the uniform one, and that `F(z) != z_u` with probability more than `1/10`, for every `u`. Then for more than one percent of the `k` in `Y_j^U` there is no `p` with `dist(F∘R_U(k; ·), R(p; ·)) <= 1/100` on `[a_i]`.*

*Proof.* Let `n = n_i`, `m = n_j`, `a = a_i`, `δ = δ_i`. Choose the maps `R(·, y'; c)` independently, each uniformly among all maps `Y_j -> Y_i` that take every value equally often. If `Π` is a set of `M <= m/2` elements `p`, and `C` a set of numbers `c`, then the law of the values `R(p; c)`, `p` in `Π`, `c` in `C`, has at most the density

    (1 - M/m)^(-M|C|)  <=  exp(2 M^2 |C|/m)                                          (1.1)

with respect to independent uniform values.

*(R1)* The density for `p, p'` is at most 2. So let the values be independent and uniform. If `p != p'`, then, given the `R(p'; c')`, each `R(p; c)` is among them with probability at most `2a/n = 2δ`. If `p = p'`, choose the values `R(p; c)` one after the other; each is equal to an earlier one with probability at most `2δ`. Do the same from the other end for the later ones. A sum of `2a` independent events of probability `2δ` is at least `20δa` with probability at most `(e/5)^(20δa) <= e^(-12δa)`. So (R1) fails for `p, p'` with probability at most `4 e^(-12δa)`. There are at most `m^5` pairs, and `δa = 4^(-i) n` is much larger than `log m = (i+2) log n`.

*(R2)* For fixed `c, c', y', v, v'` the number of `y` has a hypergeometric law with mean `m/n^2 = n^i`. It is larger than `(1 + δ) n^i` with probability at most `exp(-δ^2 n^i/3)`. There are at most `n^(5i+20)` cases.

*(R3)* Here only `c` in `[a]` are used. Let `d = |U| <= i`, `L = 10^5 (d+1)`, and `K` the integer part of `m/(L(d+1))`. A *family* consists of `K` elements `k^1, ..., k^K` of `Y_j^U` such that all their `Kd` coordinates are different. Suppose that (R3) fails for `F`. Then at least 99 percent of all `k` are *good*: there is a `p` with `dist(F∘R_U(k; ·), R(p; ·)) <= 1/100`. The members of a random family are uniformly distributed among the `k` with different coordinates, and all but the fraction `d^2/m` of the `k` are of this kind. So there is a family with at least `K/2` good members. For each good `κ` choose such a `p_κ`. Let `O_κ` be the set of the `d` pairs `(k^κ_u, k^κ_(u^-))`. These sets are disjoint. Draw an arrow from `κ` to `κ'` if `κ' != κ` and `p_κ` is in `O_κ'`. At most one arrow leaves each `κ`, so the good `κ` can be coloured with 3 colours such that no arrow joins two of the same colour. So there is a set `J` of `g = ⌈K/6⌉` good `κ` without arrows among them.

Now fix `U`, `F`, the family, `J`, and the `p_κ`, `κ` in `J`. We bound the probability that `dist(F∘R_U(k^κ; ·), R(p_κ; ·)) <= 1/100` for all `κ` in `J`. Only `M <= g(d+1) <= m/L` pairs are involved. By (1.1) the density with respect to independent uniform values is at most `exp(2 g (d+1) a/L) = exp(2 · 10^(-5) g a)`. So let all values be independent and uniform. Fix the values at the `p_κ` that are not in any `O_κ'`, `κ'` in `J`. Then the `g` events are independent. We show that each has probability at most `2 exp(-10^(-4) a)`. Write `z(c) = R_U(k^κ; c)`; these are `a` independent uniform elements of `Y_i^U`.

- *`p_κ` is not in `O_κ`.* Then `R(p_κ; [a])` is a fixed set of at most `δn` elements. Each `F(z(c))` is in it with probability at most `δ + 1/100 <= 1/50`. The event says that this happens for at least `99a/100` of the `c`. The probability is at most `2^a 50^(-99a/100) <= e^(-3a)`.
- *`p_κ = (k^κ_u, k^κ_(u^-))`.* Then `R(p_κ; c) = z_u(c)`. Let `B` be the set of the `c` with `F(z(c)) != z_u(c)`, and let `W` be the sum over all `v` in `Y_i` of `min( #{c in B : F(z(c)) = v}, #{c : z_u(c) = v} )`. The event implies `|B| - a/100 <= W`. By Hoeffding's inequality `|B| <= a/20` has probability at most `exp(-a/200)`. In the other case `W >= a/25`. But `W` is at most the number of the `c` in `B` for which there is a `c'` with `z_u(c') = F(z(c))`; here `c' != c`, so `z_u(c')` is independent of `z(c)`. So the mean of `W` is at most `a · a/n = δa <= a/100`. If one `z(c)` is changed, `W` changes by at most 4. By McDiarmid's inequality `W >= a/25` has probability at most `exp(-2 (3a/100)^2/(16 a)) <= exp(-10^(-4) a)`.

There are at most `d^d` trees, `n^(n^d)` maps `F`, and `m^((d+4)K)` choices of the family, `J` and the `p_κ`. So (R3) fails with probability at most

    sum over d <= i of  exp( d log d + n^d log n + (d+4) K log m + g - 8 · 10^(-5) g a ).

Here `g >= K/6`, `a = 2^(-i) n` is much larger than `(i+4) log m = (i+4)(i+2) log n`, and `K a` is much larger than `n^i log n`, since `m = n^(i+2)`. So this is small. ∎

We fix `I` and the rules `R_i` once and for all. They do not depend on `φ` or on a tree.

## 2. The transformation of a tree

Let `1 = H_I | Q_(I+1) | H_(I+1) | Q_(I+2) | ...` be powers of 2, with `a_i H_i | Q_j`. An *order of level `i`* is a function `c_i: Z -> [2a_i]` that is constant on the intervals `[r H_i, (r+1) H_i)`, has the period `Q_j`, and takes on each period exactly `a_i` values, each equally often. Let `C_i` be the set of these values. We assume that at most `a_i/1000` of them are not in `[a_i]`. The *standard order* is: `c_i(x)` is the integer part of `x/H_i`, modulo `a_i`. For the first theorem only the standard order is needed, with `Q_j = a_i H_i`.

Let `O` be the dyadic odometer, that is `x -> x + 1` on the 2-adic integers. `c_i(x)` makes sense for 2-adic `x`, since it depends only on `x mod Q_j`.

Let `A` be a countable tree and `c = (c_i)` a sequence of orders. `X_A` is the set of all `(x, (y_t^i))`, `x` a 2-adic integer, `y_t^i` in `Y_i` for `i >= I` and nodes `t`, with

    y_t^i  =  R_i( y_t^j, y_(t^-)^j ; c_i(x) )        for all i and t.                    (2.1)

There is a unique probability measure `μ_A` on `X_A` for which `x mod H_i` and all `y_t^i`, `t` in `A`, are independent and uniform, for every `i`. To see that these laws are consistent, let the `y_t^j` be independent and uniform, and look at a finite subtree. Remove its leaves one after the other: given `x` and all the other coordinates of level `j`, the coordinate `y_t^i` of a leaf `t` is uniform, since `R_i` is a rule.

A *block of level `i`* is a set of `H_i` consecutive points `x` that starts at a multiple of `H_i`, with fixed `y_t^i` for all `t`. By (2.1) these determine all `y_t^(i')`, `i' <= i`, on the block. `T_(A,c)` moves `x` to `x + 1` and leaves `y_t^i` unchanged for all large `i`. This makes sense for almost every point, since `x` and `x + 1` lie in the same block of level `i` for all large `i`. `T_(A,c)` preserves `μ_A`, and it is an extension of `O`. We write `T_A` if all orders are standard.

**Isomorphic trees give isomorphic transformations.** Rename the coordinates `y_t^i`. The coordinate `x` is not changed.

**The map `(A, c) -> T_(A,c)` is Borel.** Here the set of nodes is the set of all natural numbers. A tree is a map "parent" for which every node reaches the root after finitely many steps. These trees form a standard Borel space. Given level `i` and `x`, one gets level `j` by choosing `y_t^j`, first for the root and then along the tree, uniformly among the `n_j/n_i` solutions of (2.1). So `X_A` is identified with one fixed product space with a fixed product measure, and there `T_(A,c)(p)` is a Borel function of `A`, `c` and the point `p`. By Fubini's theorem the measure of `E ∩ T_(A,c)^(-1) F` is a Borel function of `A` and `c`, for all Borel sets `E, F`. This is what "Borel" means here.

**`T_(A,c)` is ergodic.** Let `U` be a finite subtree and `f` a function on `Y_i^U` with `|f| <= 1` and mean 0. For `k` in `Y_j^U` let `(P_i f)(k)` be the mean of `f(R_U(k; c))` over `c` in `C_i`. This is the mean of `f` over a block of level `j` with types `k`. Let `k` be uniform. For `c != c'` the law of `(R_U(k; c), R_U(k; c'))` has at most the density `(1 + δ_i)^|U|`, by (R2), removing leaves as above. So `∫ |P_i f|^2 <= 1/a_i + 2((1 + δ_i)^|U| - 1) -> 0` for `i -> ∞`. Now let `h` be a function of `x mod H_i` and the `y_t^i`, `t` in `U`, for one fixed `i`. The means `A_q h` of `h` over blocks of level `q > i` are bounded functions of the `y_t^q`, `t` in `U`, with the mean `∫ h`, and `A_(q+1) h = P_q A_q h`. So `A_q h -> ∫ h` in `L^2`. If `E` is an invariant set, then `∫_E h = ∫_E A_q h -> μ(E) ∫ h`. Such `h` are dense in `L^2`. So `μ(E)` is 0 or 1.

**`T_(A,c)` has entropy 0,** if `log n_j <= 4^(-j) H_j` for all `j`. Consider the partition by `x mod H_i` and the `y_t^i`, `t` in `U`. A piece of an orbit of length `H_j` is covered by two blocks of level `j`. So there are at most `H_j n_j^(2|U|)` names of this length.

**The choice of the numbers.** Put `v_I = 1`. When `H_i` and `Q_j` are chosen, choose one after the other a number `v_j`, a number `D_j`, and `H_j`; here `v_j` is a power of 2 and a multiple of `Q_j`, and `H_j` is a power of 2 and a multiple of `v_j`:

    Q_j/φ_j(√v_j) <= 4^(-j),   3 Q_j/√v_j <= 4^(-j),   v_j/φ_j(D_j) <= 4^(-j),   v_j D_j <= 4^(-j) H_j,   log n_j <= 4^(-j) H_j.

These numbers depend only on `φ` and on the choice of the `Q_j`. We have `v_i | H_i | Q_j | v_j`.

## 3. Two transformations, one set of orbits

Let `A`, `B` be trees and `c`, `ĉ` sequences of orders, for the same numbers `H_i`, `Q_i`, `v_i`. Suppose that `T = T_(A,c)` and `T̂ = T_(B,ĉ)` are `φ`-integrably orbit equivalent. We think of one space `(X, μ)` with `T x = T̂^(α(x)) x` and `T̂ x = T^(β(x)) x`, and numbers `C`, `K` with `∫ φ(|α|/C) + ∫ φ(|β|/C) <= K`. The coordinates of a point for `T` are `x` and `y_t^i`, `t` in `A`; those for `T̂` are `x̂` and `ŷ_u^i`, `u` in `B`. We write `c_i(x)` and `ĉ_i(x̂)`.

A *tile of level `i`* is a set of `v_i` points `z, T̂z, ..., T̂^(v_i - 1) z` with `x̂(z)` divisible by `v_i`. So a tile of level `j` is a disjoint union of tiles of level `i`. It lies in one block of `T̂` of level `j`, and it consists of whole periods of `ĉ_i`. *Blocks* are from now on blocks of `T`.

Let `Z_j` be the union of the tiles `V` of level `j` such that `V` is not contained in one block of level `j`, or such that the law of `c_i(x)` for a uniform point of `V` has distance more than `2^(-j)` from the uniform law on `C_i`.

**Lemma 2.** `μ(Z_j) <= (2K + 3) 2^(-j)` for `j >= C`, `j > I`.

*Proof.* We have `μ(|α| > s), μ(|β| > s) <= K/φ_j(s)`.

*Tiles are short.* If two points of a tile of level `j` have distance more than `v_j D_j` for `T`, then the tile contains a point with `|β| > D_j`. These tiles have measure at most `v_j K/φ_j(D_j) <= K 4^(-j)`. If another tile is not contained in one block, then all its points have distance at most `v_j D_j` from an end of their block. This has measure at most `2 v_j D_j/H_j <= 2 · 4^(-j)`.

*Tiles are thick.* If `T x` is not in the tile of `x`, then `|α(x)| > √v_j`, or `x` is one of the first or last `√v_j` points of its tile. This has measure at most `K/φ_j(√v_j) + 3/√v_j`. Let `M` be the set of the `x` such that `T^e x` is not in the tile of `x` for some `0 <= e < Q_j`. Then `μ(M) <= (K + 1) 4^(-j)`. Let `V` be a tile inside a block, and `S` a subset of `C_i`. For every `e`

    #{x in V : c_i(x) in S}  <=  #{x in V : T^e x in V, c_i(T^e x) in S} + #{x in V : T^e x not in V},

since `V` contains as many `x` with `T^(-e) x` not in `V` as `x` with `T^e x` not in `V`. Take the mean over `0 <= e < Q_j`. A point outside `M` contributes `|S|/a_i`, a point in `M` at most 1. So the law of `c_i` on `V` has distance at most `|V ∩ M|/|V|` from the uniform law. This is more than `2^(-j)` only for tiles of total measure at most `2^j μ(M) <= (K + 1) 2^(-j)`. ∎

If a tile `V` of level `i` is not in `Z_i`, then `y_t^i` is constant on `V`; we write `y_t^i(V)`. Let `f_i(V) = |V ∩ Z_i|/|V|` for tiles of all levels `>= i`. Fix a level `i_0 >= C`, `i_0 > I`, and a node `t` of `A`. The *colour* of a point is `y_t^(i_0)`. For two tiles `V, V'` of the same level let `d(V, V')` be the fraction of the positions at which their colours differ. Let `D_(i_0) = 1` and `D_j = D_i - 40 δ_i - 2^(-j)`. For large `i_0` all `D_i` are at least `3/4`.

**Lemma 3.** *Let `V, V'` be tiles of level `i >= i_0` outside `Z_i` with `y_t^i(V) != y_t^i(V')`. Then*

    d(V, V')  >=  D_i - sum over i_0 <= q <= i of ( f_q(V) + f_q(V') ).

*Proof.* For `i = i_0` we have `d(V, V') = 1`. Let the claim be true for `i`, and let `V, V'` be as in the claim for `j`. Cut them into tiles `V_b`, `V'_b` of level `i`, in the same order. If one of `V_b`, `V'_b` is in `Z_i`, then the right side of the claim for `V_b, V'_b` is not positive. If both are outside `Z_i` and `y_t^i(V_b) = y_t^i(V'_b)`, then `R_i(p; c_i(x))` is one of the values `R_i(p'; ·)` for all `x` in `V_b`; here `p` and `p'` are the pairs `(y_t^j, y_(t^-)^j)` of `V` and `V'`. As `p != p'`, this holds by (R1), and since `V` is not in `Z_j`, for at most the fraction `40 δ_i + 2^(-j)` of the points of `V`. In all other cases the claim for `i` applies. The mean over `b` gives the claim for `j`. ∎

## 4. The types of `T̂` determine the types of `T`

Let `ε = 10^(-5)`. Fix `t` in `A`, and do all of this for `t` and for all its ancestors at the same time, with the same `i_0`, `U` and `i_1`. Choose `i_0 >= C`, `i_0 > I`, so large that `D_i >= 3/4` for all `i` and that the sum of `μ(Z_q)`, `q >= i_0`, is at most `ε^2`. The colour has finitely many values. So there are a finite subtree `U` of `B`, a level `i_1 >= i_0 + |U|`, and a function `w` such that the colour is `w(x̂ mod H_(i_1), (ŷ_u^(i_1))_(u in U))` outside a set `W` of measure at most `ε^2`. Write `ŷ_U^i` for `(ŷ_u^i)_(u in U)`.

**(4.1)** *For every `i > i_1` there is a map `F_i: Y_i^U -> Y_i` with `y_t^i = F_i(ŷ_U^i)` outside a set of measure `2ε`.*

*Proof.* A tile `V` of level `i` lies in one block of `T̂` of level `i` and starts at a multiple of the period `Q_i`. So the value of `w` at a position of `V` depends only on this position and on `ŷ_U^i(V)`. Let `e(V) = |V ∩ W|/|V|`. If two tiles have the same `ŷ_U^i`, then `d(V, V') <= e(V) + e(V')`. Call `V` good if `e(V)` plus the sum of the `f_q(V)`, `i_0 <= q <= i`, is at most `ε`. This sum has mean at most `2ε^2`, so all tiles but the fraction `2ε` are good. Good tiles are outside `Z_i`. If two good tiles have the same `ŷ_U^i`, then they have the same `y_t^i`, since otherwise `3/4 - 2ε <= d(V, V') <= 2ε`. ∎

Let `G_i` be the map of (4.1) for `t^-` in place of `t`. If `t` is the root, let `G_i = *`.

**(4.2)** *Let `i > i_1`. For at least 99 percent of the `k` in `Y_j^U` we have `dist( F_i∘R_U(k; ·), R_i(p; ·) ) <= 1/100` on `[a_i]`, for `R_U` formed with `R_i` and `p = (F_j(k), G_j(k))`.*

*Proof.* Let `V` be the tile of level `j` of a random point, and `k = ŷ_U^j(V)`. This is uniform in `Y_j^U`. Let `h(V)` be the fraction of the points of `V` with `y_t^i != F_i(ŷ_U^i)`. Its mean is at most `2ε`. So with probability at least `1 - 400ε - ε^2 - 4ε >= 99/100` we have `h(V) <= 1/200`, `V` is not in `Z_j`, and `(y_t^j(V), y_(t^-)^j(V)) = p`. Let `x` be a uniform point of such a `V`. Then `ŷ_U^i` has exactly the law of `R_U(k; c)` for uniform `c` in `Ĉ_i`. And `y_t^i = R_i(p; c_i(x))`, where the law of `c_i(x)` has distance at most `2^(-j)` from the uniform one on `C_i`. If we replace `Ĉ_i` and `C_i` by `[a_i]`, each law changes by at most `1/1000`. So the distance in (4.2) is at most `h(V) + 2^(-j) + 2/1000 <= 1/100`. ∎

**(4.3)** *There is a node `u = π(t)` in `U` such that `F_i(z) = z_u` for at least `9/10` of the `z` in `Y_i^U`, for all `i > i_1`. If `t` is the root, then `u` is the root. If not, then `π(t^-) = π(t)^-`.*

*Proof.* Both `y_t^i` and `ŷ_U^i` are uniform. So by (4.1) the law of `F_i(z)` for uniform `z` has distance at most `2ε` from the uniform one. By (4.2) and (R3) there is a `u = u_i` with `F_i(z) = z_u` for at least `9/10` of the `z`. For uniform `k` and `c` the element `R_U(k; c)` is uniform. So for at least half of the `k` the maps `F_i∘R_U(k; ·)` and `R_i((k_u, k_(u^-)); ·)` have distance at most `1/5`. With (4.2) the distance between `R_i((k_u, k_(u^-)); ·)` and `R_i((F_j(k), G_j(k)); ·)` is at most `1/5 + 1/100`, for at least 49 percent of the `k`. By (R1) then

    F_j(k) = k_u     and     G_j(k) = k_(u^-).

Two different coordinates agree only for the fraction `1/n_j` of the `k`. So `u_j = u_i`, and `u` does not depend on `i`. If `t` is the root, then `G_j = *`, so `u` is the root. If `t` is not the root, then `k_(u^-)` is not `*`, so `u` is not the root; and `G_j(k)` is the coordinate `π(t^-)` for at least `9/10` of the `k`. So `u^- = π(t^-)`. ∎

## 5. The trees are isomorphic

By (4.1) and (4.3), for all large `i`

    μ( y_t^i = ŷ_(π(t))^i )  >  4/5.                                                  (5.0)

For two different nodes `u, u'` of `B` the coordinates `ŷ_u^i` and `ŷ_u'^i` are equal with probability `1/n_i`. So this inequality determines `π(t)`, and `π: A -> B` is a well-defined map that respects roots and parents. The assumptions are symmetric in `T` and `T̂`. So there is a map `π': B -> A` with `μ( ŷ_u^i = y_(π'(u))^i ) > 4/5` for all large `i`. Then `y_t^i = y_(π'(π(t)))^i` with probability more than `3/5`, so `π'(π(t)) = t`. In the same way `π(π'(u)) = u`. So `π` is an isomorphism of trees. This proves

**(5.1)** *Let `T_(A,c)` and `T_(B,ĉ)` be built with the same numbers, chosen for `φ`. If they are `φ`-integrably orbit equivalent, then there is an isomorphism `π: A -> B` of trees with (5.0) for every `t` and all large `i`.*

**(5.2)** *`T_(A,c)` is not `φ`-integrably orbit equivalent to `O`.* Repeat Sections 3 and 4 with `O` in place of `T̂`, for the root `t`. There are no coordinates `ŷ`, so (4.1) says that `y_t^i` is constant outside a set of measure `2ε`. But it is uniform in `Y_i`. (Here (R3) is not needed.)

## 6. Sums that converge

Let `A = B` be the tree with one node, `I >= 2000`, `Q_j = a_i H_i`, and `s_i = ⌈a_i/i⌉`. We write `y^i` for the only coordinate. Let `c_i^0` be the standard order, and let `c_i^1(x) = c_i^0(x) + a_i` if `c_i^0(x) < s_i`, and `c_i^1(x) = c_i^0(x)` if not. For a sequence `ξ` of zeros and ones let `T_ξ` be the transformation with the orders `c_i^(ξ_i)`.

**(6.1)** *If the sum of `1/i` over all `i` with `ξ_i != η_i` is finite, then `T_ξ` and `T_η` are isomorphic.* The set of the 2-adic `x` with `c_i^0(x) < s_i` has measure `s_i/a_i <= 1/i + 1/a_i`. By Borel and Cantelli almost every `x` lies in only finitely many of these sets with `ξ_i != η_i`. So for almost every point `(x, (y^i))` of the first space the relation (2.1) holds for the orders of `T_η` too, for all large `i`. Keep `x` and these `y^i`, and compute the others with (2.1) for `η`. This map commutes with the transformations, and it has an inverse of the same kind. It preserves the measure: on the set of the points where the orders agree from level `q` on, it does not change `x` and the `y^i`, `i >= q`, and these generate everything.

**(6.2)** *If `T_ξ` and `T_η`, built with the numbers for `φ`, are `φ`-integrably orbit equivalent, then this sum is finite.* Use the notation of Section 3 for `T = T_ξ`, `T̂ = T_η`, and let `ρ_i = μ(y^i = ŷ^i)`. By (5.1) `ρ_i > 4/5` for all large `i`. Let `V` be a tile of level `j` outside `Z_j`. Then `y^j` and `ŷ^j` are constant on `V`.

- If `y^j(V) != ŷ^j(V)`, then by (R1) `y^i = ŷ^i` for at most the fraction `40 δ_i + 2^(-j)` of `V`.
- If `y^j(V) = ŷ^j(V)` and `ξ_i != η_i`, then one of `c_i(x)`, `ĉ_i(x̂)` is at least `a_i` for at least the fraction `s_i/a_i - 2^(-j)` of `V`, and the other never. By (R1) then `y^i != ŷ^i`, except for the fraction `40 δ_i + 2^(-j)`.

So `ρ_i <= (1 - w_i) ρ_j + e_i` with `w_i = 1/i` if `ξ_i != η_i` and `w_i = 0` if not, and `e_i = μ(Z_j) + 80 δ_i + 4 · 2^(-j)`. The sum of all `e_i` is finite. If the sum of the `w_i` were infinite, then the product of the `1 - w_i` would be 0, and so `ρ_q <= sum over i >= q of e_i` for all large `q`. This tends to 0 for `q -> ∞`, a contradiction. ∎

## 7. Chains, and other groups

Let `Γ_1, Γ_2, Γ_3` be infinite groups with finite generating sets, and `|g|` the word length. Two free actions of `Γ_1` and `Γ_2` on one space with the same orbits have cocycles `α: Γ_1 × X -> Γ_2` and `β: Γ_2 × X -> Γ_1`. They are `φ`-integrable if for some `C` the functions `φ(|α(s, ·)|/C)` and `φ(|β(s, ·)|/C)` are integrable for all generators `s`.

**Lemma 4.** *For all nondecreasing unbounded `φ_1, φ_2` there is a nondecreasing unbounded `ω` with the following property. If an action of `Γ_1` is `φ_1`-integrably orbit equivalent to one of `Γ_2`, and this one is `φ_2`-integrably orbit equivalent to one of `Γ_3`, then the first is `ω`-integrably orbit equivalent to the third.*

*Proof.* We may replace both functions by their minimum `φ`. Let `b(r)` be the number of elements in a ball of radius `r` in `Γ_2`. Choose increasing numbers `r_n, s_n >= n^2` with `φ(√r_n) >= 2^n` and `φ(√s_n) >= 2^n b(r_n)`, and let `ω(t)` be the number of the `n` with `r_n s_n < t`. Consider the three actions on one space; let `α` be the cocycle from `Γ_1` to `Γ_2`, and `γ` that from `Γ_2` to `Γ_3`. There are `C` and `K` such that the integrals for all generators are at most `K` in total. Let `s` be a generator of `Γ_1` and `n >= C`. Then `|α(s, x)| > r_n` has measure at most `K/φ(r_n/C) <= K 2^(-n)`, since `r_n/C >= √r_n`. The set of the `x` such that `|γ(s', g x)| > s_n` for some generator `s'` and some `g` in the ball of radius `r_n` has measure at most `b(r_n) K/φ(s_n/C) <= K 2^(-n)`. For all other `x` the composed cocycle of `s` has length at most `r_n s_n`. So the integral of `ω` of its length is finite. The other direction is the same, with the ball in `Γ_2` again. ∎

**Lemma 5.** *For every nondecreasing unbounded `φ` there is such a `ψ` with the property: transformations that are joined by a finite chain of `φ`-integrable orbit equivalences are `ψ`-integrably orbit equivalent. More exactly: if all members of the chain act on one space with the same orbits, then the first and the last one have `ψ`-integrable cocycles there.*

*Proof.* By Lemma 4 there are `ω_1 = φ, ω_2, ω_3, ...` that work for chains of length `1, 2, 3, ...`; its proof composes the given orbit equivalences and takes no others. Choose `t_1 < t_2 < ...` tending to infinity with `ω_n(t_q) >= q` for all `n <= q`, and let `ψ(t)` be the number of the `q` with `t_q <= t`. Then `ψ <= ω_n + n` for all `n`. ∎

**Proof of the theorems for `Z`.** Build the `T_A` and the `T_ξ` with the numbers for the function `ψ` of Lemma 5. Then (5.1) and (6.2) for `ψ` give the parts (ii).

**Proof of the theorems for an infinite, finitely generated amenable group `Γ`.** By the theorems of Ornstein and Weiss and of Dye there is a free action `θ` of `Γ` on the 2-adic integers with the same orbits as `O`. Its two cocycles for finitely many generators are finitely many functions, so there is a nondecreasing unbounded `ω <= φ` for which they are integrable. Let `ψ` be a function as in Lemma 5 for finite chains of `ω`-integrable orbit equivalences between actions of `Γ` or `Z`. Build the `T_A` with the numbers for `ψ`. All of them are extensions of `O`. Write `θ(g) x = O^(β(g, x)) x` and put

    θ_A(g) (x, y)  =  T_A^(β(g, x)) (x, y).

This is a free action of `Γ` on `X_A` with the same orbits as `T_A` and the same cocycles as for `θ` and `O`. So it is ergodic, and `ω`-integrably orbit equivalent to `T_A`. The isomorphisms in Sections 2 and 6 do not change `x`, so they are isomorphisms of the actions of `Γ` too. If `θ_A` and `θ_B` are joined by a finite chain of `φ`-integrable orbit equivalences, then `T_A` and `T_B` are joined by one of `ω`-integrable ones. So they are `ψ`-integrably orbit equivalent, and `A` and `B` are isomorphic by (5.1). The same for the `T_ξ` and (6.2). ∎

## 8. Typical transformations

Let `Aut` be the Polish group of all measure-preserving transformations of `[0,1]`, with the weak topology; the ergodic ones are a comeagre subset. The set `[T]` of the `S` that are `φ`-integrably orbit equivalent to `T` is analytic, since it is a projection of a Borel set, and it is invariant under conjugation. The same is true for the class `[[T]]` of the `S` that are joined to `T` by a `φ`-chain. By Halmos every conjugacy class of an aperiodic transformation is dense. So for two nonempty open sets some conjugation moves a part of the first into the second. Hence an invariant set with the property of Baire is meagre or comeagre. Analytic sets have this property.

Let `φ(t)/t -> 0`. By Correia and Petrakos (arXiv:2609.24820, Theorem A) any two transformations of rank one are `φ`-integrably orbit equivalent. These are a comeagre set (they quote F. Le Maître's thesis, Lemme 5.26, for this). Odometers have rank one. So `[[O]]` is comeagre, and it is the only comeagre class. If `T` is not in `[[O]]`, then `[T]` is disjoint from `[[O]]`, so it is meagre. No `T_A` and no `T_ξ` of the theorems is in `[[O]]`: otherwise it would be `ψ`-integrably orbit equivalent to `O` by Lemma 5, against (5.2) for `ψ`.

If `φ(t) >= ct` for some `c > 0` and all large `t`, then `φ`-integrably orbit equivalent transformations are conjugate up to taking the inverse, by Belinskaya's theorem, and all classes are meagre, since conjugacy classes in `Aut` are meagre (well known).

## 9. The set of pairs is not Borel

The set of the pairs `(S, T)` that are `φ`-integrably orbit equivalent is a projection of a Borel set, since it is enough to consider constants `C` that are natural numbers. So it is analytic. The set of the pairs joined by a `φ`-chain is a countable union of such projections. By Theorem 1 `(A, B) -> (T_A, T_B)` is a Borel map for which the preimage of this set is the set of the pairs of isomorphic trees. We show that this set is complete analytic. For graphs on the natural numbers the set of the isomorphic pairs is complete analytic (Friedman and Stanley; see also Fact 1.7 in G. Paolini and S. Shelah, arXiv:2102.12371, version 3). A graph `G` gives a tree `A(G)`: its nodes are the finite sequences of vertices, the children of a sequence are its extensions by one vertex, and a sequence `s` gets `1 + code(s)` additional children without children. Here `code(s)` is a number for the finite type of `s`, that is its length, which entries are equal, and which are joined by an edge. Isomorphic graphs give isomorphic trees. An isomorphism `A(G) -> A(G')` maps sequences to sequences, since these are the nodes with children, and it keeps the types. Follow it from the empty sequence, and choose the next vertex in turns in `G` and in `G'`. This gives an isomorphism `G -> G'`. The nodes can be numbered in a Borel way. For chains the same argument works.
