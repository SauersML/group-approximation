---
rg: 2
id: branch-group-isomorphisms-take-small-balls-to-balls-proof
kind: route
title: "Small balls are the only small blocks on which the elements supported there act transitively; count the pieces modulo d-1"
target: branch-group-isomorphisms-take-small-balls-to-balls
requires: []
---

Notation. `T` is the tree of all finite words in `d` letters, and branch groups are defined as on the claim page. `a, b >= 1`. `aT` is the disjoint union of `a` copies of `T`, with boundary `X_a`; the product `G^a` acts on it. The *layer* `n` of `aT` consists of the `n`-th layers of all copies. We use the same letter for a vertex `u` and for the ball of all boundary points below it. For a group `M` of automorphisms of `aT` and an open and closed set `U` in `X_a` let `rist_M(U)` be the group of all elements of `M` that fix every point outside `U`. `C_M(S)` is the centralizer of `S` in `M`, and `S'` the derived group of `S`.

## 1. Isomorphisms come from homeomorphisms

Let `G` be a branch group on `T`, and `M` a subgroup of finite index in `G^a`.

**Known fact.** `rist_G(u)` is not virtually soluble, for every vertex `u` (Grigorchuk and Wilson; see Garrido and Wilson, [arXiv:1301.6419](https://arxiv.org/abs/1301.6419), Lemma 2.2 (a)). So for `N` of finite index in `M` the group `rist_N(u)'` is not trivial.

**Lemma 1.** Let `N` have finite index in `M`, and let `S` be a normal subgroup of `N`. Let `W` be the union of all balls `u` with `rist_N(u)' <= S`. Then `W` is open and closed, and `C_M(S) = rist_M(X_a \ W)`.

*Proof.* *(a)* If some `k in S` moves the vertex `u`, then `rist_N(u)' <= S`. For `x, y in rist_N(u)` the element `k y k^-1` is supported below `ku != u`, so it commutes with `x` and `y`. So `[x, [k,y]] = [x, (kyk^-1) y^-1] = [x, y^-1]`. This lies in `S`, because `S` is normal in `N`.

*(b)* `W` is open and invariant under `N`. The number of orbits of `N` on a layer is at most `a` times the index of `N` in `G^a`, and it does not decrease with the layer. So from some layer on it is constant, and then every orbit of balls contains only one orbit of balls of each later layer. So for a ball `u` of this layer the union of the orbit `Nu` has no proper nonempty open subset that is invariant under `N`. `W` is a union of such sets, so it is closed.

*(c)* `S` acts trivially outside `W`: if `k in S` moves a point `x`, it moves some ball `u` that contains `x`, and `x in W` by (a). So `S` commutes with `rist_M(X_a \ W)`.

*(d)* Let `c in M` commute with `S`, and `x in W`. There is a ball `u` around `x` with `rist_N(u)' <= S`. For every smaller ball `v` around `x` the group `rist_N(v)'` is contained in `S`, is not trivial, and is supported in `v`. `c` commutes with it, so `c` maps its support to itself. So `cv` meets `v`, and `cv = v`. So `cx = x`. QED

**Lemma 2.** The groups `C_M(S)`, where `S` is a normal subgroup of a subgroup of finite index in `M`, are exactly the groups `rist_M(U)`, `U` open and closed in `X_a`. If `rist_M(U) <= rist_M(U')`, then `U` is contained in `U'`.

*Proof.* One half is Lemma 1. Let `U` be open and closed, so a union of balls of some layer `n`. Let `N` be the group of all elements of `M` that fix the layer `n`, and `S = rist_N(X_a \ U)`. It is normal in `N`. If a ball `u` lies in `X_a \ U`, then `rist_N(u) <= S`. If a ball `u` meets `U`, it contains a ball `v` in `U`, and `rist_N(v)'` is not trivial and acts trivially outside `U`, so it is not in `S`, and `rist_N(u)'` is not in `S` either. So `W = X_a \ U`, and `C_M(S) = rist_M(U)`. For the last statement: if `U` is not contained in `U'`, there is a ball `v` in `U \ U'`, and `rist_M(v)` is contained in `rist_M(U)` and not in `rist_M(U')`. QED

**Proposition 1.** Let `theta: M_1 -> M_2` be an isomorphism between subgroups of finite index in `G^a` and `G^b`. There is a homeomorphism `f: X_a -> X_b` with `f(gx) = theta(g) f(x)` for all `g in M_1`, `x in X_a`.

*Proof.* The sets of subgroups in Lemma 2 are defined by the groups alone. So `theta` gives a bijection between the open and closed subsets of `X_a` and `X_b` that preserves inclusion in both directions, with `theta(rist(U)) = rist(f(U))`. By Stone duality it comes from a homeomorphism `f`. Since `g rist(U) g^-1 = rist(gU)`, we have `f(gU) = theta(g) f(U)`. QED

## 2. Small balls go to balls

Let `G` satisfy (i) and (ii), and let `theta` and `f` be as in Proposition 1. Let `Mc_1`, `Mc_2` be the closures of `M_1`, `M_2` in the compact groups `Aut(T)^a`, `Aut(T)^b`. These are also the closures in the groups of homeomorphisms of `X_a`, `X_b` with uniform convergence, because the compact groups `Aut(T)^a`, `Aut(T)^b` are closed there and carry the same topology. So `f Mc_1 f^-1 = Mc_2`, and `f` takes the group `rist` of `U` in `Mc_1` to that of `f(U)` in `Mc_2`.

*Deep balls.* `Mc_1` is a closed subgroup of finite index in the compact group `Gc^a`. So it is open, and there is `n_1` such that it contains all elements of `Gc^a` that fix the layer `n_1`. If `u` is a vertex of a layer `n >= n_1`, then `L_u` consists of such elements, by (i). So

    L_u <= Mc_1   for every vertex u of a layer n >= n_1,

and the same holds for `Mc_2` with a number `n_2`.

**Proposition 2.** If `u` is a sufficiently small ball in `X_b`, then `f^-1(u)` is a ball.

*Proof.* Take `u` in a layer `>= n_2`, and so small that `V = f^-1(u)` is contained in a ball of a layer `>= n_1`. This is possible because `f^-1` is uniformly continuous.

`Mc_2` consists of automorphisms of `bT`, so for `g in Mc_2` either `gu = u` or `gu` and `u` are disjoint. And `L_u <= Mc_2` is transitive on every layer below `u`, so the elements of `Mc_2` that are supported in `u` permute the balls of every layer in `u` transitively. Let `R = rist_(Mc_1)(V)`. We translate with `f`:

- (A) for `g in Mc_1` either `gV = V` or `gV` and `V` are disjoint;
- (B) `R` has no closed invariant subset in `V` other than the empty set and `V`. Indeed, `f R f^-1` is a compact group that is transitive on every layer in `u`, so it is transitive on the points of `u`; so `R` is transitive on the points of `V`.

Let `w` be the smallest ball that contains `V`; it exists since `V` is open and has more than one point. `w` is a vertex of a layer `>= n_1`. Suppose `V != w`. Let `Y` be the set of the children of `w` that meet `V`. Then `|Y| >= 2`, because `w` is the smallest ball.

*`V` is the union of the children in `Y`.* Let `c in Y` be a child that is not contained in `V`. The elements of `R` fix the points of `c \ V`, so they map `c` to itself. By (B) `V` is contained in `c`. This contradicts the choice of `w`.

So `|Y| < d`. By (A), applied to the elements of `L_w <= Mc_1`, the set `Y` is a block of `P_L`. The elements of `R` fix all points of the children outside `Y`. There is such a child, so they fix `w`, and they act on the children of `w` by permutations that fix every child outside `Y`. These permutations are in `P`: an element of `Gc` agrees with an element of `G` on every finite set of layers. By (B) they act transitively on `Y`. This contradicts (ii). So `V = w`. QED

If we exchange `theta` and `theta^-1`, we see that `f` takes all sufficiently small balls to balls.

## 3. Counting

If the boundary of one tree is cut into finitely many balls, the number of pieces is `1 mod d-1`: the partition arises from the whole tree by cutting balls into their `d` parts, one after the other. So a partition of `X_a` into balls has `a mod d-1` pieces.

Let `n` be so large that Proposition 2 holds for all balls of the layer `n` of `bT`. There are `b d^n` of them, and `b d^n = b mod d-1`. Their images under `f^-1` are balls and form a partition of `X_a`. So `b = a mod d-1`. This proves the theorem. QED

## 4. The corollary

*A sufficient condition.* If `P_L` is primitive, it has no block `Y` with `1 < |Y| < d`, and (ii) holds. A transitive group of prime degree is primitive.

*The other direction.* Suppose `G` is a regular branch group over `K`: `K` has finite index in `G`, and `K` contains the product of the groups `K_x`, `x` in the first layer, with finite index. Then `G` is commensurable with `K` and with `K^d`, so with `G^d`. So `G^a` is commensurable with `G^(a+d-1)` for every `a >= 1`.

1. *`G = Aut(T)`.* It is a branch group, `L = G`, `P_L = Sym(d)` is primitive (for `d = 2` there is nothing to show). `K = G`: the stabilizer of the first layer is `G^d`.

2. *The groups `D`.* Let `d >= 3` be odd. By Garrido and Sunik, [arXiv:2310.06581](https://arxiv.org/abs/2310.06581), Theorem 1 and the text before it, `D` is self-similar and acts on the first layer as the dihedral group `D(d)` of the regular `d`-gon; `D` is a regular branch group over its commutator subgroup `D'`; and for `d = 3` it is the Hanoi towers group. Take `L = K = D'`. Its action on the first layer is the commutator subgroup of `D(d)`, the group of all rotations, which is transitive. `D'` contains `D'_x` for all `x` in the first layer, so by induction it contains `D'_u` for all vertices `u`, and it is transitive on every layer. So (i) holds. `P = D(d)`, because `D` is self-similar. Let `Y` be a block of the group of rotations with `1 < |Y| < d`. Its size divides `d`, so there are at least `2d/3 >= 2` points outside `Y`. A rotation other than 1 has no fixed point, and a mirror symmetry of a polygon with an odd number of vertices has exactly one. So only the identity fixes all points outside `Y`, and it is not transitive on `Y`. So (ii) holds.

3. This is the theorem together with the other direction. QED

## 5. Tests

- *`d = 2`.* `d - 1 = 1`, and all powers are commensurable. This agrees with the known fact that Grigorchuk's group is commensurable with its square.
- *Orbits of different size.* In the Hanoi group the stabilizer of a vertex of the first layer has two orbits on the boundary, of volumes 1/3 and 2/3. Neither the theorem nor its proof says that orbits go to orbits of the same volume modulo `d-1`; only small balls are counted.
- *Where (ii) is used (a heuristic remark).* If `Y` is a block and the elements that fix everything outside `Y` are transitive on `Y`, then the union of the balls in `Y` may have the properties (A) and (B) as well, and then the proof cannot tell this set from a ball. An example is `Aut` of the tree with 2 children, acting on the tree with 4 children that one gets by leaving out every second layer. There `P = P_L` is the wreath product of two groups of order 2, with blocks of size 2, and `G` is commensurable with `G^2`. So the theorem would be false without a condition of this kind.
