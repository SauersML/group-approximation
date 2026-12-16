---
rg: 2
id: amenable-networks-betray-themselves-by-one-step-proof
kind: route
title: "A flow in a finite network, and in the other direction a Foelner set for the measure that the symmetries leave invariant from the right, cut into levels of equal weight"
target: amenable-networks-betray-themselves-by-one-step
requires: [a-local-rule-can-tell-infinite-from-finite, finite-worlds-fool-nearly-all-or-exponentially-few]
---
Notation as in the claim. `A = Aut(Y)`, `A_x` is the stabilizer of `x`, `k` is the number of neighbours of a vertex, `B_r(x)` is the ball, and `|B_r|` its size. `M = e^MAX`.

## 1. The modular function

`A` is a locally compact group in which stabilizers of vertices are compact and open. Let `h` be a left Haar measure. The group `A_x ∩ A_y` has index `|A_x y|` in `A_x` and `|A_y x|` in `A_y`. So

    (1)   D(x,y) = h(A_x) / h(A_y).

So `D(x,y) D(y,z) = D(x,z)`, and `D(gx,gy) = D(x,y)` for `g` in `A`.

**Mass transport.** *Let `f(x,y) >= 0` be a function with `f(gx,gy) = f(x,y)` for all `g` in `A`. Then for each vertex `y`*

    (2)   sum_x f(x,y) D(x,y)  =  sum_x f(y,x).

*Proof.* Sum over the orbits `T` of `A` on pairs. For one orbit the pairs `(x,y)` in `T` with `y` fixed are `|A_y x|` many, for one such `x`, and those of the form `(y,x)` in `T` are `|A_x y|` many, by homogeneity. The quotient of the second number by the first is `D(x,y)`. QED

With `f(x,y) = 1` for neighbours and 0 else, and `D(x,y) = 1/D(y,x)`:

    (3)   the sum of  1/D(o,y)  over the k neighbours y of o  is  k.

By the inequality between the arithmetic and the geometric mean, `-MEAN <= log 1 = 0`, with equality only if `D(o,y) = 1` for all neighbours, and then `D = 1` everywhere. This gives `MAX >= MEAN >= 0`, and the last sentence of Theorem 1.

*Along paths.* If `d(x,y) <= r`, then `D(x,y) <= M^r` and `D(x,y) >= M^(-r)`, since `D` is a product over the steps of a path, and `D(y,x) = 1/D(x,y)`.

`delta(Y) >= MAX` is part 1 of Theorem 3 in `finite-worlds-fool-nearly-all-or-exponentially-few`, for neighbours. It also follows from section 3 below, if one replaces the random walk by a step to a neighbour of the largest type. We give the argument in section 2, since it is short.

## 2. Seeing the direction of the flow in a finite network

**The number `m_1`.** For each `m` let `R_m` be the set of maps `B_1(o) -> B_1(o)` that are restrictions of automorphisms of the graph `B_m(o)` which fix `o`. These finite sets decrease with `m`. By compactness (Koenig's lemma) there is `m_0 >= 1` such that for `m >= m_0` each map in `R_m` is the restriction of an element of `A_o`. Put `m_1 = m_0 + 1`.

Let `Z` be a finite network, let `x` be an `m`-right place, `m >= m_0`, and `t : B_m(x) -> B_m(o)` an isomorphism with `t(x) = o`. For a neighbour `z` of `x` let `D_x(z) = D(o, t(z))`. This does not depend on `t`, by the choice of `m_0`. When `z` runs through the neighbours of `x`, then `t(z)` runs through the neighbours of `o`.

**(4)** *If `x` and `z` are neighbours and both `m`-right, `m >= m_1`, then `D_z(x) = 1/D_x(z)`.*

*Proof.* `B_(m-1)(z)` is a part of `B_m(x)`, and `t` maps it to `B_(m-1)(t(z))`. Let `g` in `A` carry `t(z)` to `o`. Then `g t` maps `B_(m-1)(z)` to `B_(m-1)(o)` and `z` to `o`. As `m - 1 >= m_0`, we can use it to compute `D_z(x) = D(o, g t(x)) = D(t(z), t(x)) = D(t(z), o) = 1/D(o,t(z))`. QED

By (3) and (4), for each `m`-right place `z`, `m >= m_1`,

    (5)   the sum of  D_x(z)  over the m-right neighbours x of z  is at most  k.

*`delta(Y) >= MAX`.* Let `y` be a neighbour of `o` with `log D(o,y) = MAX`, `p = |A_o y|`, and let `q = |A_y o|`. So `p/q = M`, and `q` is also the number of neighbours `x` of `o` for which `(x,o)` is in the orbit of `(o,y)`. Let `X_r` be the set of `r`-right places of `Z`, `r > m_1`. Each `x` in `X_r` has `p` neighbours `z` that correspond to the orbit of `y`, and they are in `X_(r-1)`. Each `z` in `X_(r-1)` corresponds in this way to at most `q` neighbours `x` in `X_r`: as in the proof of (4) an isomorphism of the ball of `z` carries `x` to one of the `q` neighbours of `o` just described, and another isomorphism changes this only by an element of `A_o`, since `r - 1 >= m_0`. So `p |X_r| <= q |X_(r-1)|`. So `a(r) <= C M^(-r)`. QED

## 3. The random traveller cannot do better than MEAN

Let `Z` be a finite network, `m >= m_1`, and let `X` be the set of `m`-right places. For a path `x_0, x_1, ..., x_n` in `X` let `W = D_(x_0)(x_1) D_(x_1)(x_2) ... D_(x_(n-1))(x_n)`. By (5) and induction on `n`, for each `z` in `X`

    (6)   the sum of  k^(-n) W  over all paths of length n in X that end at z  is at most 1.

(For the step from `n - 1` to `n` split the paths by their last step `x -> z`: the sum is at most the sum over `x` of `(1/k) D_x(z)`.) So for each `T > 0` the sum of `k^(-n)` over all paths of length `n` in `X` with `W >= T` is at most `|Z|/T`. In other words

    (7)   the sum over x in X of  Prob_x( the walk of n steps stays in X, and W >= T )  is at most  |Z|/T.

Let `X'` be the set of places from which the walk of `n` steps stays in `X` with probability at least `1 - e`. As long as the walk is at places of `X`, the next number `log D_(x_i)(x_(i+1))` has, given the past, the law of `log D(o,y)` for a random neighbour `y` of `o`. When the walk leaves `X`, continue with fresh independent numbers of this law. So we get a sum `S_n` of `n` independent numbers with this law, and `S_n = log W` if the walk stays in `X`. Its mean is `n MEAN`. Let `b > 0`. By the law of large numbers `c_n = Prob( S_n < n(MEAN - b) )` tends to 0. For `x` in `X'` the walk stays in `X` and has `W >= e^(n(MEAN - b))` with probability at least `1 - e - c_n`. So by (7)

    (1 - e - c_n) |X'|  <=  |Z| e^(-n(MEAN - b)).

This holds for every finite network `Z`. So `liminf -(1/n) log a(n; m, e) >= MEAN - b`. Let `b -> 0`. This proves Theorem 1. QED

## 4. Foelner sets with weights

From now on `A` is amenable. For a vertex `y` let `u(y) = 1/D(o,y)`, and `u(P)` the sum of `u(y)` over `y` in `P`.

**(8)** *For all `r` and `b > 0` there is a finite set `P` of vertices, not empty, with `u( B_r(P) \ P ) <= b u(P)`.* Here `B_r(P)` is the set of vertices at distance at most `r` from `P`.

*Proof.* Let `K = A_o`, and let `j(E) = h(E^(-1))`, a right Haar measure, with `h(K) = j(K) = 1`. If `y = g o`, the set of all elements of `A` that carry `o` to `y` is `gK`, and `j(gK) = j(gKg^(-1)) = h(gKg^(-1)) = h(A_y) = u(y)` by (1). So `u(P) = j(E_P)`, where `E_P` is the set of all `g` with `g o` in `P`. Let `C` be the set of all `c` with `c o` in `B_r(o)`. This is a compact set, and `K C = C`, `C K = C`. If `g o` is in `P` and `c` in `C`, then `g c o` is at distance at most `r` from `g o`, and all vertices at distance at most `r` from `g o` occur. So `E_(B_r(P)) = E_P C`.

As `A` is amenable, there is a compact set `E` with `j(E) > 0` and `j(E C \ E) <= b j(E)` (Foelner's condition, in the uniform form for compact sets `C`, for the right Haar measure and multiplication from the right; it holds for every amenable locally compact group, also if it is not unimodular: Emerson and Greenleaf 1967). (Sets as in (8) are, we believe, also used by Benjamini, Lyons, Peres and Schramm, *Group-invariant percolation on graphs*, 1999; we did not open the paper). Let `P` be the set of all `g o`, `g` in `E`. It is finite, and `E_P = EK`. As `K C = C`, we have `E_P C = E C`. And `E` is a part of `EK = E_P`. So `j(E_P C \ E_P) <= j(EC \ E) <= b j(E) <= b j(E_P)`. QED

**Inner points.** Let `P_r` be the set of all `y` in `P` with `B_r(y)` in `P`. If `y` in `P` is not in `P_r`, then some `z` in `B_r(P) \ P` has distance at most `r` from `y`, and `u(y) <= M^r u(z)`. Each `z` occurs for at most `|B_r|` points `y`. So `u(P \ P_r) <= |B_r| M^r b u(P)`. So for each `r` we can choose `P` such that `u(P_r) >= u(P)/2`.

## 5. Levels: the finite networks

**(9)** *Let `r >= 1` and `P` as above, with `u(P_r) >= u(P)/2`. Suppose that for each `y` in `P_r` a set `Q(y)` in `B_r(y)` is given that contains `y`, with `u(z) >= u(y)/V` for all `z` in `Q(y)`. Then there is a nonempty set `L` in `P_r` such that the union `Q(L)` of the `Q(y)`, `y` in `L`, has at most `6 (2 r MAX + 2) V |L|` elements.*

*Proof.* For whole numbers `i` let `L_i` be the set of `y` in `P_r` with `e^(-i-1) < u(y) <= e^(-i)`. Then `|L_i| >= e^i u(L_i)`. Each `z` in `Q(L_i)` has `u(z) >= e^(-i-1)/V`, so `|Q(L_i)| <= e^(i+1) V u(Q(L_i))`. If `z` is in `Q(y)`, then `M^(-r) <= u(z)/u(y) <= M^r`. So `log u(y)` lies in an interval of length `2 r MAX` that depends only on `z`, and `z` is in at most `N = 2 r MAX + 2` of the sets `Q(L_i)`. All these sets are in `P`. So

    sum_i u(Q(L_i)) <= N u(P) <= 2 N u(P_r) = 2 N sum_i u(L_i).

So there is an `i` with `L_i` not empty and `u(Q(L_i)) <= 2 N u(L_i)`. Then `|Q(L_i)| <= 2 e N V |L_i|`, and `2e < 6`. QED

**The traveller who sees everything.** Let `r >= 1` and `Q(y) = B_r(y)`. Here `V = M^r` is allowed. Let `Z` be the graph that `Y` induces on `Q(L)`. The ball of radius `r` around `y` in `L`, computed in `Z`, is the ball `B_r(y)` of `Y`, since `Z` contains `B_r(y)` with all shortest paths from `y`. So all `y` in `L` are `r`-right in `Z`, and

    a(r) >= |L|/|Z| >= M^(-r) / (6 (2 r MAX + 2)).

So `delta(Y) <= log M = MAX`. With Theorem 1, `delta(Y) = MAX`.

**The random traveller.** Fix `m >= m_1`, `e`, and `b > 0`. For the walk `y = y_0, y_1, ...` in `Y` the numbers `log D(y_i, y_(i+1))` are independent with mean `MEAN`. So for all large `n`, with probability at least `1 - e`,

    (10)   log D(y, y_i) <= n (MEAN + b)     for all i <= n.

(By the strong law of large numbers `log D(y,y_i) <= i (MEAN + b)` for all `i >= i_0`, where `i_0` depends on the walk; and for `i < i_0` it is at most `i_0 MAX`.) Note that `u(y_i) = u(y)/D(y,y_i)`. Let `r = n + m`, and let `Q'(y)` be the set of all `z` at distance at most `n` from `y` with `u(z) >= u(y) e^(-n(MEAN + b))`, and `Q(y) = B_m(Q'(y))`. This is a part of `B_r(y)`, and (9) can be used with `V = M^m e^(n(MEAN + b))`. Let `Z` be the graph induced on `Q(L)`. All places in `Q'(y)`, `y` in `L`, are `m`-right in `Z`. The simple random walk in `Z` from `y` agrees with the one in `Y` as long as it is at places of `Q'(y)`, since there `Z` contains all neighbours. By (10) it stays in `Q'(y)` for `n` steps with probability at least `1 - e`. So

    a(n; m, e) >= |L|/|Z| >= e^(-n(MEAN + b)) / (6 M^m (2 (n+m) MAX + 2)).

So `limsup -(1/n) log a(n; m, e) <= MEAN + b`. Let `b -> 0`. With Theorem 1 this proves Theorem 2. That `M = D(o,y)` is a quotient of two numbers of neighbours is clear from the definition. QED

## 6. The examples

*The tree.* A symmetry keeps the directions. The `d` children of `o` can be exchanged, and `o` is the only parent of its child. So `D = d` for a step to a child and `1/d` for the step to the parent. Every vertex has `d` children and 1 parent. So `MAX = log d` and `MEAN = (d - 1)/(d + 1) log d`. The group is the stabilizer of an end in the group of all symmetries of the regular tree. It is amenable: the elements that fix some vertex form an open subgroup which is an increasing union of compact groups, and the quotient by it is infinite cyclic.

*The grandparent graph.* Its symmetries are those of the tree with its directions (shown in the proof of `finite-worlds-fool-nearly-all-or-exponentially-few`). So the group is the same. The neighbours are `d` children (`D = d`), `d^2` grandchildren (`D = d^2`), the parent (`1/d`) and the grandparent (`1/d^2`). So `MAX = 2 log d` and `MEAN = (d + 2d^2 - 1 - 2)/(d^2 + d + 2) log d`.

*Diestel-Leader graphs.* Let `T` and `T'` be the trees with one parent and `p`, or `q`, children for each vertex, with height functions `H` and `H'` that go up by 1 from a vertex to its child. The vertices of `DL(p,q)` are the pairs `(x,x')` with `H(x) + H'(x') = 0`. Two pairs are joined if `x` and `y` are joined in `T`, and `x'` and `y'` in `T'`. So one coordinate goes to a child and the other to its parent. There are `p` neighbours of the first kind, where `x` goes to a child, and `q` of the second. Let `p > q >= 2`, and call a step of the first kind *down*, one of the second kind *up*.

*Every symmetry of the graph `DL(p,q)` keeps the two kinds of steps.* Two neighbours of `(x,x')` of the first kind are `(c_1,z')` and `(c_2,z')` with the parent `z'` of `x'`; both are joined to the `q` pairs `(x,y')`, `y'` a child of `z'`. In the same way two neighbours of the second kind have at least `p` common neighbours. One of each kind, `(c,z')` and `(z,c')`, have only `(x,x')` in common. So among the neighbours of a vertex "to have at least two common neighbours" splits them into two classes, with `p` and `q` elements, and `p` is not `q`.

*The group.* The first coordinate can be seen in the graph: for a height `i` consider all vertices `(x,x')` with `H(x) >= i`, and the connected pieces of the graph induced on them. A walk that stays there keeps the first coordinate among the descendants of one vertex `v` of height `i` (`v` included). And two vertices whose first coordinates are descendants of `v` are in one piece: in both let the first coordinate go down until the second one has reached a common ancestor `w'` of the two second coordinates. Now let the first coordinate go from its place up to `v` and down to the other place, while the second one goes down from `w'` and back. So the pieces are the vertices of `T` of height `i`. A symmetry keeps the kinds of steps, so it changes all heights by one constant, and carries pieces to pieces. So every symmetry acts on `T`, and in the same way on `T'`, with directions. This embeds the group as a closed subgroup in the product of the groups of the two trees, which are amenable. So it is amenable. It contains all pairs `(g,g')` whose shifts of the heights cancel. So it is transitive, and the stabilizer of a vertex exchanges all neighbours of the same kind.

If `(x,x')` is fixed, a neighbour of the first kind can be moved to `p` places. If this neighbour is fixed, `(x,x')` is one of its neighbours of the second kind and can be moved to `q` places. So `D = p/q` for the first kind and `q/p` for the second. So `MAX = log(p/q)` and `MEAN = (p - q)/(p + q) log(p/q)`. For `p = q` the graph is a Cayley graph of an amenable group (a lamplighter group, with suitable generators), so `D = 1` and `MAX = MEAN = 0`. The graph has ordinary Foelner sets, so `a(r) = 1` for all `r`, and both rates are 0. (Its group of symmetries is amenable too, by the theorem of Soardi and Woess, so this is a case of Theorem 2.)

*Growth.* In the tree and the grandparent graph see `finite-worlds-fool-nearly-all-or-exponentially-few`. In `DL(p,q)`, `p >= q`, let a vertex be reached if the first coordinate goes `a` steps to ancestors and then `b` steps to descendants, and the second one `c` steps to ancestors and then `f` steps to descendants, where `b - a = c - f`. There are at most `p^b q^f` such vertices. A path between the two vertices has at least `b` steps of the first kind and at least `f` of the second, so its length is at least `b + f`. So a ball of radius `r` has at most `(r+1)^4 p^r` vertices, and at least `p^r`, by `r` steps of the first kind. So the growth rate is `log p`. QED
