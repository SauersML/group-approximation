---
rg: 2
id: few-broken-2-cells-make-a-group-cheap-proof
kind: route
title: The rerouted words form a groupoid acting on trees; its free generators connect the orbits, with one relation per broken 2-cell, and the Euler characteristic gives the bound
target: few-broken-2-cells-make-a-group-cheap
requires:
  - broken-2-cells-at-least-second-l2-betti-number
---

Notation as in `broken-2-cells-at-least-second-l2-betti-number` and its proof: `q : F -> G` with `F = F(S)`, the cocycle `a(u, x)`, its values `p_s(x) = a(s, x)`, and `err(r)`. Words are read from right to left. `F` acts on `X` through `q`.

*Bounded words.* Let `e > 0`. There are `N` and a set `A` of measure at most `e` such that `|p_s(x)| <= N` for all `s` and all `x` outside `A`. On `A` replace `p_s(x)` by `s`. This is again a rerouting, and `err(r)` grows by at most `|r| e`. So it is enough
to prove the theorem for reroutings with `|p_s(x)| <= N` for all `s` and `x`, and then to let `e` go to 0.

## 1. The groupoid and its trees

For `y` in `X` let `V_y` be the set of all `a(u, x)` with `u` in `F` and `ux = y`. If `h = a(u, x)` is in `V_y`, then `hx = y`, so `x = h^(-1) y`. From the cocycle identity:

    (1)  if h is in V_y and h' is in V_(h^-1 y), then h h' is in V_y;    if h is in V_y, then h^-1 is in V_(h^-1 y).

So the pairs `(h, x)` with `h` in `V_(hx)` form a groupoid `H` over `X`; `(h, x)` leads from `x` to `hx`. Let `T` be the Cayley tree of `F` with edges from `v` to `vs`. By (1), `(h, x)` in `H` maps `V_x` onto `V_(hx)` by left multiplication.

Let `T_y` be the union of all paths in `T` from `v` to `v p_s(z)`, where `v` is in `V_y`, `s` in `S` and `sz = v^(-1) y`. Both ends are in `V_y`. As `a(s_k ... s_1, x)` is a product of values `p_s` and their inverses, `T_y` is
connected and contains `V_y`, also `1`. So `T_y` is a subtree in which every vertex has distance at most `N` from `V_y`. `H` maps these trees to each other.

*Contraction.* Let `v` be a vertex of `T_y` outside `V_y`. Among the letters `t` (elements of `S` and their inverses) for which `vt` is closer to `V_y` than `v`, take the first one in a fixed order, and join `v` to `vt`. The vertex `vt` is in `T_y`, because the path from `v`
to a nearest point of `V_y` runs in `T_y`. These edges form a forest in `T_y`. Each of its components contains exactly one point of `V_y`. The choice is compatible with `H`. Contract all components. The result is a tree `T'_y` with vertex set `V_y`,
and `H` maps these trees to each other. Neighbours in `T'_y` have distance at most `2N + 1` in `T`, and distances in `T'_y` are not larger than in `T`.

*Generators.* Let `D` be the set of all `(h, x)` in `H` such that `h` and `1` are neighbours in `T'_(hx)`. With `(h, x)` it contains the inverse `(h^(-1), hx)`. As `F` has no torsion, `h` is not `h^(-1)`; choose one of each such pair of words, and let `D_+` be the set of the
`(h, x)` in `D` with `h` chosen. Only finitely many `h` occur. Let

    c = integral of the number of h with (h, x) in D_+.

*Paths.* For `(k, z)` in `H` let `pi(k, z)` be the following path in the orbit `Gz`. Take the path in `T'_(kz)` from `k` to `1`, and replace every vertex `v` on it by `v^(-1) k z`. It leads from `z` to `kz`, and each step is an element
of `D`; if it is not in `D_+`, its inverse is, and the edge is run through backwards. By translation in the trees, `pi(k' k, z)` is, up to cancellation of steps that are taken back at once, the path `pi(k, z)` followed by `pi(k', kz)`. Every path in the orbit whose steps are given by elements of `D` comes in the same way from a path in one of the trees. So up to such
cancellation it is `pi(k, z)`, where `k` is the product of its steps.

## 2. A second complex

For each orbit let `L` be the following 2-complex. Its vertices are the points `z` of the orbit. For every `(h, z)` in `D_+` there is an edge from `z` to `hz`. For every `r` in `R` and `z` with `a(r, z)` not `1` there is a 2-cell, attached along
the closed path `pi(a(r, z), z)`.

*`L` is connected.* The path `pi(a(u, z), z)` leads from `z` to `uz`. So the edges of `L` that are not loops connect all orbits, and **`cost(X) <= c`**.

*`L` is simply connected.* A closed path at `z` is homotopic to some `pi(k, z)` with `kz = z`. Let `k = a(w, z)`. Then `q(w) = q(k) = 1`, as `G` acts freely. So `w` is a product of factors `g r^(+-1) g^(-1)`, and `k` is the product of the
`a(g, z') a(r, z')^(+-1) a(g, z')^(-1)` with `z' = g^(-1) z`. So `pi(k, z)` is homotopic to a product of closed paths that run to `z'`, around a 2-cell or not at all, and back.

## 3. Counting

Let `K` be the Cayley complex of `P` on the same orbit. We use square-summable chains, bounded families of operators that depend only on the orbit, and the trace of Section 1 of the proof of `broken-2-cells-at-least-second-l2-betti-number`; `dim` is the
trace of the projection onto a closed invariant family of subspaces. Then

    dim C_0(L) = 1,   dim C_1(L) = c,   dim C_2(L) = sum of err(r).

The orthogonal complement of `d C_1(L)` in `C_0(L)` consists of the square-summable functions that are constant on orbits, and has dimension `b_0^(2)(G)`. So

    (2)  dim ker(d_1 on L) = c - 1 + b_0^(2)(G).

*Maps between `K` and `L`.* All maps are given by finitely many finite patterns or by bounded lengths, so they are bounded.
- `f_1 : C_1(K) -> C_1(L)` sends the edge `(z, s)` to the chain of `pi(p_s(z), z)`.
- `f_2 : C_2(K) -> C_2(L)` sends the 2-cell `(z, r)` to the 2-cell `(z, r)` if it is broken, and to 0 otherwise.
- `g_1 : C_1(L) -> C_1(K)` sends the edge of `(h, z)` to the chain of the path that starts at `z` and reads `h`.

`f_1` and `g_1` keep the end points, and `d f_2 = f_1 d`, because the product of the words along the boundary of `(z, r)` is `a(r, z)`.

*Second homology.* Let `H_2(K)` be the orthogonal complement of the closure of the finite 2-cycles in `ker(d_2 on K)`; its dimension is `b_2^(2)(G)`. By the first proof no nonzero element of `H_2(K)` is supported on unbroken 2-cells. (All edges are
tame here.) So `f_2` is injective on `H_2(K)`, and it maps `ker d_2` to `ker d_2`. So

    (3)  dim ker(d_2 on L) >= b_2^(2)(G),   and   dim cl d_2 C_2(L) <= sum of err(r) - b_2^(2)(G).

*First homology.* `g_1` maps `ker(d_1 on L)` to `ker(d_1 on K)`. Let `k` be in `ker(d_1 on L)` with `g_1 k` in `cl d_2 C_2(K)`. Then `f_1 g_1 k` is in `cl f_1 d_2 C_2(K)`, which is contained in `cl d_2 C_2(L)`. For every edge `E` of `L`
the chain `E - f_1 g_1 E` is a finite 1-cycle, so a boundary of a finite 2-chain, as `L` is simply connected. As `1 - f_1 g_1` is bounded, `k - f_1 g_1 k` is in `cl d_2 C_2(L)`. So `k` is in `cl d_2 C_2(L)`. And `g_1` maps `cl d_2 C_2(L)` to `cl d_2 C_2(K)`, because finite closed paths in `K` are boundaries. So `g_1` induces an
injective map from `ker(d_1 on L)` modulo `cl d_2 C_2(L)` to `ker(d_1 on K)` modulo `cl d_2 C_2(K)`. The second space has dimension `b_1^(2)(G)`. So

    (4)  dim ker(d_1 on L) - dim cl d_2 C_2(L) <= b_1^(2)(G).

*End.* By (2), (3), (4)

    cost(X) - 1 + b_0^(2)(G) <= c - 1 + b_0^(2)(G) <= b_1^(2)(G) + sum of err(r) - b_2^(2)(G).   QED

## 4. The consequences

1. and 2. follow with Gaboriau's inequality `cost(X) >= 1 + b_1^(2)(G) - b_0^(2)(G)` (*Invariants l2 de relations d'equivalence et de groupes*, Corollaire 3.23). In 1 the reroutings with small defect may use different actions; the cost of `G` is
the infimum over all free actions. 3. If the cost of an action is `1 + b_1^(2)(G) - b_0^(2)(G) + t`, then its reroutings have defect at least `t`. 4. By the theorem every free action has cost at most, hence equal to, `1 + b_1^(2)(G) - b_0^(2)(G)`.
The reroutings for right-angled Artin groups in the first proof exist over every free action.
