---
rg: 2
id: broken-2-cells-at-least-second-l2-betti-number-proof
kind: route
title: Rerouting is a chain map homotopic to the identity that kills the unbroken 2-cells, so an L2 2-cycle carried by unbroken cells is a limit of finite cycles
target: broken-2-cells-at-least-second-l2-betti-number
requires: []
---

Notation as in the claim. Words are read from right to left, as in Son's paper. Write `err(u) = mu{x : a(u, x) is not 1}` for `u` in `F(S)`. As `G` acts freely and `a` is a
cocycle,

    (1)  err(uv) <= err(u) + err(v),   err(u^-1) = err(u),   err(g k g^-1) = err(k) for k in ker q.

A cocycle is given by its values `p_s(x) = a(s, x)` for `s` in `S`. These can be any Borel functions with `q(p_s(x)) = s`. Below we also use partial products: `a(u, x)` is
the word read along the rerouted path of `u` that starts at `x`.

## 1. The lower bound

For `x` in `X` let `K_x` be the Cayley complex of `P` drawn on the orbit `Gx`: its vertices are the points `z` of the orbit, `(z, s)` is an edge from `z` to `sz`, and
`(z, r)` is a 2-cell attached along the path that starts at `z` and reads `r`. The action is free, so `K_x` is the usual Cayley complex. It is simply connected and depends
only on the orbit. Let `d` be its boundary maps and `C_i(x)` the Hilbert space of square-summable `i`-chains. Let `Z(x)` be the space of finite 2-cycles, `cl Z(x)` its closure, and

    H(x) = ker(d : C_2(x) -> C_1(x)), minus (orthogonally) cl Z(x).

To get a contractible free `G`-complex one adds cells of dimension at least 3, and the image of the 3-chains is `Z(x)`. So `H(x)` is the second reduced L2-homology of `G`,
and its von Neumann dimension is `b_2^(2)(G)` (Lueck, *L2-Invariants*, Chapter 6, if infinitely many 3-cells are needed).

*Trace.* Consider measurable families `T = (T_x)` of bounded operators between the spaces `C_i(x)`, uniformly bounded, with `T_x` depending only on the orbit. For `T_x : C_2(x) -> C_2(x)` put

    Tr T = sum over r in R of the integral of < T_x (x, r), (x, r) > dmu(x).

By invariance of `mu`, `Tr(T*T) = Tr(TT*)`. So equivalent projections have the same trace. The projection onto `H(x)` has trace `b_2^(2)(G)`, because all `K_x` are the
same complex.

*Cutting off.* Let a rerouting be given and `e > 0`. The words `p_s(x)` take countably many values, so there is a finite set `Q` of words with
`mu{x : p_s(x) not in Q} < e` for all `s`. Call the edge `(z, s)` *tame* if `p_s(z)` is in `Q`. Call the 2-cell `(z, r)` *good* if it is not broken and all its edges are tame, and *bad*
otherwise. The projection onto the span of the bad cells has trace at most

    sum over r of (err(r) + |r| e).

*Rerouting of chains.* Let `f(z, s)` be the 1-chain of the path that starts at `z` and reads `p_s(z)` if `(z, s)` is tame, and `f(z, s) = (z, s)` otherwise. Both have the boundary of `(z, s)`.
Up to translation there are only finitely many differences `(z, s) - f(z, s)`. They are finite 1-cycles in a simply connected complex. So for each type we can choose a finite 2-chain with
this boundary, and get `h(z, s)` with

    (2)  d h = 1 - f  on 1-chains.

`f` and `h` are given by finitely many finite patterns, so they extend to bounded families as above.

*Good cells.* Let `c = (z, r)` be good. Then `f(dc)` is the chain of the path that starts at `z` and reads the unreduced product of the words along the boundary. This
product is `1` in the free group, so the path can be contracted by removing pieces that go along an edge and back at once. So `f(dc) = 0`. By (2)

    d(c - h d c) = dc - (1 - f) dc = 0,   so  c - h d c  is in Z.

Now let `k` be in `ker d`, square-summable and supported on good cells. Then `k = k - h d k` is the limit of the finite partial sums of `sum k_c (c - h d c)`, because
`1 - h d` is bounded. So `k` is in `cl Z`. In particular **no nonzero element of `H(x)` is supported on good cells**.

*End.* So the projection `B` onto the bad cells is injective on `H`. By polar decomposition of `B` restricted to `H`, the projection onto `H` is equivalent to a subprojection of `B`. So

    b_2^(2)(G) <= sum over r of (err(r) + |r| e).

Let `e` go to `0`. This proves Theorem 1.

## 2. Triangle-free right-angled Artin groups

Let `V` and `E` be the vertices and edges of `L`, and `c` the number of components. As `L` has no triangles it is its own flag complex, so `b_2^(2)(A_L) = b_1(L) = |E| - |V| + c`
(M. Davis and I. Leary, *The l2-cohomology of Artin groups*). By Theorem 1 it remains to find reroutings with at most `b_1(L) + |V| t` broken 2-cells, for every `t > 0`.

Take any free action of `A_L` and a spanning forest of `L`. Order `V` so that every vertex `b` that is not the first one of its component has exactly one earlier neighbour `a = a(b)` in the forest.
Go through `V` in this order. For the first vertex of a component put `p_b(x) = b`. Now let `b` have the earlier neighbour `a`, for which `p_a` is already defined. The element `a` has infinite order,
so there is a Borel set `B` with `mu(B) <= t` such that for almost every `x` some `a^(-k) x` with `k >= 0` is in `B`. Let `k(x)` be the least such `k`; on the exceptional null set, which we take `A_L`-invariant, put `p_b(x) = b`. Define

    p_b(x) = a(a^k, b a^(-k) x) . b . a(a^k, a^(-k) x)^(-1),   k = k(x).

The values of the cocycle on powers of `a` depend on `p_a` only. This word leads from `x` back to `a^(-k) x`, along `b` to `b a^(-k) x`, and by `a^k` to
`a^k b a^(-k) x = b x`. So it is allowed. In words: `b`-edges are kept only over `B`, and all others are pushed along `a` until they reach one of these.

Let `ax` be outside `B`. Then `k(ax) = k(x) + 1`, and with `k = k(x)`

    a(a^(k+1), a^(-k) x) = p_a(x) a(a^k, a^(-k) x),
    a(a^(k+1), b a^(-k) x) = p_a(bx) a(a^k, b a^(-k) x).

So `p_b(ax) p_a(x) = p_a(bx) p_b(x)`, and the 2-cell of the relator `[a, b]` at this place is not broken. By (1) it does not matter how the commutator is written. So `err([a, b]) <= mu(B) <= t` for each of the
`|V| - c` edges of the forest. The other `|E| - |V| + c = b_1(L)` relators have error at most 1. This proves Theorem 2. For the product of two free groups `L` is the complete bipartite graph.

## 3. Defect zero

1. Let `td(P) = 0` and let `w` be in `ker q`. Then `w` is a product of `N` conjugates of relators and their inverses, so by (1) `err(w) <= N` times the maximum of the `err(r)`. So for every finite subset
of `ker q` there are reroutings with small error on all of it. For another finite presentation `<S' | R'>` choose words in `F(S')` for the elements of `S` and words in `F(S)` for those of `S'`. This gives homomorphisms
`j : F(S) -> F(S')` and `i : F(S') -> F(S)` over `G`. Put `a'(s', x) = j(a(i(s'), x))` for `s'` in `S'`. This is a rerouting for `S'`, and `a'(u, x) = j(a(i(u), x))`. So the error of `r'` is at most
`err(i(r'))`, and `i(r')` is in `ker q`. Soficity is Son's Proposition 3.2.

2. *Treeable implies no broken cells.* Let the orbit relation of a free action have a treeing. Give each of its edges, in one direction, a word in `F(S)` that leads from one end to the
other, and the inverse word in the other direction. Let `p_s(x)` be the product of the words along the path in the tree from `x` to `sx`. The rerouted boundary of a 2-cell is a closed path in a tree, so its
word is `1`.

*Conversely*, let `err(r) = 0` for all `r`. By (1), for almost all `x`, `a(w, x) = 1` for all `w` in `ker q`. So `a` defines a cocycle `G x X -> F(S)`. Let `Y` be a free
probability-measure-preserving action of `F(S)`. Then `g(x, y) = (gx, a(g, x) y)` is a free action of `G` on `X x Y`. As `a(g, x) x = g x`, its orbit relation is contained in that of the diagonal action of
`F(S)` on `X x Y`, which is free and so has a treeing. Subrelations of treeable relations are treeable (Gaboriau, *Cout des relations d'equivalence et des groupes*, Theoreme IV.4). So `G` is treeable.

3. Let `G` be approximately treeable (Goldbring--Seward--Tucker-Drob, Section 2.5): for some free action, every finite subset `D` of `G` and every `e > 0` there is a measurable forest in the orbit relation such
that with probability at least `1 - e` all points `gx` with `g` in `D` are in one component. Let `D` be the set of all `q(v)` for final segments `v` of relators. Give words to the edges of the forest as in 2. Let
`p_s(x)` be the product along the path in the forest from `x` to `sx` if there is one, and `p_s(x) = s` otherwise. Then the 2-cell of `r` at `x` is not broken if its vertices are in one component. So `td(P) = 0`.

4. This is Son's Proposition 8.1, and Section 7 for one relator (for the presentations used there, hence for all finite ones by part 1). If the relator is a power `s^m` of a generator, choose one point in each `s`-orbit (it has `m` points) and put
`p_s(x) = s^(1-m)` there, `p_s(x) = s` elsewhere and `p_t(x) = t` for the other generators. Then no 2-cell is broken. QED

## 4. The remark on dimension two

Let `G` be infinite with property (T) and a finite 2-dimensional `K(G,1)`. Then `b_0^(2) = b_1^(2) = 0` and `b_1(G) = 0`, so `b_2^(2)(G)` is the Euler characteristic `1 + b_2(G)`.
