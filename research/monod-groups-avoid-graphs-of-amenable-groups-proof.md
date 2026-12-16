---
rg: 2
id: monod-groups-avoid-graphs-of-amenable-groups-proof
kind: route
title: The fixed subtrees of the generators meet in a cyclic pattern, and the generator whose subtree is farthest from a given vertex forces a pair whose squares generate a free group to fix a vertex
target: monod-groups-avoid-graphs-of-amenable-groups
requires: []
---
Notation as in the target. Indices are in `Z/n`, `n >= 9`. We write `x_i`, `y_i` also for their images under `f`, and `P_i = <x_i, y_i> <= Gamma`.

## 1. Part 1

**No generator is killed.** Suppose `f(x_i) = 1` or `f(y_i) = 1` for some `i`. The relation `[y_(i-1), x_i] = y_i` shows that `f(x_i) = 1` implies `f(y_i) = 1`. If `f(y_i) = 1`, then
`[y_i, x_(i+1)] = y_(i+1)` gives `f(y_(i+1)) = 1`. So `f(y_j) = 1` for all `j`, and `[y_(j-2), x_j] = x_j` gives `f(x_j) = 1` for all `j`. So `f` is trivial, against the hypothesis. (This is Monod's Lemma 4.)

**`P_i` is infinite.** Suppose `P_i` is finite. Then `y_i` has finite order. The relation `y_(j-2) y_j y_(j-2)^(-1) = y_j^2` shows: if `y_(j-2)` has finite order `N`, then `y_j^(2^N) = y_j`, so the order of `y_j` is finite and divides `2^N - 1`.
Going around the cycle, all `y_(i+2m)` have finite order `N_m`, `N_m` divides `2^(N_(m-1)) - 1`, and `N_m > 1` because no generator is killed. Let `p` be the smallest prime that divides some `N_m`, and choose such an `m`. Then `p` is
odd, and the order of `2` modulo `p` is at least `2`, at most `p - 1`, and divides `N_(m-1)`. So `N_(m-1)` has a prime divisor smaller than `p`, a contradiction. (This is Higman's argument.)

**`P_i` is free abelian of rank two.** Let `C` be the kernel of `Z^2 -> P_i`, `(s,t) -> x_i^s y_i^t`. Conjugation by `x_(i-2)` and `y_(i-1)` maps `P_i` to itself: `x_(i-2)` fixes `x_i` and sends `y_i` to `x_i y_i`, and `y_(i-1)` fixes `y_i`
and sends `x_i` to `x_i y_i`. So `C` is invariant under the matrices `(1 1; 0 1)` and `(1 0; 1 1)`. As `P_i` is infinite, `C` spans a proper subspace of `Q^2` that is invariant under both matrices. The only invariant
line of the first is spanned by `(1,0)`, and that of the second by `(0,1)`. So `C = 0`.

**The free group.** So `<x_(i-2), y_(i-1)>` acts on `P_i = Z^2` by conjugation, and `x_(i-2)^2`, `y_(i-1)^2` act as `(1 2; 0 1)` and `(1 0; 2 1)`. These two matrices are a basis of a free group (Sanov). So
`x_(i-2)^2` and `y_(i-1)^2` are a basis of a free group. Replace `i` by `i + 2`. This proves part 1.

## 2. A lemma on a graph

Let `B` be the graph with vertex set `{x_i, y_i : i in Z/n}` and the edges

`x_i -- y_i`, `y_i -- y_(i+1)`, `y_i -- x_(i+1)`, and `a -- b` for `a` in `{x_i, y_i}`, `b` in `{x_(i+2), y_(i+2)}`.

**Lemma 1.** Let `C` be a set of vertices of `B` that contains for no `i` both `x_i` and `y_(i+1)`. If `n` is even, suppose that `C` is different from `{y_i : i in Z/n}`. Then the complement `R` of `C` is not empty, and the subgraph of `B` spanned by
`R` is connected.

*Proof.* If `R` contains no `y_i`, then `C` contains all `y_i`, so it contains no `x_i`, and `C = {y_i}`. Then `n` is odd, `R = {x_i}`, and the edges `x_i -- x_(i+2)` connect `R`.

Suppose `R` contains some `y_i`. Let `y_j` be in `R` and let `y_t` be the next one, that is, `j < t <= j + n`, `y_t` is in `R`, and `y_s` is in `C` for `j < s < t`. For these `s` the vertex `x_(s-1)` is not in `C`. So `x_j, ..., x_(t-2)` are in `R`. We show that
`y_t` and all elements of `R` among `x_j, ..., x_(t-1)` are connected to `y_j` in `R`. For `x_j` and `x_(j+1)` there are the edges `x_j -- y_j` and `y_j -- x_(j+1)`. For `j + 2 <= s <= t - 1` there is the edge `x_(s-2) -- x_s`,
and `x_(s-2)` is in `R` because `s - 2 <= t - 3`; use induction on `s`. If `t = j + 1`, there is the edge `y_j -- y_t`. If `t >= j + 2`, there is the edge `x_(t-2) -- y_t`, and `x_(t-2)` is in `R`. Going once around the cycle we reach
all elements of `R`. ∎

## 3. Fixed subtrees

Let `Gamma` act on a tree `T` without inversions. For `g` in `Gamma` let `Fix(g)` be the set of fixed points, which is empty or a subtree. We use the following standard facts. If `g` fixes no vertex, then it translates an axis by some length `l(g) > 0`, `l(g^2) = 2 l(g)`, and `l` is
invariant under conjugation. If `g` fixes a vertex `p` and maps a nonempty subtree `S` to itself, then `g` fixes the vertex of `S` closest to `p`.

**Lemma 2.** Every `x_i` and every `y_i` fixes a vertex of `T`. If two generators are joined by an edge in `B`, then they have a common fixed vertex.

*Proof.* `x_i` and `y_i` are conjugate to their squares, by `y_(i-2)`. So `l = 2l`, and they fix vertices. As `y_i` commutes with `x_i`, it maps `Fix(x_i)` to itself, so it fixes a vertex there. So `T_i = Fix(x_i) ∩ Fix(y_i)` is not empty. This is the set of
fixed points of `P_i`.

* `x_(i-2)` and `y_(i-1)` normalize `P_i`, so they map `T_i` to itself, and each of them fixes a vertex of `T_i`. This gives the pairs `x_(i-2), x_i`; `x_(i-2), y_i`; `y_(i-1), x_i`; `y_(i-1), y_i`.
* Let `h = y_(i-2)`. Then `h P_i h^(-1) = {g^2 : g in P_i}` is contained in `P_i`, so `h T_i`, the set of fixed points of `h P_i h^(-1)`, contains `T_i`. Let `p` be a vertex fixed by `h` and let `q` be the vertex of `T_i` closest to `p`. Then
  `hq` is the vertex of `h T_i` closest to `hp = p`, and `d(p, hq) = d(p, q)`. As `q` is in `h T_i` and has the same distance from `p`, uniqueness gives `hq = q`. So `h` fixes a vertex of `T_i`. This gives the pairs `y_(i-2), x_i` and `y_(i-2), y_i`. ∎

**Lemma 3.** For every edge `e` of `T` let `C_e` be the set of generators that fix `e`. Suppose that for every `e` the set `C_e` contains for no `i` both `x_i` and `y_(i+1)`, and that, if `n` is even, `C_e` is different from
`{y_i : i in Z/n}`. Then `f(G_n)` fixes a vertex.

*Proof.* For a vertex `t` let `D(t)` be the sum of the distances `d(t, Fix(g))` over the `2n` generators `g`. Let `t` be a vertex for which `D(t)` is minimal, and suppose `D(t) > 0`. Then some generator `g` does not fix `t`. Let `e` be the first edge of the path from `t` to `Fix(g)`, and
`t'` its other end. Then `g` does not fix `e`. For every generator `g'` outside `C_e`, `Fix(g')` lies in one of the two parts into which `T` falls when the open edge `e` is removed. If `g'` and `g''` are joined in `B`, their
fixed subtrees meet by Lemma 2, so they lie in the same part. By Lemma 1 all these `Fix(g')` lie in the same part as `Fix(g)`, the part of `t'`. So `d(t', Fix(g')) = d(t, Fix(g')) - 1` for all `g'` outside `C_e`, and `d(t', Fix(g')) = 0` for `g'` in `C_e`.
So `D(t') < D(t)`, a contradiction. So `D(t) = 0`. ∎

## 4. Parts 2 and 3

**Part 3.** By part 1 an edge stabilizer without nonabelian free subgroups does not contain both `x_i` and `y_(i+1)`. Let `n` be even. Then `a_j -> y_(2j)` defines a homomorphism from `Hig_(n/2)` to `G_n`, because `[y_(2j-2), y_(2j)] = y_(2j)`. If all `y_i`
fixed an edge `e`, we would get a homomorphism from `Hig_(n/2)` to the stabilizer of `e`, which is not trivial because `f(y_0)` is not trivial. This is excluded by hypothesis. So Lemma 3 applies.

**Part 2.** Fix a vertex `r` of the tree. Among the `2n` generators take one, `g`, for which `d(r, Fix(g))` is largest, and let `p` be the vertex of `Fix(g)` closest to `r`. We show that every generator `g'` that is joined to `g` in `B` fixes `p`. By Lemma 2 there is a vertex `q` fixed by `g` and `g'`. The path from `r` to
`q` passes through `p`, and through the vertex `p'` of `Fix(g')` closest to `r`. By the choice of `g`, `d(r, p') <= d(r, p)`. So `p` lies on the path from `p'` to `q`, both of which are fixed by `g'`. So `g'` fixes `p`.

If `g = x_i`, then `x_(i-2)` and `y_(i-1)` are joined to `g`. If `g = y_i`, then `x_i` and `y_(i+1)` are joined to `g`. In both cases these are two generators `x_j`, `y_(j+1)` that fix `p`. The last sentence of part 2 follows from part 1.

## 5. The corollary

*Members.* Groups without nonabelian free subgroups are in `T_n` by part 1. For groups with the Haagerup property this is Monod's Theorem 2 (i), since the property passes to subgroups. A group is locally indicable if every nontrivial finitely generated subgroup maps onto `Z`; `G_n` is
perfect, since every generator is a commutator, so it has no nontrivial image in such a group.

*Subgroups, products, extensions.* Subgroups and products are clear. If `N` is normal in `Gamma` and `N`, `Gamma/N` are in `T_n`, then the image of `G_n` in `Gamma/N` is trivial, so it lies in `N`, so it is trivial.

*Local embeddings.* Suppose that for every finite subset `F` of `Gamma` there are a group `Lambda` in `T_n` and an injective map `F -> Lambda` that respects all products `ab = c` with `a, b, c` in `F`. Let `f : G_n -> Gamma` be a homomorphism. Let `F` contain `1`, the images of the generators and their inverses, and
the images of all initial segments of the defining relators, which are finitely many. The map `F -> Lambda` sends the images of the generators to elements that satisfy the defining relations. So it gives a homomorphism `G_n -> Lambda`, which is trivial. As the map is injective, `f` is trivial.
Residually `T_n`-groups and direct limits of `T_n`-groups have this local property, and residually finite groups are residually `T_n`, because finite groups contain no free groups. For residually `T_n`-groups use that `T_n` is closed under finite products.

*Graphs of groups.* The fundamental group acts without inversions on the Bass--Serre tree. The vertex and edge stabilizers are conjugates of the vertex and edge groups. By part 3 the image of `G_n` lies in a vertex stabilizer, so it is trivial.

*Amalgams with a map to a group in `T_n`.* The kernel `N` of the map meets all conjugates of `V` and of `V'` trivially. So `N` acts freely on the Bass--Serre tree, and it is a free group. Free groups are residually finite, so `N` is in `T_n`. The image of the map is in `T_n`. Use extensions. For a double use the folding map to `V`.
