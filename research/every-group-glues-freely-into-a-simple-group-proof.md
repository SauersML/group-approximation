---
rg: 2
id: every-group-glues-freely-into-a-simple-group-proof
kind: route
title: "Choose the amalgamated free group one element at a time, so that every nontrivial word kills everything"
target: every-group-glues-freely-into-a-simple-group
requires:
  - tree-stable-properties-survive-higman-embedding
---

**Credit.** The gluing of `G * F_2` and `F_2` to a simple group with two generators is a theorem of D. Meier, Proc. Amer. Math. Soc. 93 (1985), 387-392. The proof below was found without his paper, which we have not seen.

**Idea.** Take two finitely generated groups `A` and `B`, each with enough free room. We build isomorphic free subgroups `C_A < A` and `C_B < B` as unions of finitely generated ones, and glue along them. A word `w = a_1 b_1 ... a_n b_n` moves an element of the edge group step by step: conjugate by `b_n`, translate from `B` to `A`, conjugate by `a_n`, translate back, and so on. All translations that are needed here are still free to choose. So we can arrange that `w c w^-1 c^-1` is conjugate to any wanted element. Camm (1953) made simple groups by gluing two free groups along subgroups of infinite rank; the proof here is in the same spirit, with a given group inside one factor. The theorem with its parts 1 to 3, and the properties torsion-free and `cd <= n`, are proved here with standard facts. The bound for `asdim` uses a theorem of Dranishnikov. The page in `requires` is used only for the other properties in Section 4.

## 0. The setting

`G` is a finitely generated group with generators `g_1, ..., g_m`, all different from `1`, and `m >= 1` (the case `G = 1` is at the end of Section 3). Put

```text
A = G * <u> * <v>,        B = <x> * <y>,        u, v, x, y of infinite order.
```

**The tree.** `T` is the following graph. Its vertices are the elements of `A` (*points*) and the cosets `aG` (*cones*). Its edges join `a` to `au` (label `u`), `a` to `av` (label `v`), and `a` to `aG`. This is a tree, because `A` is the free product of `G`, `<u>` and `<v>`. `A` acts from the left, freely on points and on edges, without inversions; the stabilizer of `aG` is `aGa^-1`. Every point has five edges: `u` out, `u` in, `v` out, `v` in, and one to a cone. The path from `a` to `ab` *reads* `b`.

**Quotients.** Let `D <= A` act freely on `T`. Write `T/D` for the quotient graph, with base point `*`, the image of `1`. Its points are the cosets `Da`. It is a graph with fundamental group `D`. For each cone of `T/D` we fix one `a` with `aG` over it. Its edges correspond to the elements `g` of `G`: the edge from the point `Dag` gets the label `g`. Another choice of `a` multiplies all labels at this cone from the left by one element of `G`, and this changes nothing below.

**Folded graphs.** This is a finite connected graph `Δ` with vertices of two kinds, points and cones; directed edges with label `u` or `v` between points; and edges from points to cones with labels in `G`; such that each point has at most one edge of each of the five kinds, and the edges at one cone have different labels. A path from point to point reads an element of `A`: passing a cone, in by the edge `g` and out by the edge `h`, reads `g^-1 h`. Finite connected subgraphs of `T/D` that contain a point are folded.

**Lemma 1.** *Let `Δ` be a folded graph with a base point `*`. Reading is an injective homomorphism `π_1(Δ, *) -> A`. Its image `D` acts freely on `T`, and `Δ` is a subgraph of `T/D` (up to the choice of labels at the cones) with the same base point and the same fundamental group.*

*Proof.* Map the universal cover of `Δ` to `T`: a lift of `*` goes to `1`, and then follow the labels. At a cone that is entered from the point `a` by the edge `g`, the edge `h` goes to the point `a g^-1 h`. So the map is injective near every vertex. A map of trees that is injective near every vertex sends reduced paths to reduced paths, so it is injective. Let `W` be its image. The map is equivariant for the reading homomorphism, and `π_1(Δ)` acts freely on the universal cover. So reading is injective, and `D` acts freely on the subtree `W`, with quotient `Δ`. If `d` in `D` fixes a vertex of `T`, it fixes the nearest vertex of `W`, so `d = 1`. So `D` acts freely on `T`, and `Δ = W/D` lies in `T/D`. QED

**uv-components.** Take all points of `T/D` and all edges with label `u` or `v`. The components of this graph are the *uv-components*. Every vertex has degree 4 in it (a loop counts twice).

**Definition.** `D <= A` is **good** if it is finitely generated, acts freely on `T`, and all uv-components of `T/D` are infinite. A good subgroup is free. It has infinite index in `A`, because `T/D` has infinitely many points.

For `B` we use the same words with the Cayley tree of `B`, the letters `x, y`, and no cones. Then `D <= B` is good if and only if it is finitely generated of infinite index. All lemmas below hold for `B` with the same proof.

**Hanging trees.** Let `D` be good, and let `Σ` be a finite connected subgraph of `T/D` that contains `*` and carries the whole fundamental group. (It exists because `D` is finitely generated, and it can be made larger by any finite set.) Then every edge outside `Σ` cuts `T/D` into two parts, and the part without `Σ` is a tree. So:

- a reduced path that has left `Σ` never comes back, and each further step increases its distance from `Σ`, the *depth*, by one;
- if two reduced paths start in `Σ` and pass through the same vertex `z` outside `Σ`, then the parts between their last vertex in `Σ` and `z` are equal.

## 1. Adding one free letter

**Lemma 2.** *Let `D` be good. Let `p_1, ..., p_k` be in `A` with `k` different cosets `D p_i`, and `q_1, ..., q_k` in `A` with `k` different cosets `D q_i`. Let `E` be a finite subset of `A` that does not meet `D`. Then there is an element `t` of `<u, v>` such that*

```text
D' = < D, p_1 t q_1^-1, ..., p_k t q_k^-1 >
```

*is good, is the free product of `D` and the free group on the `k` elements `p_i t q_i^-1`, and does not meet `E`.*

*Proof.* Choose `Σ` as above so large that it contains the images of the paths in `T` from `1` to all `p_i`, all `q_i` and all elements of `E`.

*Step 1: a word that leads out.* We claim: for every set `V` of points of `Σ` there is a reduced word `α_0` in `u, v` such that the path that reads `α_0` ends outside `Σ`, from every starting point in `V`.

We treat the points of `V` one after the other. Let `ω` be a reduced word that works for the first ones, and suppose that from the next one it ends in a point `z` of `Σ`. We look for a reduced path in the uv-component `Y` of `z` that starts at `z`, leaves `Σ`, and does not begin with the edge `e` by which `ω` came in. Then we append its word to `ω`; the earlier paths have started in `Σ` and left it, so they stay outside. Suppose that there is no such path. Let `Y'` be the component of `z` in `Y` without the edge `e`. All its points can be reached from `z` by reduced paths that avoid `e`, so `Y'` lies in `Σ` and is finite. `Y` is infinite, so `e` has only one end in `Y'`, namely `z`. So in `Y'` the point `z` has degree 3 and all other points have degree 4. Walk from `z` in `Y'` without turning back until a point is repeated. This gives a reduced closed path at `z` in `Y'` (to the circle, once around it, and back). After it, go through `e` and leave `Σ`, which is possible because `Y` is infinite and `Y'` lies in `Σ`: a shortest path in `Y` from `z` to a point outside `Σ` begins with `e`. The whole path is reduced, leaves `Σ`, and does not begin with `e`. Contradiction. (If `ω` is empty, there is no edge `e`, and a shortest path out of `Σ` will do.)

*Step 2: ends that lie alone.* The points `D p_i` and `D q_i` are in `Σ`. Let `α_0` be such a word for the points `D p_i`, and `β_0` one for the points `D q_i`. Let `ε` be the empty word or `v`, and `ε'` the empty word or `u`, chosen such that the following words are reduced, where `M` is larger than the lengths of `α_0 ε` and `β_0 ε'`:

```text
α = α_0 ε u^M v,        β = β_0 ε' v^M u.
```

Let `P_i` be the path from `D p_i` that reads `α`, with end `p_i^+`, and `Q_i` the path from `D q_i` that reads `β`, with end `q_i^+`. These are `2k` paths. All of them are outside `Σ` after at most `|α_0|` or `|β_0|` steps.

*Claim: each of the `2k` ends lies on no other of the `2k` paths, and its own path visits it only once.* The second part is clear, because the depth increases. For the first part let `R` and `R'` be two different paths among them, with words `ρ` and `ρ'`, and suppose that the end `z` of `R` lies on `R'`, as its vertex at time `s`. Then `z` is outside `Σ`, and from the last vertex in `Σ` on, `R` and the part of `R'` up to time `s` are equal. This common part contains the last `M + 1` steps of `R`. So the last `M + 1` letters of `ρ` are the letters of `ρ'` in the places `s - M, ..., s`.

- Let `ρ = ρ' = α`. The place `s` is larger than `M`, so it is not in `α_0 ε`. Its letter is `v`, so it is not in the block `u^M`. So `s` is the last place. Then `R` and `R'` read the same word and end in the same point. So they start in the same point. But the points `D p_i` are different. Contradiction.
- Let `ρ = α` and `ρ' = β`. The word `u^M v` stands in `β` with its last letter at the place `s > M`. The last letter of `β` is `u`, so `s` is in the block `v^M`, and the letter before it is `u`, so `s` is the first place of this block. Then `u^M` stands in `β_0 ε'`, which is shorter than `M`. Contradiction.
- The other two cases are the same with the roles exchanged.

*Step 3: gluing.* Let `Σ^+` be the union of `Σ` and the `2k` paths. This is a finite connected subgraph of `T/D` with fundamental group `D`. By the claim each `p_i^+` has only one edge in `Σ^+`, the last edge of `P_i`, which is a `v`-edge coming in. Each `q_i^+` has only one edge, a `u`-edge coming in. All these `2k` points are different. Put

```text
t = α v v β^-1.
```

This word is reduced, because `α` ends with `v` and `β^-1` begins with `u^-1`. For each `i` add to `Σ^+` a new point `z_i`, a `v`-edge from `p_i^+` to `z_i` and a `v`-edge from `z_i` to `q_i^+`. The new graph `Δ'` is folded: at `p_i^+` there are now one `v`-edge in and one out, at `z_i` the same, and at `q_i^+` one `u`-edge in and one `v`-edge in.

The fundamental group of `Δ'` is the free product of `π_1(Σ^+) = D` and a free group with one generator for each `i`: go from `*` to `D p_i` along the image of the path from `1` to `p_i`, then along `P_i`, the two new edges and `Q_i` backwards to `D q_i`, and back to `*` along the image of the path from `q_i` to `1`. This loop reads `p_i t q_i^-1`. By Lemma 1 the reading is injective, `D'` is this free product, and `D'` acts freely on `T`.

*`D'` does not meet `E`.* Let `e` be in `E`. The path from `1` to `e` has its image in `Σ`, so in `Δ'`, and there it ends in the point `De`, which is different from `*`. But `Δ'` is a subgraph of `T/D'`. So `D'e` is different from `D'`.

*`D'` is good.* Let `Y` be a finite uv-component of `T/D'`. The graph `Δ'` carries the fundamental group of `T/D'`. If an edge of `Y` is not in `Δ'`, then behind it hangs a tree, and the part of `Y` in this tree is infinite, because there all degrees in `Y` are 4. So all edges of `Y` are in `Δ'`, and each point of `Y` has all its four `u`- and `v`-edges in `Δ'`. The points `p_i^+`, `q_i^+` and `z_i` have only two edges. So `Y` contains none of them, and `Y` lies in `Σ^+`. Then `Y` is also a finite uv-component of `T/D`. But `D` is good. Contradiction. QED

**Lemma 3.** *Let `D` be good and `a` in `A`, `a` not `1`. Then `g a g^-1` is not in `D` for some `g` in `A`.*

*Proof.* By goodness there is a reduced path of `u`- and `v`-edges that leaves `Σ`, and it can be continued without end. So there are points `Dg` of any depth. Take one whose depth is larger than the length of the path from `1` to `a`. If `g a g^-1` is in `D`, then `Dga = Dg`, and the path from `g` to `ga` has a closed image at `Dg`. The image is reduced, has positive length, and stays in a hanging tree. This is impossible. QED

**Lemma 4 (the start).** *The group `D_0 = < u, v g_1 v, v^2 g_2 v^2, ..., v^m g_m v^m, v^(2m+1) >` is good and free on these `m + 2` generators. The group `E_0 = < y x y, y^2 x y^2, ..., y^(m+1) x y^(m+1), x y x >` is good and free on these `m + 2` generators.*

*Proof.* For `D_0` take a circle of `2m + 1` edges with label `v`, with points `0, 1, ..., 2m`; a loop with label `u` at the point `0`, which is `*`; and for `j = 1, ..., m` one cone with two edges, to the point `j` with label `1` and to the point `2m + 1 - j` with label `g_j`. These `2m` points are different and not `0`, and `g_j` is not `1`, so the graph is folded. It has `3m + 1` vertices and `4m + 2` edges, so its fundamental group is free of rank `m + 2`. The `m + 2` given generators are read along loops that generate it: `j` steps, through the cone, and `j` steps home. A free group of rank `m + 2` is free on any `m + 2` generators. By Lemma 1 `D_0` is free on them and acts freely on `T`. A finite uv-component of `T/D_0` lies in this graph, as in the proof of Lemma 2, and has all degrees 4; but only the point `0` has degree 4, and it is joined to the point `1`. So there is none.

For `E_0` take the graph with loops at `*` that read the generators, where the `m + 1` first paths `y, y^2, ...` out of `*` are identified, and also the last ones. Its points are `*`; `c_1, ..., c_(m+1)` with `y`-edges `* -> c_1 -> c_2 -> ...`; `d_1, ..., d_(m+1)` with `y`-edges `... -> d_2 -> d_1 -> *`; `x`-edges `c_j -> d_j`; and two points on the loop `x y x`. It is folded, with `2m + 5` vertices and `3m + 6` edges. So the rank is `m + 2`, and we conclude as before. The first point after `*` on the loop `x y x` has no `x`-edge going out, so the graph is not the whole quotient, and the index is infinite. QED

## 2. The construction

We construct good subgroups `D_0 <= D_1 <= ...` of `A`, good subgroups `E_0 <= E_1 <= ...` of `B`, and isomorphisms `φ_i : D_i -> E_i`, each extending the one before. Put `S_i = A *_{φ_i} B`, and

```text
C_A = union of the D_i,   C_B = union of the E_i,   φ = union of the φ_i,   S = A *_φ B.
```

`S` is a quotient of every `S_i`, and all `S_i` are quotients of `A * B`. Let `φ_0` be an isomorphism that sends `v^(2m+1)` to `x y x`. Let `w_1, w_2, ...` be all elements of `A * B`.

**Proposition.** *Let `D_(i-1), E_(i-1), φ_(i-1)` be given. If `w_i` is not `1` in `S_(i-1)`, then there are `D_i, E_i, φ_i` such that the normal closure of `w_i` in `S_i` is `S_i`.*

If `w_i = 1` in `S_(i-1)`, we change nothing.

*Proof.* **A good form for the word.** We may replace `w_i` by any element of its normal closure in `S_(i-1)`. Write `D, E` for `D_(i-1), E_(i-1)`. If `w_i` is conjugate to an element `a` of `A`, then by Lemma 3 it is conjugate to an element `a'` of `A` outside `D`. Take `b` in `B` outside `E`. Then `a' b a'^-1 b^-1` is in the normal closure. In the same way for `B`. In all other cases `w_i` is conjugate to a cyclically reduced element. So in all cases we may suppose

```text
w = a_1 b_1 a_2 b_2 ... a_n b_n,    n >= 1,    all a_j in A outside D,    all b_j in B outside E.
```

**One element of `A`.** Let `r` be in `A` such that `r^-1 a_1` is not in `D`. *We can extend `D, E, φ` such that `r` lies in the normal closure of `w`. Finitely many given elements outside `D` or `E` stay outside.*

By Lemma 2, applied `n` times in `A`, there are `t_1, ..., t_n` such that `D` and the `2n` elements

```text
t_1,   c = a_1 t_1 a_1^-1 r,        and   t_j,   h_j = a_j t_j a_j^-1   for j = 2, ..., n
```

generate a good group `D'`, the free product of `D` and the free group on these elements. Indeed for `j >= 2` we use the pairs `(p, q) = (1, 1), (a_j, a_j)`, and `D` is not `D a_j`. For `j = 1` we use `(1, 1)` and `(a_1, r^-1 a_1)`, because `c = a_1 t_1 (r^-1 a_1)^-1`; and `D` is neither `D a_1` nor `D r^-1 a_1`. In each application the elements `a_j`, `r^-1 a_1` and the other given elements are put into the finite set that is avoided. So the conditions stay true for the next one.

In the same way there are `s_1, ..., s_n` in `B` such that `E` and the `2n` elements `s_j`, `f_j = b_j s_j b_j^-1` (`j = 1, ..., n`) generate a good group `E'`, the free product of `E` and the free group on these elements. Extend `φ` to an isomorphism `D' -> E'` by

```text
t_j -> f_j   (j = 1, ..., n),      h_j -> s_(j-1)   (j = 2, ..., n),      c -> s_n.
```

In the new amalgamated product we compute `w c w^-1` from the inside:

```text
c = s_n,     b_n s_n b_n^-1 = f_n = t_n,     a_n t_n a_n^-1 = h_n = s_(n-1),
b_(n-1) s_(n-1) b_(n-1)^-1 = f_(n-1) = t_(n-1),   ... ,   b_1 s_1 b_1^-1 = f_1 = t_1,
so     w c w^-1 = a_1 t_1 a_1^-1.
```

So the normal closure of `w` contains

```text
w c w^-1 c^-1 = (a_1 t_1 a_1^-1) r^-1 (a_1 t_1 a_1^-1)^-1,
```

and so it contains `r`.

**All of `A`.** `D` has infinite index in `A`. A group is not a finite union of cosets of subgroups of infinite index (B. H. Neumann). So there is an `r_0` in `A` that lies neither in `a_1 D` nor in one of the sets `a_1 D g^-1`, where `g` is one of the generators `g_1, ..., g_m, u, v` of `A`. Then `r_0^-1 a_1` and all `(r_0 g)^-1 a_1` are outside `D`. The elements `r_0` and `r_0 g` generate `A`. We apply the last step to them, one after the other; each time all these elements, all `a_j` and all `b_j` are kept outside. At the end the normal closure of `w` contains `A`.

**All of `B`.** The conjugate `b_1 a_2 b_2 ... a_n b_n a_1` of `w` has the same form with the roles of `A` and `B` exchanged. So in the same way we reach that the normal closure of `w` contains `B`. This gives `D_i, E_i, φ_i`. QED

## 3. The group S

- **Amalgam.** `φ` is an isomorphism from `C_A` to `C_B`. So `S` is an amalgamated product, it contains `A` and `B`, and so it contains `G`. `C_A` is not `A`: otherwise `A = D_i` for some `i`, because `A` is finitely generated, but `D_i` has infinite index. In the same way `C_B` is not `B`.
- **Free of infinite rank.** In every step with `w_i` not `1` in `S_(i-1)`, `D_i` is the free product of `D_(i-1)` and a free group of rank at least 2. There are infinitely many such steps, because every element of `A` except `1` is one of the `w_i`, and `A` embeds in `S_(i-1)`. So `C_A` is free of infinite rank.
- **Not finitely presented.** `S` is the limit of the surjections `S_0 -> S_1 -> ...`. If it were finitely presented, then `S_i -> S` would be an isomorphism for some `i`. But for an element `d` of `C_A` outside `D_i`, the element `d φ(d)^-1` is not `1` in `S_i` and is `1` in `S`.
- **Simple.** Let `s` in `S` be different from `1`, and let `w_i` be a word for it. Then `w_i` is not `1` in `S_(i-1)`. So its normal closure in `S_i` is `S_i`, and in the quotient `S` it is `S`.
- **Two generators.** `S` is generated by `v` and `x`. Let `Q = <v, x>`. In `S` we have `x y x = v^(2m+1)`, so `y` is in `Q`, and `B <= Q`. So `E_0 = D_0` is in `Q`, and `Q` contains `u` and all `v^j g_j v^j`, so all `g_j`. So `A <= Q`.

This proves the theorem for finitely generated `G` different from `1`, with one gluing `S = (G * F_2) *_C F_2`.

**The case `G = 1`.** Take `A = <u> * <v>` without cones, `D_0 = < u, v^3 >`, `E_0 = < y x y, x y x >`, and `φ_0(v^3) = x y x`, `φ_0(u) = y x y`. The graph of `D_0` is a circle of three `v`-edges with a `u`-loop at `*`; the graph of `E_0` has 5 vertices and 6 edges. Both are folded, both groups are free of rank 2 and have infinite index. All of Section 2 holds with no `g_j`. In `S` the group `<v, x>` contains `y`, so it contains `B`, so `u`, so `A`.

**Countable `G`.** Let `G = {g_1, g_2, ...}`, with repetitions if necessary. In `G * <a> * <b>` the elements `b, a^-1 b a, a^-2 b a^2, ...` are a free basis of the group that they generate. So are the elements `a, g_1 b^-1 a b, g_2 b^-2 a b^2, ...`, because their images under the map that kills `G` are a free basis in `<a, b>`. Let `G_1` be the HNN extension with stable letter `s` and

```text
s b s^-1 = a,        s (a^-i b a^i) s^-1 = g_i b^-i a b^i     (i >= 1).
```

It contains `G` and is generated by `s` and `b` (Higman, Neumann and Neumann 1949). Now use `G_1` in the place of `G`.

## 4. The consequences

**Inheritance.** By construction `S` is made from `G` and free groups of rank 2 by free products, at most one HNN extension with free associated subgroups, and one amalgamated product over a free group. So part 2 of the theorem holds. The HNN extension does not occur if `G` is finitely generated.

**Rigid subgroups.** Let `R <= S` have a fixed point in all its actions on trees without inversions. A conjugate of `R` lies in `A` or in `B`. `B` is free and acts freely on a tree, so there `R` is trivial. A subgroup of `A` with this property is conjugate into `G_1` or trivial, by the action on `T`. A subgroup of `G_1` with this property is conjugate into `G * F_2`, and there into `G`, or trivial.

**The examples.**

- *Torsion-free:* finite subgroups are rigid.
- *`cd <= n`, for a fixed `n >= 2`, over any ring:* for amalgamated products and HNN extensions `cd` is at most the maximum of `cd` of the vertex groups and `1 + cd` of the edge group (Mayer and Vietoris). Here the edge groups are free.
- *Exactness, coarse embeddability into Hilbert space, finite decomposition complexity, Baum-Connes with coefficients:* these pass to subgroups and to all amalgamated products of countable groups, with the sources in [this proof](tree-stable-properties-survive-higman-embedding-proof.md). An HNN extension is a subgroup of an amalgamated product of two groups `G * Z` (same page, item 2), so they pass to HNN extensions too.
- *"Finitely generated and `asdim <= n`", for a fixed `n >= 2`:* here only finitely generated groups are glued. For finitely generated groups `A` and `B` and any
  common subgroup `C`, `asdim A *_C B <= max(asdim A, asdim B, asdim C + 1)` (A. Dranishnikov,
  https://arxiv.org/abs/0705.2546, Theorem 2.1). Here `asdim (G * F_2) <= max(asdim G, 1)`, and `C` lies in a free group
  of rank 2, so `asdim C = 1`. So `asdim S <= max(asdim G, 2)`.

**The transfer principle.** Let `P` be as in part 2, and let `Q` be a property that passes to subgroups. If every 2-generator simple group with `P` has `Q`, and `G` is a countable group with `P`, then `G` lies in such a simple group `S`. `S` has `Q`, and so has `G`. QED
