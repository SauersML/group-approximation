---
rg: 2
id: blocks-of-a-picture-carry-a-congruence-action
kind: route
title: Divide the symmetry group of the Cayley graph by its compact open normal subgroup, let the discrete quotient act on the blocks of the picture, correct this action, and apply the congruence subgroup theorem
target: finite-pictures-of-sl6z-are-arithmetic
requires:
  - bare-pictures-near-quotients-iff-models-correctable
  - flexible-p-stability-is-virtual-for-kazhdan-groups
  - thom-sl-and-sp-over-z-flexibly-p-stable
  - rigid-cayley-graph-is-approximable-iff-group-is-sofic
---
Notation of the target. `Γ = Aut(X)` with the topology of pointwise convergence, a locally compact group; `o` is a vertex, `K` its stabilizer, a compact open subgroup; `E` is the set of all `γ` in `Γ` for which `γo` is a neighbour of `o`. It is compact, and `E = E^-1 = KEK`. `[L, Section i]` is Section i of the route `large-balls-fix-the-labels-of-a-rigid-graph`. Groups act on finite sets from the right.

## 1. The blocks

*A torsion-free lattice.* Some subgroup `G_1` of finite index in `H` is isomorphic to a subgroup of finite index in `G`. Making it smaller we may assume that it is isomorphic to a subgroup of `G(3)`, so it is torsion-free (Minkowski). Then it embeds in `PSL(d,R)`, or in `Sp(2g,R)/{1,-1}`, as a lattice. These are connected simple Lie groups with trivial centre, not compact and not `PSL(2,R)`. By Margolis, Shepherd, Stark and Woodhouse, arXiv:2303.04843, Theorem 3.16 (2), which rests on Furman and on Bader, Furman and Sauer, `G_1` is graphically discrete: if it acts properly and cocompactly on a connected locally finite graph, then the automorphism group of the graph has a compact normal subgroup with discrete quotient. As a subgroup of `H` the group `G_1` acts on `X` by left translations, freely and with finitely many orbits. So `Γ` has a compact normal subgroup `C_0` with discrete quotient; `C_0` is open.

*The block group.* The blocks are the orbits of `C_0` on the vertices. They are finite, they are permuted by `Γ`, and since `Γ` is transitive they have one size `c`. Let `C` be the group of all elements of `Γ` that map every block to itself. It is closed, it contains `C_0`, so it is open, it is normal, and it is compact, since the orbit of `o` is finite. It has the same orbits as `C_0`. Put `Λ = Γ/C`, a discrete group, which acts faithfully on the graph `X̄` of the blocks. The stabilizer of the block `Co` is `K̄ = KC/C`: if `γo = c'o` with `c'` in `C`, then `γ` is in `CK = KC`. It is finite, since `K` is compact and `C` is open. Two different blocks `γCo` and `γ'Co` are joined if and only if `γ^-1γ'` is in `CEC`. The image `Ē` of `E` in `Λ` is finite, and `Ē = Ē^-1 = K̄ĒK̄`. If `K` is finite, then `Γ` is discrete, and we take `C_0 = C = 1` and `c = 1`.

*The lattice in Λ.* `G_1` acts freely on `X`, so it is a discrete subgroup of `Γ`, and `G_1 ∩ C` is finite. As `G_1` is torsion-free, `G_1 ∩ C = 1`, and `G_1` embeds in `Λ`. As `H` is transitive on `X`, `Γ = HK`, and `H` is a finite union of cosets `G_1h`. So `Λ` is a finite union of cosets of `G_1`, that is, `G_1` has finite index in `Λ`.

*Torsion-free groups.* Let `H` be torsion-free. The stabilizer in `H` of a block is `H ∩ KC`, which is finite, since `H` is discrete in `Γ` and `KC` is compact. So it is trivial, and `H` acts freely on the blocks. Two points of one block are `ho` and `h'o` with `h, h'` in `H`; then `h'h^-1` maps the block to itself, so `h' = h`. So `c = 1`, `C = 1`, and `Γ` is discrete with finite stabilizers.

*Stability.* By Thom's Theorem A the group `G` is flexibly P-stable, and it has property (T). `Λ` is commensurable with `G`. By `flexible-p-stability-is-virtual-for-kazhdan-groups` the group `Λ` is flexibly P-stable.

*Congruence.* Let `Δ` be a subgroup of finite index in `Λ`. Then `Δ ∩ G_1` is, as a subgroup of `G`, of finite index, and by the congruence subgroup theorem (Bass, Lazard, Serre; Mennicke; Bass, Milnor, Serre) it contains some `G(N)`. The *level* of `Δ` is the smallest such `N`.

## 2. An almost-action on the blocks of a picture

Let `Y_n` converge to `X`; we omit `n`. In [L, Section 5] the following is constructed from `C`. `s` is such that every element of `Γ` that fixes `B(o,s)` pointwise is in `C`. At a good vertex `y` there are rooted isomorphisms `ψ` from a large ball around `o` to a ball around `y`. A *frame* over `y` is a pair `(y,φ)` where `φ` is the restriction of such a `ψ` to `B(o,s)`; then `ψ` *extends* the frame. The class `[y,φ]` is the set of all frames `(ψ(c'o), ψc')`, `c'` in `C`. `P` is the set of the classes of the frames over vertices around which everything is good up to a certain distance, and `[y,φ].γ = [ψ(γo), ψγ]`. It depends only on the image of `γ` in `Λ`. In [L, Section 5] this is done for a finite set `W` of elements `γ` and all products of them with elements of `C`; we take `W` with representatives of all elements of `K̄` and `Ē`. So the formula may be used for all `γ` in `K` and in `E`: if `γ = wc'` with `w` in `W` and `c'` in `C`, then `d(o,γo)` is at most the bound `D` of that section, and the frame given by `ψγ` is in the class `[y,φ].w`. By [L, Section 5] these maps, completed to permutations, form a sofic approximation of `Λ`: `(p.λ).λ' = p.(λλ')` for all but `o(|P|)` classes `p`, and `p.λ = p` for only `o(|P|)` classes if `λ` is different from 1. (There this is shown for finite sets of `λ`; take an increasing sequence of them, as in the route `frames-turn-bare-pictures-into-actions-and-back`.)

For a vertex `y` around which everything is good up to a sufficiently large fixed distance, let `b(y)` be the set of the classes of all frames over `y`. We claim, for almost all `y`:

(i) *`b(y)` is an orbit of `K̄`, with `|K̄|` elements.* Let `ψ` be a rooted isomorphism of large balls at `y`. By [L, Sections 1 and 5] all frames over `y` are the restrictions of `ψk`, `k` in `K`. The class of `(y,ψk)` is `[y,ψ].k`. If `[y,ψ].k = [y,ψ].k'`, then `ψk' = ψkuc` on `B(o,s)` with `c` in `C` and an element `u` of `Γ` that fixes `B(o,s)` pointwise; `u` is in `C`. As `ψ` is injective, `(kuc)^-1k'` fixes `B(o,s)` pointwise, so it is in `C`, and `k` and `k'` have the same image in `Λ`.

(ii) *Exactly `c` vertices `y'` have `b(y') = b(y)`: the points `ψ(c'o)`, `c'` in `C`.* If `y' = ψ(c'o)`, then the frame `(y',ψc')` has the class `[y,ψ]`, so `b(y')` and `b(y)` are orbits with a common element. If `b(y') = b(y)`, then some frame over `y'` has the class `[y,ψk]`, so `y' = ψ(kc'o)` with `c'` in `C`; as `KC = CK`, this is `ψ(c''o)` with `c''` in `C`. Finally `ψ` is injective, and `Co` has `c` elements.

(iii) *Let `p` be in `b(y)` and `b(y') = b(y)`. Then the sets `b(y'')`, for the neighbours `y''` of `y'`, are the `K̄`-orbits of the classes `p.λ`, `λ` in `Ē`.* The point `y'` has a frame with class `p`: some frame over `y'` has a class in the `K̄`-orbit `b(y') = b(y)`, and by (i) all classes in `b(y')` are classes of frames over `y'`. Let `ψ'` extend this frame. The neighbours of `y'` are the points `ψ'(γo)`, `γ` in `E`, and over `ψ'(γo)` there is the frame given by `ψ'γ`, with class `p.γ`. Now use (i) for `ψ'(γo)`.

(iv) *The union of the sets `b(y)`, over these `y`, contains all but `o(|P|)` elements of `P`.* Each element of `P` is the class of a frame over some vertex, over each vertex there are at most `|K̄|` classes for almost all vertices, and a bounded number for all; and `|P|` is at least a constant times `|Y|` by (i) and (ii).

## 3. Correction

Since `Λ` is flexibly P-stable, there are finite sets `P'` containing `P` with `|P'|/|P| -> 1` and true actions `p*λ` of `Λ` on `P'` such that for each `λ` we have `p*λ = p.λ` for all but `o(|P|)` elements `p` of `P`.

Let `Z` be the graph whose vertices are the `K̄`-orbits in `P'`, where two different orbits are joined if `p*λ` is in the second one for some `p` in the first one and some `λ` in `Ē`. As in the route `frames-turn-bare-pictures-into-actions-and-back`, with `X̄, Λ, K̄, Ē` in place of `X, Γ, K, E`, it is a disjoint union of graphs `Δ\X̄`, one for each `Λ`-orbit `Δ\Λ` in `P'`; here we use that `Λ` is transitive on the vertices of `X̄`, that `K̄` is the stabilizer of the block of `o`, and that two different blocks `λCo` and `λ'Co` are joined if and only if `λ^-1λ'` is in `Ē`.

Let `A` be the set of the vertices `y` for which (i), (ii), (iii) hold and `p*λ = p.λ` for all `p` in `b(y)` and `λ` in `K̄ ∪ Ē`. Almost all vertices are in `A`: a class lies in `b(y)` for at most `c` vertices `y` of the kind considered. For `y` in `A` the set `b(y)` is an orbit of `K̄` for `*`, that is, a vertex `f(y)` of `Z`.

- *Preimages.* For almost all `y` in `A` the `c` vertices in (ii) are all in `A`, since they are at a bounded distance from `y`. Then `f(y)` has exactly `c` preimages. No vertex of `Z` has more, by (ii). By (iv) and `|P'|/|P| -> 1` almost all vertices of `Z` are such `f(y)`.
- *Neighbours go to equal or neighbouring vertices.* If `y` and `y''` in `A` are neighbours and `f(y)`, `f(y'')` are different, then by (iii) `b(y'')` is the `K̄`-orbit of `p.λ = p*λ` for some `λ` in `Ē`, so `f(y)` and `f(y'')` are joined.
- *Neighbours over neighbours.* For almost all `z` in `Z` we have `z = f(y)` where all vertices up to a large fixed distance from `y` are in `A`. A neighbour of `z` is the `K̄`-orbit of `p*λ = p.λ` for some `p` in `b(y)` and `λ` in `Ē`. By (iii) every vertex `y'` over `z` has a neighbour `y''` with `b(y'')` equal to this orbit, that is, `f(y'')` is the given neighbour of `z`.

*Small levels.* Let `N_0` be given. A subgroup `Δ` of `Λ` of level at most `N_0` contains `G(N)` for some `N <= N_0` with `G(N)` contained in `G_1`, so its index in `Λ` is at most a number `m` that depends on `N_0`. Let `Λ_m` be the intersection of all subgroups of `Λ` of index at most `m`. As `Λ` is finitely generated, `Λ_m` has finite index, and as `Λ` is infinite, it contains some `λ` different from 1. This `λ` fixes all points of each `Λ`-orbit in `P'` with at most `m` elements. But `p*λ = p.λ = p` holds for only `o(|P|)` elements `p` of `P`. So the orbits of level at most `N_0` contain `o(|P|)` elements, and only `o(|Y|)` vertices lie over the corresponding components of `Z`.

This proves Theorem 2.

## 4. Theorem 1 and the corollaries

*Theorem 1.* If the stabilizers are finite, then `C = 1`, `c = 1`, `X̄ = X` and `Λ = Γ`. So `f` is injective on the vertices that have exactly one preimage, almost all vertices of `Z` are among the images, and on these vertices `f` and its inverse map neighbours to neighbours, by the second and the third item. (For the third item let both ends be vertices with exactly one preimage.) Leave out the other vertices. The same follows from `bare-pictures-near-quotients-iff-models-correctable`, since `Λ = Γ` is flexibly P-stable. Let `H = G`, acting on `X` by left translations. A subgroup `Δ` that contains `G(N)` gives a quotient `Δ\X` of `G(N)\X`. The vertices of `G(N)\X` are the elements of `G/G(N)`, which is `SL(d,Z/N)` or `Sp(2g,Z/N)`, and two different ones are joined if they differ by the image of a generator on the right.

For the existence of `X` with finite stabilizers for every `H`: `H` is not virtually abelian.

*Corollary 1.* This is the test of `bare-pictures-near-quotients-iff-models-correctable` for `Γ`, which is flexibly P-stable, with `k = ⌈2/ε⌉` looks: `1/(6k) <= ε/12`, so in the first case all looks are right with probability at least 3/4, and in the second case some look is wrong with probability at least 6/7. Every subgroup of finite index in `Γ` contains some `G(N)`, by Section 1.

*Corollary 2.* `L` is not sofic by the Remark after Corollary C in arXiv:2612.24298v1. A common Cayley graph of `L` and `H = Sp(2g,Z) x Z/m` is described in `soficity-not-visible-in-unlabelled-cayley-graphs`. `H` contains `Sp(2g,Z)` with finite index, so Theorem 2 applies to `X` as a Cayley graph of `H`.

*Corollary 3.* If `Y_n` converges to `X` and to a Cayley graph `X'` of `H'`, then `X` and `X'` have isomorphic balls of every radius, and both are vertex-transitive, so they are isomorphic (balls are finite, so a limit of isomorphisms of balls exists). `G_1` and `H'` act on this graph properly and with finitely many orbits, and `G_1` is graphically discrete. By arXiv:2303.04843, Proposition 3.9, they are virtually isomorphic. The parts of Section 1 before the paragraph *Stability* use `d >= 3` only, and they give a graphically discrete `G_1`. QED
