---
rg: 2
id: groups-that-flip-half-trees-stay-below-their-growth-proof
kind: route
title: "Insert half-tree flips at many places of a shortest word without changing its coset, and compare entropy with length; a direct product with a free group of fast growth; a topologically free action on the ends of a tree"
target: groups-that-flip-half-trees-stay-below-their-growth
requires: [how-fast-a-group-can-make-everybody-rich]
---

`|g|` is the word length for a finite symmetric generating set `S` of `G`, `B(r)` the ball of radius `r`, `β(r) = |B(r)|`, `v = lim β(r)^{1/r}`, `m(r) = inf |F·B(r)|/|F|` over all finite non-empty `F ⊂ G`, and `γ = lim m(r)^{1/r}`. We use these facts from the page on coins (`how-fast-a-group-can-make-everybody-rich`):

- (F1) `1 ≤ γ ≤ v`, and `γ = 1` if and only if `G` is amenable.
- (F2) If `A` is an amenable subgroup of `G`, then `m(r) ≤ |{Ag : |g| ≤ r}|` for all `r`. (Theorem 2 there, for the set that consists of the single coset `A`.)
- (F3) If `N` is a normal subgroup of `G`, then `γ(G) ≥ γ(G/N)` for the images of the generators. (First inequality in the proof of Theorem 2 there; also Theorem 4.1 of Arzhantseva, Burillo, Lustig, Reeves, Short and Ventura, Adv. Math. 197 (2005).)
- (F4) For a free group with `k` free generators `γ = v = 2k-1`.

`d` is the distance in the tree `T`.

## 1. Half-trees can be moved into each other

Let `G` and `T` be as in part 1 of the theorem. An element is *hyperbolic* if it has an axis, that is, a line that it moves along itself.

*Known facts.* `G` has no invariant vertex or edge, because `T` is infinite and has no smaller invariant subtree. As `G` is finitely generated, it contains hyperbolic elements (Serre, *Trees*, section I.6.5; if there are inversions, use the barycentric subdivision). The union of the axes of all hyperbolic elements is an invariant subtree (Tits; Culler and Morgan), so it is `T`. `G` contains a free group of rank 2, because it preserves no vertex, edge, end or line (Tits; Pays and Valette). So `G` is not amenable, and `γ > 1` by (F1).

*Every vertex has at least two edges.* The vertices with one edge cannot lie on an axis.

*The degrees of the vertices are bounded.* Take a finite subtree that contains `o` and all `so`, `s ∈ S`. The union of its translates is an invariant subtree, so it is `T`. So there are finitely many orbits of vertices. Let every vertex have at most `q` edges. Then at most `(q+1)^k` vertices have distance at most `k` from a given vertex.

**Lemma.** *For any two half-trees `X` and `Y` there is a `g ∈ G` with `gX ⊂ Y`.*

*Proof.* Let `e` be the edge that bounds `Y`. It lies on the axis of a hyperbolic element `w`. We may assume that `w` moves this axis towards `Y`. Let `ω` be the end of `T` from which `w` moves away.

There is a `g_0 ∈ G` such that `ω` is not an end of `g_0X`. Otherwise all ends `g^{-1}ω`, `g ∈ G`, are ends of `X`. There are at least two of these ends, because `G` fixes no end. The union of all lines between two of them is an invariant subtree (any two of these lines meet or are joined by a third one), and it is contained in `X`. But `T` has no smaller invariant subtree.

For `n ≥ 1` the half-trees `w^{-n}Y` increase, and their complements are the half-trees that contain the part of the axis behind `w^{-n}e`. The complement of `g_0X` is a half-tree, and `ω` is one of its ends. So for large `n` the edge `w^{-n}e` and everything behind it lies in the complement of `g_0X`. Then `g_0X ⊂ w^{-n}Y`, and `g = w^ng_0` has the required property. ∎

## 2. Part 1

Let `o` be a vertex and `A` its stabiliser. The coset `Ag` is determined by the vertex `g^{-1}o`.

*The flips.* Let `u ∈ G` fix all vertices of a half-tree and move some vertex of the opposite half-tree `X`. For an edge `e` at `o` let `Y_e` be the half-tree that is bounded by `e` and does not contain `o`. By the lemma there is a `g` with `gX ⊂ Y_e`. The element `h_e = gug^{-1}` fixes all vertices outside `Y_e`, but not all vertices of `Y_e`. Choose such an element for each of the finitely many edges at `o`. Let `D` be a number such that each `h_e` moves a vertex at distance at most `D` from `o`, and let `C` be the largest of the lengths `|h_e|`.

*Many far cosets.* Suppose that `γ = v = e^λ` for some `S`. By section 1, `λ > 0`. Let `u(n)` be the number of cosets `Ag` whose shortest elements have length `n`. By (F2)

`u(0)+u(1)+...+u(r) ≥ m(r) = e^{λr-o(r)}`, and `u(n) ≤ β(n) = e^{λn+o(n)}`.

So for each `r` there is an `n ≤ r` with `u(n) ≥ e^{λr-o(r)}/(r+1)`, and `n ≥ r-o(r)` by the second inequality. So `u(n) ≥ e^{λn-o(n)}` for infinitely many `n`. We consider only such `n`. Choose `δ > 0` with `(q+1)^δ < e^λ`. At most `(q+1)^{δn}` cosets `Ag` have `d(o,g^{-1}o) ≤ δn`. So there are also `e^{λn-o(n)}` cosets `Ag` with shortest elements of length `n` and with `d(o,go) = d(o,g^{-1}o) > δn`.

*The places for the flips.* Let `g = s_1s_2...s_n` be a shortest element of such a coset, `s_i ∈ S`, and `g_i = s_1...s_i`. Let `C_0 ≥ 1` be at least as large as all distances `d(o,so)`, `s ∈ S`, and `L = C_0+D`. From `i` to `i+1` the distance `d(o,g_io)` changes by at most `C_0`. Let `N = ⌊δn/L⌋`. For `j = 1,...,N` let `i_j` be the first `i` with `d(o,g_io) ≥ Lj`, and `d_j = d(o,g_{i_j}o)`. Then `Lj ≤ d_j < Lj+C_0`. So

(1) `d_{j+1} ≥ L(j+1) = Lj+C_0+D > d_j+D`,

and `i_1 < i_2 < ... < i_N`.

Let `i = i_j`. The vertex `o` has at least two edges, and `g_i^{-1}o ≠ o`. So there is an edge `e` at `o` that is not on the way from `o` to `g_i^{-1}o`. Then `g_i^{-1}o` is not in `Y_e`, and `h_e` fixes it. So

`k_j := g_ih_eg_i^{-1}`

fixes `o`, that is, `k_j ∈ A`. The edge `g_ie` starts at `g_io`, and it is not on the way from `g_io` to `o`. So all vertices of `g_iY_e` have distance at least `d_j+1` from `o`. Hence `k_j` fixes all vertices at distance at most `d_j` from `o`, and it moves a vertex at distance at most `D` from `g_io`, so at distance at most `d_j+D` from `o`.

*Inserting.* For a set `J ⊂ {1,...,N}` insert, for each `j ∈ J`, a shortest word for the element `h_e` that belongs to `j` into the word `s_1...s_n`, directly behind `s_{i_j}`. The new word has length at most `n+C|J|`. If `J = {j_1 < j_2 < ... < j_p}`, its value is

`g_J = k_{j_1}k_{j_2}...k_{j_p}·g`,

an element of `Ag`. Different sets give different elements. Let `J ≠ J'`, let `j` be the smallest number that is in only one of them, say in `J`. If `g_J = g_{J'}`, cancel `g` on the right and the common factors with numbers smaller than `j` on the left. This gives `k_jk = k'`, where `k` and `k'` are products of elements `k_l` with `l > j`. By (1) `k` and `k'` fix all vertices at distance at most `d_j+D` from `o`. But `k_j` moves one of them, a contradiction.

*Counting.* Let `0 < ε < 1`. We take all sets `J` with `⌊εN⌋` elements, for one shortest element `g` in each of the `e^{λn-o(n)}` cosets. Different cosets are disjoint. So

`e^{λn-o(n)}·binom(N,⌊εN⌋) ≤ β(n+C⌊εN⌋) ≤ e^{λ(n+CεN)+o(n)}`.

For `n → ∞` we have `N/n → δ/L > 0`, and `binom(N,⌊εN⌋) = e^{H(ε)N+o(N)}` with `H(ε) = -ε log ε-(1-ε)log(1-ε)`. The numbers `δ, L, C, λ` do not depend on `ε`. So `H(ε) ≤ λCε` for every `ε` between 0 and 1. But `H(ε)/ε ≥ -log ε` tends to infinity for `ε → 0`, a contradiction. ∎

*The example.* The group `G` of the planar tree is transitive on the vertices, and the stabiliser `A` of `o` is transitive on the three edges at `o`. A smaller invariant subtree is impossible because of the first property. If `G` preserved an end or a line, then `A` would preserve a set of one or two edges at `o` (the first edges of the rays from `o` to this end, or to the two ends of the line); this contradicts the second property. The elements of `A` that preserve the order at all vertices at distance more than `n` from `o` form a finite group, and `A` is the union of these groups, so `A` is amenable. Finite generation is proved on the page on coins. Let `w` be a neighbour of `o`. The automorphism that fixes everything on the side of `o` of the edge between `o` and `w`, exchanges the two other branches at `w`, and preserves the order at all vertices except `w`, is in `G`, fixes a half-tree, and moves the other one.

## 3. Part 2

Let `H` act as in part 1, faithfully, with a finite symmetric generating set `S_H`, and let `v_H` be its growth rate. Let `k` be so large that `2k-1 ≥ v_H`. Let `G = H × F_k` with the union `S` of `S_H` and of the free generators and their inverses.

*`γ = v`.* The length of `(h,f)` is `|h|+|f|`. So `β(n) ≤ Σ_{i=0}^{n} β_H(i)·β_F(n-i)`, and the growth rate of `G` is the larger one of the two numbers `v_H` and `2k-1`, that is, `v = 2k-1`. By (F3) and (F4) `γ(G) ≥ γ(F_k) = 2k-1`. So `γ = v`.

*No amenable normal subgroup.* First let `N` be an amenable normal subgroup of `H`. It contains no free group of rank 2, so it preserves a vertex, an edge, an end or a line of `T` (Tits; Pays and Valette). The vertices that `N` fixes form a subtree or the empty set, and this set is invariant under `H`. If it is not empty, then `N` fixes all vertices, and `N = 1`. Suppose that it is empty. If `N` preserves an edge, then it preserves only one edge: the elements that exchange its two ends preserve no other edge. So `H` preserves this edge, which is impossible. If `N` preserves no vertex and no edge, then it fixes at most two ends, because three ends determine a vertex. If it fixes one or two ends, then `H` preserves this set of ends, so it preserves an end or a line, which is impossible. If it fixes no end, it preserves a line, without a fixed vertex, edge or end; so it acts on it like the infinite dihedral group, contains a translation of this line, and preserves no other line. Then `H` preserves this line, which is impossible. So `N = 1`.

Now let `N` be an amenable normal subgroup of `H × F_k`. Its projections to `H` and to `F_k` are amenable and normal, so they are trivial (`k ≥ 2`, since `2k-1 ≥ v_H > 1`). So `N = 1`.

*The subgroup and the two elements.* Let `o` be a vertex of `T`, `A_0` its stabiliser in `H`, and `A = A_0 × 1`. It is amenable. By the lemma in section 1 there are two disjoint half-trees and elements `a, b ≠ 1` of `H` such that `a` fixes all vertices outside the first one, and `b` all vertices outside the second one. For every `g = (h,f)` the vertex `ho` lies outside one of the two half-trees, so it is fixed by `a` or by `b`. So `h^{-1}ah` or `h^{-1}bh` fixes `o`. Hence `g^{-1}(a,1)g` or `g^{-1}(b,1)g` is in `A`; in other words, `gAg^{-1}` contains `(a,1)` or `(b,1)`. By the theorem of Kennedy (*An intrinsic characterization of C*-simplicity*, Ann. Sci. Éc. Norm. Supér. 53 (2020), arXiv:1509.01870) a discrete group with such an amenable subgroup is not C*-simple (Theorem 1.1 there). ∎

### Remark: in `H × F_k` the generating set decides whether `γ = v`

*(By ref-2v-kazhdan.)* Let `H` act on `T` as in part 1, with amenable vertex stabilisers, and faithfully. Let `S_H` be a finite symmetric generating set of `H` with growth rate `v_H`, let `k ≥ 2`, and let `Y` be the set of the `k` free generators of `F_k` and their inverses. For the generating set `S' = {(x, y) : x ∈ S_H ∪ {1}, y ∈ Y ∪ {1}}` of `H × F_k` we have `γ < v`. (For `S_H ∪ Y` we have `γ = v` if `2k-1 ≥ v_H`, as shown above.)

1. *The balls.* A product of `r` elements of `S'` is a pair of two products of at most `r` letters, and every such pair occurs, because 1 may be used in each coordinate. So the ball of radius `r` is `B_H(r) × B_F(r)`, and `v = v_H·(2k-1)`.
2. *The cosets.* Let `o` be a vertex, `A_0` its stabiliser in `H`, and `A = A_0 × 1`. As in part 1, with amenable vertex stabilisers, `A` is amenable, so (F2) can be used. The coset `A(h,f)` is determined by `A_0h` and `f`. So the number of cosets `Ag` with `|g| ≤ r` is `c(r)·β_F(r)`, where `c(r)` is the number of cosets `A_0h` with `|h| ≤ r`. By (F2) `m(r) ≤ c(r)·β_F(r)`. So `γ ≤ (limsup c(r)^{1/r})·(2k-1)`.
3. *Claim: `limsup c(r)^{1/r} < v_H`.* This is what section 2 shows. Let `v_H = e^λ`; `λ > 0` by section 1. Suppose that the limsup is `e^λ`. Then `c(r) ≥ e^{λr-o(r)}` for the `r` in some infinite set `Q`. Let `u(n)` be the number of cosets `A_0h` whose shortest elements have length `n`. As `c(r) = u(0)+...+u(r)`, for each `r ∈ Q` there is an `n ≤ r` with `u(n) ≥ c(r)/(r+1)`. As `u(n) ≤ β_H(n) = e^{λn+o(n)}`, we get `n ≥ r-o(r)`. So `u(n) ≥ e^{λn-o(n)}` for infinitely many `n`. From here on section 2 uses only this, and not `γ = v`, and it ends in a contradiction.

By 2 and 3 `γ < v_H·(2k-1) = v`. ∎

## 4. Part 3

*The group.* Let `R = Z[1/2]`, and let `A` be the group of the maps `x → 2^kx+c` of `R` to itself, `k ∈ Z`, `c ∈ R`. It is generated by `a: x → x+1` and `s: x → 2x`, it has the presentation `⟨a, s | sas^{-1} = a²⟩`, and it is solvable, so amenable. For `c ∈ R` let `[c]` be the map `x → x+c`. So `a^j = [j]`. The subgroups `⟨a³,s⟩` and `⟨a⁵,s⟩` consist of the maps with `c ∈ 3R` and with `c ∈ 5R`; they have index 3 and 5 in `A`. The map `[c] → [5c/3]`, `s → s`, is an isomorphism of the first one onto the second one. So

`G = ⟨a, s, t | sas^{-1} = a², ta³t^{-1} = a⁵, ts = st⟩`

is an HNN extension of `A` with the stable letter `t`, and `t[c]t^{-1} = [5c/3]` for `c ∈ 3R`. Let `T` be its Bass–Serre tree. `G` is transitive on the vertices, and `A` is the stabiliser of a vertex `o`. The 8 edges at `o` lead to the vertices `αto` (5 of them) and `αt^{-1}o` (3 of them), `α ∈ A`, and `A` permutes the 5 and the 3 transitively. As in the example of section 2 it follows that no smaller subtree, no end and no line is invariant. The action is faithful, as we will see.

*`γ ≤ 7` and `v ≥ 8`.* The generators in `A` fix `o`, and `t^{±1}` moves `o` to a neighbour. So `d(o,g^{-1}o) ≤ |g|`, and the number of cosets `Ag` with `|g| ≤ r` is at most the number of vertices at distance at most `r` from `o`, that is `1+8(7^r-1)/6 ≤ 2·7^r`. By (F2) `γ ≤ 7`. The product `(a^{j_1}s³)(a^{j_2}s³)...(a^{j_k}s³)` with `0 ≤ j_i ≤ 7` is the map `x → 8^kx+j_1+8j_2+...+8^{k-1}j_k`. So these `8^k` products of length at most `k` are different, and `v ≥ 8`.

*No element except 1 fixes all vertices of a half-tree.* Suppose that `x ≠ 1` fixes all vertices of the half-tree `Y`. After a conjugation we may assume that `o ∈ Y`. So `x ∈ A`. Let `e` be the edge that bounds `Y`.

First, we may assume that `x = [c]` with `c ≠ 0`. Otherwise `x` is a map `z → 2^kz+c` with `k ≠ 0`. If `c' ∈ 15^MR`, then `[c']` fixes all vertices at distance at most `M` from `o`. This follows by induction on `M`: `[c']` with `c' ∈ 15R` fixes the 8 neighbours `αt^{±1}o`, because `α^{-1}[c']α = [2^ic']` with some `i ∈ Z`, and this is in `3R` and in `5R`; and `(αt^{±1})^{-1}[c'](αt^{±1})` is `[2^i·3c'/5]` or `[2^i·5c'/3]`, which is in `15^{M-1}R`. Choose `M` so large that `y = [15^M]` fixes both ends of `e`. Then `yY = Y`. So `xyx^{-1}y^{-1}` fixes all vertices of `Y`. It is equal to `[(2^k-1)15^M] ≠ 1`, and we can use it instead of `x`.

Now let `x = [c]`, `c ≠ 0`. At least one of the five edges from `o` to the vertices `αto` does not lead towards `e`. Take such an `α`. The vertices `o, αto, αt²o, αt³o, ...` form a ray, because `α` fixes `o` and `t` moves its axis, which contains `o`, along itself. This ray lies in `Y`. So `[c]` fixes `αt^no` for all `n`, that is, `t^{-n}[2^ic]t^n ∈ A` with `α^{-1}[c]α = [2^ic]`. If `c_1 ∈ R` is not in `5R`, then `t^{-1}[c_1]t` is not in `A`; and if `c_1 ∈ 5R`, then `t^{-1}[c_1]t = [3c_1/5]`. By induction `2^ic ∈ 5^nR` for all `n`. So `c = 0`, a contradiction.

In particular the action on `T` is faithful.

*`G` is C*-simple.* Let `∂T` be the compact space of the ends of `T`. As `T` is locally finite and no smaller subtree, no end and no line is invariant, the action of `G` on `∂T` is minimal and strongly proximal, so `∂T` is a boundary of `G` in the sense of Furstenberg. (Minimal: every end is an end of some half-tree, and the lemma of section 1 moves this half-tree into any other one. Strongly proximal: no orbit of ends is finite, so for a given probability measure and `ε > 0` there is a hyperbolic element whose repelling end has mass at most `ε`; its powers move all other mass to its attracting end.) Suppose that `x ∈ G` fixes all points of a non-empty open set of ends. This set contains all ends of some half-tree `Y`. Every vertex of `Y` has 8 edges, and at least 7 of them lead to ends of `Y`; so the vertex is determined by three ends of `Y`, and `x` fixes it. So `x = 1` by what we have proved. This means that the action on `∂T` is topologically free. By a theorem of Kalantar and Kennedy (*Boundaries of reduced C*-algebras of discrete groups*, J. reine angew. Math. 727 (2017), arXiv:1405.4359, Theorem 6.2) a discrete group with a topologically free action on a boundary is C*-simple. ∎
