---
rg: 2
id: tidy-walks-through-one-ended-groups-proof
kind: route
title: "Walk through the layers between filled balls; and let a group look like a free one for a long time"
target: tidy-walks-through-one-ended-groups
requires: []
---

`Γ` is the Cayley graph of `(G,S)`, with an edge between `g` and `gs`. It has one end. As in the claim, `C_r` is the infinite component of `Γ \ B(r)`, `U_r = G \ C_r`, and `p(r)` is the largest length in `U_r`. [BG] is L. Brieussel and A. Gournay, arXiv:1606.02506.

## 0. Known facts

**(a) `p(r) ≤ 2r`** (Funar, Giannoudovardi, Otera; [BG], Corollary on retreat depth). Let `g` lie in a pocket of `B(r)`. Through `g` passes a two-way infinite geodesic (`Γ` is infinite, locally finite and transitive). Both its rays from `g` leave the pocket, so they meet `B(r)`, at distances `m` and `n` from `g`. Then `m + n ≤ 2r`, so `|g| ≤ r + min(m,n) ≤ 2r`.

**(b) Filled balls.** Each component of `Γ \ B(r)` contains an element of length `r + 1`, so there are finitely many, and `U_r` is finite. It is connected, since each pocket has a neighbour in `B(r)`. If `r ≤ r'` then `C_(r') ⊂ C_r` and `U_r ⊂ U_(r')`. A neighbour of an element of `U_r` lies in `U_(r+1)`: it is in the same pocket, or in `B(r)`, or it is a neighbour of an element of `B(r)`.

**(c) Thickness.** For `n ≥ 1` and `t ≥ 0` let `D(n,t)` be the set of all elements of `C_(n-1)` of length at most `n + t`. By definition `th(n)` is the least `t` for which `D(n,t)` is connected. It is finite. If `t ≥ th(n)`, then `D(n,t)` is connected: from an element of `D(n,t)` of length more than `n` go along a geodesic towards `1` until the length is `n`; this path stays in `C_(n-1)`. If `G` is finitely presented, `th(n) ≤ T` for all `n`, where `T` is half the length of the longest relator, rounded down ([BG], Theorem 1.2).

**(d) Sekanina's theorem.** If `W` is a finite connected graph and `a ≠ b` are vertices, there is a path from `a` to `b` that visits each vertex of `W` once, with steps of length at most 3 in `W`.

**(e) No cut vertex.** (Used only for a remark in the claim.) Suppose that `Γ` without some vertex, hence without any vertex, is not connected. Exactly one component is infinite. Let `m` be the largest size of a finite component of `Γ \ {v}`; it does not depend on `v`. Let `K` be such a component with `m` elements, and `w` in `K`. In `Γ \ {w}` the vertex `v` and all other components of `Γ \ {v}` are still joined to each other, and one of these is infinite. So everything outside `K` lies in the infinite component of `Γ \ {w}`. So the finite components of `Γ \ {w}` lie in `K \ {w}` and have fewer than `m` elements, a contradiction.

## 1. The walk

**Lemma 1.** Let `s ≥ 0` and `s' ≥ s + 1 + th(s+1)`. Then `W = U_(s') \ U_s` is connected.

*Proof.* `W` is the set of elements of `C_s` that are not in `C_(s')`. It contains `D = D(s+1, s'-s-1)`, the elements of `C_s` of length at most `s'`. By (c) `D` is connected. Let `x` be in `W` but not in `D`. Then `|x| > s'`, so `x` is in a pocket of `B(s')`. Since `x` is in `C_s`, there is a path in `C_s` from `x` to infinity. It leaves the pocket, and the first element outside it lies in `B(s')`, so in `D`. Until then the path is in the pocket. So it joins `x` to `D` inside `W`. QED

Let `th(n) ≤ T` for all `n`. Put `s_j = j(T+1)` for `j ≥ 0`, `W_0 = U_0` and `W_j = U_(s_j) \ U_(s_(j-1))` for `j ≥ 1`. These sets are finite, disjoint and connected, and their union is `G`.

**There is an edge from `W_j` to `W_(j+1)`.** Take an edge from an element `z` of `U_(s_j)` to an element `z'` of `C_(s_j)`. By (b) `z'` is in `U_(s_j+1)`, which is contained in `U_(s_(j+1))`, so `z'` is in `W_(j+1)`. If `j ≥ 1` and `z` were in `U_(s_(j-1))`, then `z'` would be in `U_(s_(j-1)+1)`, which is contained in `U_(s_j)`. So `z` is in `W_j`. (In particular no `W_j` is empty.)

Choose such edges `(b_j, a_(j+1))`, with `b_j` in `W_j` and `a_(j+1)` in `W_(j+1)`, and let `a_0` be any element of `W_0`. If `W_j` has one element, visit it. Otherwise let `e_j = b_j` if `b_j ≠ a_j`, and let `e_j` be a neighbour of `b_j` in `W_j` if `b_j = a_j`. By (d) there is a walk through `W_j` from `a_j` to `e_j` with steps at most 3. From `e_j` to `a_(j+1)` the distance is at most 2. Do this for `j = 0, 1, 2, ...`. This is a walk through `G` with steps at most 3.

**Its tidiness.** Let `s ≥ 1`, and let `j ≥ 1` be the number with `s_(j-1) < s ≤ s_j`. When the walk has finished `W_j`, it has visited exactly `U_(s_j)`, and this contains `B(s)`. So `far(s) ≤ p(s_j)`. Since `s_j = s_(j-1) + 1 + T ≤ s + T`, we get `far(s) ≤ p(s + T) ≤ 2s + 2T` by (a). This is item 1.

## 2. Every walk has to enter the pockets

Let a walk `g_1, g_2, ...` with steps at most `k` be given, `s ≥ k`, and let `g_n` be an element of `U_(s-k)`. We show that `g_n` is in `B(s)` or comes before an element of `B(s)`. We may suppose that `|g_n| > s - k`, so `g_n` is in a pocket `Q` of `B(s-k)`. As `Q` is finite, there is a last `m ≥ n` with `g_m` in `Q`. A shortest path from `g_m` to `g_(m+1)` has length at most `k` and leaves `Q`, so it meets `B(s-k)`. Hence `|g_(m+1)| ≤ s`. So `far(s) ≥ |g_n|` for all `g_n` in `U_(s-k)`, which is item 2.

**Item 3.** The retreat depth `rd(g)` is the least `d ≥ 0` such that `g` is in the infinite component of `Γ \ B(|g|-d-1)`. If `g` is in `U_s` and `|g| > s`, then `g` is in `U_r` for all `r` from `s` to `|g| - 1`, so `rd(g) ≥ |g| - s`. If `rd(g) = D ≥ 1`, then `g` is in `U_(|g|-D)`. So the supremum of `p(s) - s` over all `s` is the supremum of the retreat depth. Now use items 1 and 2.

The examples: `Z^d` with its standard generators has no dead ends, since one can always make one coordinate larger in absolute value. In a hyperbolic group the width of dead ends is bounded (Bogopol'skii), and the retreat depth is at most half the width. In the Heisenberg group with its standard generators the retreat depth is at most 2 (Warshall). For the last two facts see [BG], section 2 and the sections on almost convexity and on the rarity of dead ends. All these groups are finitely presented, so `th` is bounded. For the product of two lamplighter groups see the section on direct products there.

## 3. Groups that look free for a long time

We use the groups `G(p,c)` of Olshanskii, Osin and Sapir (arXiv:math/0701365, section 3.5, the lemmas on `G(p,c)`). Fix a prime `p`. For a sequence `c_1 ≤ c_2 ≤ ...` let `A` be generated by `a_i`, `i` in `Z`, with the relations `a_i^p = 1` and, for each `n`, all commutators `[...[a_(i_0), a_(i_1)], ..., a_(i_(c_n))] = 1` in which any two indices differ by at most `n`. Let `G` be the extension of `A` by the shift `t a_i t^-1 = a_(i+1)`. Let `G_n` be given by the same generators and only the relations for the first `n` numbers `c_1, ..., c_n`. We use from that paper:

* `A` is a locally nilpotent `p`-group, so it is locally finite (a finitely generated nilpotent torsion group is finite); `G` is generated by `a_0` and `t`, and `G` is not virtually cyclic;
* `G_n` is virtually free. It depends only on `c_1, ..., c_n`;
* if `c_1, ..., c_n` are given, then for each `N` the map `G_n -> G_(n+1)` is injective on the ball of radius `N` for all large `c_(n+1)`.

So if numbers `N_1 ≤ N_2 ≤ ...` are given step by step, where `N_n` may depend on `G_n`, then we can choose `c` such that `G_n -> G` is injective on the ball of radius `N_n`, for each `n`: the ball of radius `N_n` goes injectively to a subset of the ball of radius `N_n ≤ N_(n+1)` in `G_(n+1)`, and so on, and `G` is the direct limit.

**Ends.** `G` is finitely generated, infinite and amenable, so it has one or two ends, and not two, since it is not virtually cyclic. `G_n` is virtually free, and for every choice of the sequence it maps onto the wreath product of `Z/p` and `Z`, so it is not finite and not virtually cyclic. So it has infinitely many ends.

**The choice of `N_n`.** Let `φ` be given. We may suppose that `φ` is nondecreasing and `φ(r) ≥ r`. Let `c_1, ..., c_n` be chosen. Consider all finite symmetric sets `S` of words of length at most `n` in `a_0, t` and their inverses that generate `G_n`, such that `a_0` and `t` have length at most `n` in the word length of `S` on `G_n`. There are finitely many. For each of them choose `r = r(n,S) ≥ n` such that the Cayley graph of `(G_n,S)` without the ball `B(r)` has at least two infinite components. Put

`r' = r + n`,  `ρ = max(φ(r'), 2r) + 1`,  `M = φ(ρ) + r + n + 1`,

and choose `N_n ≥ n(2M + 1)` for all these `S`, and `N_n ≥ N_(n-1)`.

**Lemma 2.** For these `S` the map `G_n -> G` is a bijection from the ball `B(M)` of `(G_n, S)` to the ball `B(M)` of `(G,S)`. It preserves lengths, and two elements of the first ball are neighbours if and only if their images are.

*Proof.* An element of `S`-length at most `2M + 1` has length at most `n(2M+1) ≤ N_n` in `a_0, t`. So a nontrivial such element is not trivial in `G`. So the map is injective on `B(M)`. It does not increase lengths, and each element of the ball of `G` is the image of an element of at most the same length. So it is onto and preserves lengths. If the images of `g, h` differ by `s` in `S`, then `g^-1 h s^-1` has length at most `2M + 1` and is trivial in `G`, so it is trivial. QED

Let now `S` be any finite symmetric generating set of `G`. Write its elements as words in `a_0, t`, with inverse words for inverse elements, and write `a_0, t` as words in `S`. The latter equations hold in `G_n` for all large `n`. So for all large `n` the set `S` is one of the sets considered above. We fix such an `n`, take `r, r', ρ, M` for this `S`, and let `K_1, K_2` be two infinite components of `(G_n,S)` without `B(r)`. Each contains elements of every length greater than `r`.

(*) *Let `z_1` in `K_1` and `z_2` in `K_2` have length at most `M`. There is no path in `(G,S)` from the image of `z_1` to the image of `z_2` that stays in `B(M)` and outside `B(r)`.* By Lemma 2 it would be the image of such a path in `(G_n,S)`.

**Item 4.** Suppose that a walk in `(G,S)` with steps at most `k` satisfies `far(s) ≤ φ(s)` for all `s ≥ s_0`. Take `n ≥ max(k, s_0)`, so large that `S` is considered. Let `x_i` be the image of an element of `K_i` of length `ρ`, for `i = 1, 2`. As `ρ > φ(r') ≥ far(r')`, the walk visits `x_1` and `x_2` after all elements of `B(r')`. Let `x_1` be visited first (the other case is the same). All elements that come before `x_2` have length at most `far(ρ) ≤ φ(ρ)`. So the part of the walk from `x_1` to `x_2` consists of elements with lengths greater than `r'` and at most `φ(ρ)`. Join consecutive elements by shortest paths. They have length at most `k ≤ n`, so they stay outside `B(r)` and in `B(φ(ρ) + n)`. This contradicts (*). So `far(s) > φ(s)` for infinitely many `s`.

**Item 5.** Suppose that `th(r+1) ≤ φ(r+1)` for `(G,S)`. By (c) the set `D(r+1, t)` with `t = max(φ(r+1), r)` is connected. Its elements have lengths greater than `r` and at most `r + 1 + t ≤ M`, because `φ(r+1) ≤ φ(ρ)`. Let `y_i` be the image of an element of `K_i` of length `2r + 1`. By (a), `y_i` is not in a pocket of `B(r)`, so it is in `C_r`, and it lies in `D(r+1,t)`. So a path in `D(r+1,t)` joins `y_1` to `y_2`, which contradicts (*). So `th(r+1) > φ(r+1)`. This holds for all large `n`, with `r = r(n,S) ≥ n`, so for infinitely many arguments. QED
