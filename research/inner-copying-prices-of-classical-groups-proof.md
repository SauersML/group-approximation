---
rg: 2
id: inner-copying-prices-of-classical-groups-proof
kind: route
title: If a group copies itself, the square of its central quotient is a quotient of a subgroup of that quotient, and on a line N disjoint places force steps of length N
target: inner-copying-prices-of-classical-groups
requires: [copying-prices-of-some-classical-groups]
---
Let `A_i = f_i(A)`. These are nonabelian groups isomorphic to `A`, and they commute with each other. If `f_1, f_2` have commuting images, so do the four maps `f_i f_j`. So if `p_A(2)` is finite, there are arbitrarily many commuting injective images of `A` in `A`.

## 1. A size that cannot double

Let `B = A_1 A_2`, a subgroup of `A`. If `a_1 a_2` with `a_i` in `A_i` is central in `B`, then `a_1` commutes with `A_1`, because `a_1 a_2` and `a_2` do. So `a_1` is in `Z(A_1)`, and likewise `a_2` is in `Z(A_2)`. So `B/Z(B)` is isomorphic to `A_1/Z(A_1) x A_2/Z(A_2)`, that is, to `Q x Q` with `Q = A/Z(A)`. As `B ∩ Z(A)` is contained in `Z(B)`, the group `B/Z(B)` is a quotient of a subgroup of `Q`.

*(a)* `Q` is not trivial. If it is finite, `|Q|^2 <= |Q|` is a contradiction.

*(b)* Let `A` be elementary amenable of finite Hirsch length. The Hirsch length is additive in extensions and does not grow in subgroups and quotients. So `2h(Q) <= h(Q)` and `h(Q) = 0`. An elementary amenable group of Hirsch length 0 is locally finite, and `Q` is finitely generated, so it is finite. This is case (a).

*(c)* Let `d` be the largest length of a strictly descending chain of centralizers in `A`, and `C_A(X_1) > ... > C_A(X_d)` such a chain. We may take `X_1` in `X_2` in ... in `X_d`, since adding `X_i` to `X_(i+1)` does not change the smaller centralizer, and by maximality `X_1` empty and `X_d = A`. Let `X_i'` and `X_i''` be the images of `X_i` under `f_1` and `f_2`. In `B = A_1 A_2` consider the centralizers of
`X_1', ..., X_d' = A_1, A_1 ∪ X_2'', ..., A_1 ∪ X_d''`. They are descending. They are strictly descending: some `g` in `A` commutes with `X_i` and not with `X_(i+1)`; then `f_1(g)` commutes with `X_i'` and not with `X_(i+1)'`, and `f_2(g)` commutes with `A_1 ∪ X_i''` and not with `A_1 ∪ X_(i+1)''`. So `B` has a chain of length `2d - 1`. The centralizers in `A` of the same sets are then also strictly descending. So `2d - 1 <= d`, hence `d = 1` and `A` is abelian, a contradiction. Linear groups over a field and finitely generated metabelian groups have such a bound (Myasnikov and Shumyatsky, Proposition 2.1 and Corollary 2.5).

*(d)* The map `F(a,b) = f_1(a) f_2(b)` is a homomorphism `A x A -> A`, since the images commute. Let `(g,h)` be in `A x A` and not in `Z(A) x Z(A)`. If `[g,a]` is not trivial for some `a` in `A`, the commutator of `F(g,h)` and `F(a,1)` is `f_1([g,a])`, which is not trivial. So `F(g,h)` is not in `Z(A)`. If `g` is central, argue in the same way with `h`. So the homomorphism `A x A -> A/Z(A)` induced by `F` maps no element outside `Z(A) x Z(A)` to 1. This means that `A` is discriminating modulo `Z(A)` in the sense of Definition 2 of Myasnikov and Shumyatsky. By their Lemma 3.5, if `A` is finitely generated and `A/Z(A)` is solvable, `A/Z(A)` is abelian. So `A` is metabelian, and (c) applies.

## 2. Baumslag-Solitar groups and Higman's groups

By `copying-prices-of-some-classical-groups` two nonabelian subgroups of such a group never commute.

## 3. Wreath products

Let `B` be the base of `L wr H`, the group of finitely supported functions `H -> L`. If `A_1` were contained in `B`, then `A` would be abelian, if `L` is, or finite, if `L` is. Both are excluded, the second by 1. So `A_1` contains an element `g` with nontrivial image `h` in `H`, and `h` has infinite order. If `f` in `B` commutes with `g`, its support is mapped to itself by `h`. The support is finite and `h` acts freely with infinite orbits, so `f = 1`. So `A_2 ∩ B = 1`, and `A_2`, which is isomorphic to `A`, embeds in `H`.

`Z`, the Baumslag-Solitar groups and Higman's groups on at least five generators are torsion-free. By 2 no nonabelian finitely generated subgroup of them has a finite `p(2)`.

## 4. Houghton's groups

Suppose that `p_A(2)` is finite. Then there are commuting injective images `A_1, ..., A_(n+1)` of `A` in `A`, which lies in `H_n`. The commutator subgroup `A'` consists of permutations with finite support, since `H_n` modulo these is abelian.

Suppose that `A'` is infinite. Then the points moved by `A_i'` form an infinite set, since only finitely many permutations live on a finite set. So there is a ray that contains infinitely many of them. Two of the `n + 1` groups, say `A_1` and `A_2`, have the same ray `r` for this. If every generator of `A_1` acted as the identity on `r` from some depth on, then so would `A_1`, and `A_1'` would move only finitely many points of `r`. So some `s` in `A_1` translates `r` from some depth `d` on by a nonzero number of steps. We may take it to be positive. There is `f` in `A_2'` that moves a point of `r` of depth more than `d`. The powers of `s` move this point to infinitely many points. But `s` commutes with `f`, so it preserves the finite support of `f`, a contradiction.

So `A'` is finite. Then every conjugacy class of `A` is finite, and as `A` is finitely generated, `Z(A)` has finite index. This contradicts 1.

## 5. Grigorchuk's group

Let `a` exchange the two halves of the binary tree, `b = (a,c)`, `c = (a,d)`, `d = (1,b)`, and let `K` be the normal closure of `(ab)^2`. It is classical that `K` has finite index (16) and contains `K x K`, the group of all `(k,k')`. Lysenok's substitution `a -> aca`, `b -> d`, `c -> b`, `d -> c` defines an endomorphism `sigma`. As `aca = (d,a)`, we have `sigma(g) = (phi(g), g)`, where `phi` is the homomorphism with `a -> d`, `b -> 1`, `c -> a`, `d -> a`. It maps `(ab)^2` to `d^2 = 1`. So `phi` is trivial on `K`, and `sigma(k) = (1,k)` for `k` in `K`.

A shortest word of length `l` contains at most `(l+1)/2` letters `a`, so `|sigma(g)| <= 2|g| + 1`. The map `D(k) = (k,k) = a sigma(k) a sigma(k)` is a copying map of `K` with two copies, and `|D(k)| <= 4|k| + 4` for the generators `a,b,c,d`. So `|D^n(k)| <= 4^n (|k| + 2)`. The word lengths of `K` and of the whole group differ on `K` at most by constant factors. This gives the upper bound. `D^n(k)` acts as `k` below each vertex of level `n`, so part 5 of `copying-prices-of-some-classical-groups` gives the lower bound.

## 6. Full groups

Let `f_i(a) = r_i a r_i^(-1)` on `Y_i = r_i(X)`, and the identity outside, where `r_i : X -> Y_i` is a homeomorphism. Let the cost be `c` and put `B = qc`.

*The places are open.* `A` acts minimally on `X`, so `A_i` acts minimally on the compact set `Y_i`. A nontrivial element of `A_i` moves the points of a nonempty open subset of `X`, which lies in `Y_i`. So the interior of `Y_i` is not empty. It is invariant under `A_i`, so it is `Y_i`.

*They are disjoint.* Otherwise let `W` be a nonempty open subset of `Y_i ∩ Y_j`, different from `Y_j`. Some nontrivial `x` in `A_i` has its support in `W`. `A_j` commutes with `x`, so it preserves the open set of points moved by `x`. As `A_j` is minimal on `Y_j`, this set is `Y_j`, a contradiction.

*`E(a)` is the identity on each `Y_i`.* It preserves the set of points moved by `x`, for every `x` in `A_i`. Near every point of `Y_i` there are such sets, as small as one likes. As `E(a)` is continuous, it fixes the point.

*Steps.* So `D(s) = r_i s r_i^(-1)` on `Y_i`, for `s` in `S`. As `D(s)` is a word of length at most `c`, it moves every point by at most `B` steps along its `T`-orbit. Let `y` be in `Y_i`, and let `P` be the set of all integers `n` with `T^n y` in the `A_i`-orbit of `y`. It is infinite, and any two of its elements are joined by a chain in `P` with steps of length at most `B`. So between its infimum and its supremum there is no gap of more than `B`. It is unbounded in at least one direction. So there are `n_k` in `P`, tending to plus or minus infinity, such that every window of `B` consecutive integers in `[n_k - k, n_k + k]` meets `P`. Let `y*` be a limit point of the `T^(n_k) y`. As `Y_i` is closed, every window of `B` consecutive integers contains some `n` with `T^n y*` in `Y_i`. The points with this property form a closed `T`-invariant set. By minimality it is `X`.

*Conclusion.* Let `x` be in `X`. For each `i` one of the `B` points `Tx, ..., T^B x` lies in `Y_i`. The `Y_i` are disjoint, so `N <= B = qc`.

## 7. An amenable example

Let `T` be the shift on the two-sided subshift `X` of a primitive aperiodic substitution of constant length `L`, for example that of Thue and Morse. The substitution gives a continuous map `z : X -> X` with `zT = T^L z`. By Mossé's theorem on recognizability it is injective, and `X` is the disjoint union of the clopen sets `T^j z(X)`, `0 <= j < L`. Passing to a power of the substitution we may assume `L >= 3`. Let `F` be the topological full group of `T` and `A = [F,F]`. By Matui (*Some remarks on topological full groups of Cantor minimal systems*, 2006) `A` is simple, and finitely generated because `T` is a minimal subshift. By Juschenko and Monod (*Cantor systems, piecewise translations and simple amenable groups*, 2013) `F` is amenable.

If `U, T^i U, T^j U` are disjoint clopen sets, the permutation that maps `U` to `T^i U`, this to `T^j U`, and this back to `U` by powers of `T` is a commutator of two involutions in `F`, so it is in `A`. With small `U` this shows that `A`-orbits are `T`-orbits. As `T` is minimal, every nonempty open set contains three such sets. So the hypotheses of 6 hold.

For `g` in `F` let `z g z^(-1)` act on `z(X)` and be the identity elsewhere. If `g(x) = T^(m(x)) x`, it maps `zx` to `T^(L m(x)) zx`. So `z F z^(-1)` is contained in `F`, and `z A z^(-1)` in `A`. Let `X~` be the direct limit of `X -> X -> ...` with all maps `z`. It contains `X` as an open subset, and `z` extends to a homeomorphism of `X~`. Let elements of `F` act on `X~` as the identity outside `X`. The groups `z^(-n) F z^n` form an ascending chain. Their union is amenable and normalized by `z`. So the group `G` generated by `A` and `z` is amenable. It is finitely generated.

Since `L >= 3`, for each `0 < j < L` there is an element `t_j` of `A` of order 3 that maps `z(X)` to `T^j z(X)` by `T^j`, as above. Put `t_0 = 1`. The conjugations by `t_j z`, `0 <= j < L`, map `A` into `A`, and their images have disjoint supports. This is a copying map with `L` copies. Its iterates have `L^n` copies, and with fewer copies one puts the others into `E`. ∎
