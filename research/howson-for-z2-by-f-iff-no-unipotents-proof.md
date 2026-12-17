---
rg: 2
id: howson-for-z2-by-f-iff-no-unipotents-proof
kind: route
title: "An intersection is a point stabilizer of an affine action; hyperbolic words make no far excursions, and a unipotent gives infinitely many circles"
target: howson-for-z2-by-f-iff-no-unipotents
requires: []
---

The statements, the definition of *hyperbolic along reduced words* and the credit are on the claim page. The proofs below stood on that page when they were reviewed. They were moved here without a change, except that Lemma B now names its reference exactly, as the reader asked.

## Proof of Lemma A

Draw the graph with the orbit of `v` as vertices and an edge from `p` to `s^(-1) p` for every `s in X`. Its fundamental group at `v` is the stabilizer, because `F` is free on `X`: a reduced word `s_1 ... s_m` in the stabilizer is a closed path without turning back, and it passes the points `(s_1 ... s_i)^(-1) v`. Let `D` be the union of all these paths, together with `v`. It is connected, its vertices are in `P`, and its fundamental group is the whole stabilizer. Each vertex is the start of at most `|X|` edges of `D`. So the rank, edges minus vertices plus 1, is at most `1 + (|X| - 1)|P|`. ∎

## Proof of Theorem 2

Write `g.v = r(g)v + c(g)`, and let `C_0` be the maximum of `|c(s)|` for `s` in `X` and its inverses. Let `s_1 ... s_m` be a reduced word, `v_0 in R^n`, and `v_i = (s_1 ... s_i)^(-1).v_0`. Then `v_i = A_i v_(i-1) + e_i` with `|e_i| <= C_0`. We claim

    |v_i| <= K(|v_0| + |v_m|) + 2K C_0/(1-q)      for all i.      (1)

*The shrinking part is controlled from the start.* `T_i v_i = A_i ... A_1 T_0 v_0 + sum over l <= i of A_i ... A_(l+1) T_l e_l`. The norm is at most `K|v_0| + K C_0/(1-q)`.

*The growing part is controlled from the end.* From `v_m = A_m ... A_(i+1) v_i + sum over l > i of A_m ... A_(l+1) e_l` we get `(1-T_i) v_i = (A_m ... A_(i+1))^(-1) (1-T_m) v_m - sum over l > i of (A_l ... A_(i+1))^(-1) (1-T_l) e_l`. The norm is at most `K|v_m| + K C_0/(1-q)`. This proves (1).

If the word fixes `v in Z^n`, put `v_0 = v = v_m`. All `v_i` are points of `Z^n` in the ball of radius `2K|v| + 2K C_0/(1-q)`. This is a finite set `P` with at most a constant times `(1+|v|)^n` points. Use Lemma A. ∎

## Proof of Theorem 1

**Preparation.** The property passes to subgroups. If a subgroup `G_1` of finite index in `G` has it, so has `G`: for finitely generated `H, K <= G` the group `H ∩ K ∩ G_1` is the intersection of the finitely generated groups `H ∩ G_1` and `K ∩ G_1`, and it has finite index in `H ∩ K`. Let `F_1` be the set of matrices in `F` that are 1 modulo 3. It has finite index in `F`, its determinants are 1, it is torsion-free, and so it is free, as a torsion-free subgroup of the virtually free group `SL(2,Z)`. A power of a unipotent matrix is 1 modulo 3. So `F` has a unipotent matrix except 1 if and only if `F_1` has one, and `F` is virtually cyclic if and only if `F_1` is cyclic. We may replace `F` by `F_1`.

**If `F_1` is cyclic**, `Z^2 x| F_1` is polycyclic, and all its subgroups are finitely generated.

**If `F_1` has no unipotent except 1.** Let `H, K` be finitely generated subgroups of `Z^2 x| F_1`, and let `p` be the projection to `F_1`.

1. `L = p(H) ∩ p(K)` is finitely generated, because `F_1` is free (Howson).
2. Let `H_0 = H ∩ Z^2` and `K_0 = K ∩ Z^2`. They are invariant under `p(H)` and `p(K)`, so `N = H_0 + K_0` is invariant under `L`. For `g in L` the elements of `H` over `g` are the pairs `(a,g)` with `a` in one coset `a_H(g) + H_0`; the same for `K`. So `g` is in `p(H ∩ K)` if and only if `d(g) = a_H(g) - a_K(g)` is 0 in `Z^2/N`. And `d: L -> Z^2/N` is a cocycle. So `S = p(H ∩ K)` is the stabilizer of 0 in an affine action of `L` on `Z^2/N`.
3. The kernel of `H ∩ K -> S` is `H_0 ∩ K_0`, which is finitely generated. So it is enough that `S` is.
4. *`N` has rank 2.* Then `Z^2/N` is finite, `S` has finite index in `L`, and it is finitely generated.
5. *`N` has rank 1.* Then every `g in L` has a rational eigenvector, so an eigenvalue `e = 1` or `-1`; the other one is the same, because the determinant is 1. So `g^2` is unipotent. Hence `g^2 = 1`, and `g = 1`. So `L` and `S` are trivial.
6. *`N = 0`.* Then `S` is a stabilizer in an affine action of the finitely generated free group `L` on `Z^2`. By Lemma B below and Theorem 2 it is finitely generated.

**Lemma B.** *A finitely generated free subgroup `L` of `SL(2,Z)` without unipotents except 1 is hyperbolic along reduced words, for every finite basis.* The group acts properly on the hyperbolic plane. It has no parabolic element: if the trace is 2, the matrix is unipotent; if it is -2, its square is, so the square is 1, and `L` has no torsion. A finitely generated discrete group of motions of the plane without parabolic elements is convex cocompact. So the map from `L` to an orbit is a quasi-isometric embedding. The distance from the base point `i` to `g i` is `2 log |g|`. So there are `c, m > 0` such that `|g| >= c e^(m k)` for every `g in L` of word length `k`. Now consider the compact space of all reduced words that are infinite in both directions, with the shift, and the matrices `A_i = r(s_i)^(-1)`. The product over a piece of length `k` is the inverse of an element of length `k`, and in `SL(2,R)` a matrix and its inverse have the same norm. So all products of length `k` have norm at least `c e^(m k)`. For matrices in `SL(2,R)` over a compact space this is equivalent to uniform hyperbolicity (A. Avila, J. Bochi and J.-C. Yoccoz, *Uniformly hyperbolic finite-valued SL(2,R)-cocycles*, [arXiv:0808.0133](https://arxiv.org/abs/0808.0133), Proposition 2.1, taken there from Yoccoz; it holds for every homeomorphism of a compact space and every continuous map to `SL(2,R)`). The two invariant line fields are continuous, so the projections are bounded. Every finite reduced word is a piece of one that is infinite in both directions. ∎

**If `F_1` is not cyclic and has a unipotent `u` except 1.** Choose a basis of `Z^2` whose first vector `e` is fixed by `u`. Then `u(w) = w + m det(e,w) e` with an integer `m` that is not 0. Let `g in F_1` keep the line of `e`. Then `g e = e` or `g e = -e`, and the second case is impossible because `g` is 1 modulo 3 and `e` is primitive. The determinant is 1, so `g` is unipotent with the fixed vector `e`. These matrices form a group isomorphic to a subgroup of `Z`, so it is cyclic. Since `F_1` is not cyclic, there is `h in F_1` such that `f = h e` is not a multiple of `e`. Put `d = det(e,f)`, which is not 0, and `P = u^2`, `Q = h u^2 h^(-1)`. Then

    P e = e,  P f = f + M e,      Q f = f,  Q e = e + M' f,      with M = 2md and M' = -2md.

Write `(a,b)` for `a e + b f`. Consider the affine maps

    x(a,b) = (a + Mb + M/2, b + 1),      y(a,b) = (a, b + M' a).

Their linear parts are `P` and `Q`, and their translation parts are in `Z^2`. So they lie in `Z^2 x| F_1`. Since `|M|, |M'| >= 2`, `P` and `Q` are a basis of a free group (ping-pong). So `E = <x, y>` is free on `x, y`. By induction `x^i(a,b) = (a + Mib + Mi^2/2, b + i)` for all integers `i`. Let `t_k = (k, M'k)` and `D = M M'^2/2`, an integer with `|D| >= 4`.

- *Every `t_k` with `k != 0` lies on a circle of the Schreier graph of `E`.* `y^(-2) t_k = (k, -M'k)`, and `x^i` with `i = 2M'k` carries this point to `(k - 2MM'^2k^2 + 2MM'^2k^2, M'k) = t_k`. The way from `t_k` over `(k,0)` to `(k,-M'k)` and along `x` or `x^(-1)` back to `t_k` meets no point twice: on the last part the second coordinate is strictly monotone, and where it is 0 the first one is `k - Dk^2`, not `k`.
- *Infinitely many `t_k` are in one orbit.* `y^(-1) t_k = (k,0)`, and `x^(M'j)(k,0) = (k + Dj^2, M'j)`. For `k = j - Dj^2` this is `t_j`. Start with `j = 1` and repeat. Since `|j - Dj^2| >= 4j^2 - |j| > |j|`, all numbers are different.

So the Schreier graph of `E` on the orbit of `t_1` has infinitely many points on circles. If the stabilizer `S` of `t_1` in `E` were finitely generated, the graph would be a finite graph with trees attached, and all circles would lie in the finite part. So `S` is not finitely generated. Finally, `S` is the intersection of `E` with the group of all maps in `Z^2 x| <P,Q>` that fix `t_1`. This group is conjugate to `<P,Q>` by a translation. So both groups have two generators, and the property fails. ∎
