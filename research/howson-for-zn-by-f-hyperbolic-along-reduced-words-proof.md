---
rg: 2
id: howson-for-zn-by-f-hyperbolic-along-reduced-words-proof
kind: route
title: "Invariant subspaces split along the shrinking and the growing part, so quotients stay hyperbolic and stabilizers stay finitely generated"
target: howson-for-zn-by-f-hyperbolic-along-reduced-words
requires: [howson-for-z2-by-f-iff-no-unipotents]
---

The definition of *hyperbolic along reduced words*, Lemma A and Theorem 2 are those of `howson-for-z2-by-f-iff-no-unipotents`. Theorem 2 says: if a free group with a finite basis acts on `Z^n` by affine maps whose linear part is hyperbolic along reduced words, then the stabilizer of every point is finitely generated.

Let `H, K` be finitely generated subgroups of `Z^n x| F`, `p` the projection to `F`, `L = p(H) ∩ p(K)`, `H_0 = H ∩ Z^n`, `K_0 = K ∩ Z^n`, `N = H_0 + K_0`. As in steps 1 to 3 of the proof for `n = 2`: `L` is a finitely generated free group, `H_0 ∩ K_0` is finitely generated and is the kernel of `H ∩ K -> p(H ∩ K)`, and `S = p(H ∩ K)` is the stabilizer of 0 in an affine action of `L` on `Z^n/N`. We show that `S` is finitely generated.

**(a) `L` is hyperbolic along reduced words, for every finite basis `Y` of `L`.** Let `l_1 ... l_m` be a reduced word in `Y` and `g_i = l_1 ... l_i`. In the tree of `F` the points `g_i` form a quasi-geodesic, with constants that depend only on `Y`, because `L` is finitely generated. So there is `R` such that `g_i` is within `R` of a point `h_i` on the segment from 1 to `g_m`. Let `k(i)` be the length of `h_i`. Then `k(j) - k(i) >= c(j-i) - C` for `i <= j`, with constants `c > 0` and `C`:

- The absolute value of `k(j) - k(i)` is the distance of `h_i` and `h_j`, so it is at least `c(j-i) - C`.
- The path does not turn back by more than a constant. If `k(j)` is much smaller than `k(i)` with `i < j`, the path passes near `h_i` again on its way from `g_j` to `g_m`. So some `g_l` with `l >= j` is near `g_i`. Then `l - i` is bounded, and so is `j - i`.

Let `T_k` be the projections for the reduced word of `g_m` in the basis of `F`. Put `B_i = r(g_i^(-1) h_i)`; these are finitely many matrices. The projections `B_i T_(k(i)) B_i^(-1)` do what is asked, with new constants. (If `k(j) < k(i)` for some `i < j`, then `j - i` is bounded, only finitely many matrices occur, and the constants take care of it.)

**(b) Words that are infinite in both directions.** Let `w` be such a reduced word in `Y`. Its finite pieces have projections with the same `K` and `q`. By compactness a subsequence converges, and we get projections `T_i(w)` for all integers `i` with the same estimates. They are unique: the image `E+_i(w)` of `T_i(w)` is the set of vectors that tend to 0 under `A_j ... A_(i+1)` for `j -> +infinity`, and the kernel `E-_i(w)` is the set of vectors that tend to 0 in the other direction. By uniqueness and compactness `T_0(w)` depends continuously on `w`. Every finite reduced word is a piece of such a `w`.

**(c) Invariant subspaces split.** *If `W` in `R^n` is invariant under `L`, then `W = (W ∩ E+_0(w)) + (W ∩ E-_0(w))` for every `w`.*

- Let `w` be periodic. Then `E+_0(w)` and `E-_0(w)` are the contracting and the expanding subspace of one matrix without eigenvalues of absolute value 1, the inverse of `r` of the period. `W` is invariant under this matrix, so it is the sum of its intersections with the two.
- Let `w` be arbitrary. It is a limit of periodic words `w_k`, since every finite reduced word can be prolonged to a cyclically reduced one. Pass to a subsequence on which `a = dim W ∩ E+_0(w_k)` and `b = dim W ∩ E-_0(w_k)` are constant; `a + b = dim W`. The dimension of an intersection does not drop in the limit. So `W ∩ E+_0(w)` and `W ∩ E-_0(w)` have dimensions at least `a` and `b`. They meet only in 0, so together they give `W`.

Hence `T_i(w) W` lies in `W` for all `i` (shift the word). So the `T_i(w)` induce projections of `R^n/W`, and all estimates pass to the quotient norm. *The action of `L` on `R^n/W` is hyperbolic along reduced words.*

**(d) End.** Let `W` be the real span of `N`, and `N' = W ∩ Z^n`. Then `N` has finite index in `N'`, and `Z^n/N'` is isomorphic to some `Z^k`. `L` acts on it by affine maps, with linear part hyperbolic along reduced words by (c); the choice of a basis changes only the constant `K`. By Theorem 2 the stabilizer `S'` of 0 in `Z^n/N'` is finitely generated (for `k = 0` it is `L`). `S'` permutes the finite set `N'/N` in `Z^n/N`, and `S` is the stabilizer of one point of this set. So `S` has finite index in `S'` and is finitely generated. Since the kernel `H_0 ∩ K_0` is finitely generated too, so is `H ∩ K`. ∎

**Remark.** For `n = 2` this contains steps 4 to 6 of the proof there at once.
