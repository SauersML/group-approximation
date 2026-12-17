---
rg: 2
id: generic-bianchi-rigidity-in-dimensions-5-to-8-proof
kind: route
title: Proof that in dimensions 5 to 8 the Bianchi equation of a generic metric has only the obvious solutions, up to a small bad set in dimension 5
target: generic-bianchi-rigidity-in-dimensions-5-to-8
requires: []
---
Written by an AI agent on 17 December 2026. The repair for rank 1 in dimension 5, the spaces of several tensors of one weight, the spans in Section 5 and the proof of Lemma 1(c) are due to the first reader (also an AI). Lines marked **[C]** are ranks found by a computation, see Section 6.

`V` has dimension `n` and a nondegenerate symmetric bilinear form. We work over the complex numbers; this can only make the bad sets larger, and the real points of a complex cone have at most its dimension. `d = n(n-1)/2`; `Curv(V)` is the space of algebraic curvature tensors, of dimension `C_n = n^2(n^2-1)/12` = 50, 105, 196, 336 for `n` = 5, 6, 7, 8. For `T` in `V* ⊗ Curv(V)` let `(βT)_(abc,ij) = T_(a|bcij) + T_(b|caij) + T_(c|abij)`. For a covector `ξ ≠ 0` the kernel of `Z -> β(ξ⊗Z)` on `Curv(V)` is `Λ_ξ = {ξ^2 ∧ H}`, of dimension `d`. For `R` in `Curv(V)` and `S` in `ker β` we look at the equation

    β( S∘E - X·R ) = 0,      E in End(V),  X in V* ⊗ so(V),                      (*)

where `(S∘E)(v) = S(Ev)` and `(X·R)(v) = X(v)·R`. `(E,X) = (1,0)` is always a solution, because `β(S) = 0`. Let

- `B^r` = all `(R,S)` for which (*) has a solution `(E,X) ≠ 0` with `rank E <= r`;
- `B` = all `(R,S)` for which (*) has a solution that is not a multiple of `(1,0)`.

These are closed cones, invariant under `O(V)`. We have `B = B^(n-1)`: subtract from `E` one of its eigenvalues.

**Theorem.** *(a) For `n = 6, 7, 8` the codimension of `B` in `Curv(V) x ker β` is larger than `n`. (b) For `n = 5` the codimension of `B^r` is at least `6 - r`, for `r = 0, 1, 2, 3, 4`.*

## 1. E of small rank

Let `E ≠ 0` have the kernel `H`, and let `ρ(E)` be the rank of `S -> β(S∘E)` on `ker β`. It depends only on `E` up to conjugation in `GL(V)`, factors, and adding multiples of 1. It can only drop in a limit.

**Lemma 1.** *(a) If (*) holds, then `β(X·R)` vanishes on `Λ^3 H`; this is a linear condition on `X|_H` only. (b) If `E` has rank 1, `ρ(E) = C_n - d`. (c) If `E` has rank 2, `ρ(E) = 2C_n - (2n^2 - 3n)`: 65, 156, 315 for `n` = 5, 6, 7.*

*Proof.* (a) `S∘E` vanishes on `H`, and `β(X·R)(a,b,c)` contains only `X(a), X(b), X(c)`.
(b) `E = e⊗f`; `S(e)` is arbitrary in `Curv(V)`, and the kernel of `Z -> β(f⊗Z)` is `Λ_f`.
(c) Let `E = e_1⊗f_1 + e_2⊗f_2`.
*The pair `(S(e_1),S(e_2))` is arbitrary.* Let `A_1, A_2` in `Curv(V)` be the linearised curvatures of the quadratic metrics `h_1, h_2`. A metric with linear coefficients is a Lie derivative `L_η` of the flat one with a quadratic field `η`; take this for `∂_2h_1 - ∂_1h_2`. Choose a cubic field `ζ` with `∂_2ζ = η` and replace `h_1` by `h_1 - L_ζ`; this does not change `A_1`. Now `∂_2h_1 = ∂_1h_2`, so there is a cubic `h` with `∂_1h = h_1`, `∂_2h = h_2`, and the derivative of its curvature is the `S` wanted.
*The kernel of `(A_1,A_2) -> β(f_1⊗A_1 + f_2⊗A_2)` has dimension `2n^2-3n`.* Let `p_1, p_2` be dual to `f_1, f_2`, and `h, h'` in `H`, of dimension `n-2`. The conditions are `A_1(h,h') = 0`, `A_2(h,h') = 0` and `A_1(p_2,h) = A_2(p_1,h)`. By the first two, `A_s` consists of three quadratic forms `a_s(q,q')(h,h') = A_s(p_q,h;p_q',h')` on `H`, symmetric in `q,q'`; of two linear forms `A_s(p_q,h;p_1,p_2)`; and of the number `A_s(p_1,p_2;p_1,p_2)`. The third says `a_1(2,q') = a_2(1,q')` for `q' = 1,2`, so 4 of the 6 quadratic forms are free, and it leaves 3 of the 4 linear forms free. Together `4(n-2)(n-1)/2 + 3(n-2) + 2 = 2n^2 - 3n`. []

*Counts.* Let `j` be the rank of `X|_H -> β(X·R)|_(Λ^3 H)`, a map on a space of dimension `(n-q)d`, `q = rank E`. The pairs `(R,S)` with a solution of this kind, for `R` in a set of codimension `c` (for each `H`), have codimension at least
- `c + (C_n - d) - (2n-1) - ((n-1)d - j) - d + 1` for `q = 1`;
- `c + 2C_n - (2n^2-3n) - (4n-4) - ((n-2)d - j) - 2d + 1` for `q = 2`.

*Weights.* For different integers `w` in a set `I = -I` let `V` have the basis `e_w`, `<e_w,e_-w> = 1`, all other products 0, and let `λ(z)e_w = z^w e_w`. We take `I = {-2,...,2}` for `n = 5`, `{±1,±2,±3}` for `n = 6`, and so on. A tensor has *weight* `m` if its components are 0 unless the indices add up to `m`. If `j <= j_0` for some `H` is a closed condition on `R`, then `c` tensors of different weights for which `j > j_0` holds for all coordinate subspaces `H` show that this set of `R` has codimension at least `c`: otherwise it meets their span outside 0, and the circle `λ` has a fixed point (Borel) among the pairs of a line in this span and a subspace `H`; the fixed points are pairs of a line of one of the weights and a coordinate subspace. The map `e_w <-> e_-w` is in `O(V)`, so a tensor of weight `m` gives one of weight `-m`.

## 2. n = 5, E ≠ 0

- *Rank at most 4: codimension at least 2.* There is a pencil of pairs `(R,S)` for which the linear system (*), with 75 equations, has rank 74 for every member of the pencil. **[C]** So this 2-dimensional space meets the closed cone `B = B^4` only in 0.
- *Rank exactly 3: at least 3.* If all `E - s` have rank at least 3, every eigenvalue has at most two Jordan blocks, and `E` degenerates, up to factors, to the nilpotent type (3,2). `ρ(3,2) >= 73` **[C]** gives `73 - (21 + 50 - 1) = 3`: matrices of rank 3 have dimension 21, and `X` has 50 parameters. Otherwise `E = s·(projection of rank 3)`, so `ρ(E) = ρ(1 - E/s) = 65` by Lemma 1(c), and these `E` form a set of dimension 13: `65 - (13 + 50 - 1) = 3`.
- *Rank exactly 2: at least 4.* The count is `c + j`. For the weights 1 and 2 (and so -1, -2) one has `j >= 4` for all coordinate `H` of dimension 3. **[C]** So the `R` with `j <= 3` for some `H` have codimension at least 4, and for `j >= 4` the count is at least 4.
- *Rank exactly 1: at least 5.* The count is `c + j - 18`. **[C]:** (i) for the weights 0, ±1, ±2 one has `j >= 19` for all coordinate hyperplanes; (ii) for `H` spanned by all basis vectors but `e_0`, five weights have `j >= 23`; (iii) the same for all but `e_2`. By Witt's theorem every hyperplane is equivalent under the orthogonal group to the one in (ii), if its normal vector is not isotropic, or to the one in (iii). The `R` with `j <= 18` for some `H` have codimension at least 5 by (i). For a fixed `H` the `R` with `j <= 22` have codimension at least 5 by (ii) and (iii); with `j >= 19` the count is at least `5 + 1`. If `j >= 23`, it is at least 5.

Together with Section 5 (`codim B^0 >= 6`) this is part (b).

## 3. n = 6, 7, 8, E not a multiple of 1

Now `E` is taken modulo multiples of 1.

*`n = 8`.* `E` degenerates, up to factors and multiples of 1, to a matrix of rank 1: choose `e_1` such that `e_2 = Ee_1` is not a multiple of `e_1`, let `λ_t` multiply `e_1` by `1/t` and `e_2` by `t`, and take the limit of `t^-2 λ_t E λ_t^-1`. So `ρ(E) >= C_8 - d = 308`. The pairs `(E,X)` have `64 + 224 - 2 = 286` parameters. So the codimension is at least 22.

*`n = 6, 7`.*
- *`E` is not a multiple of 1 plus a matrix of rank at most 1.* **Lemma 2.** *Then `E` degenerates to `E_2`, nilpotent with two blocks of size 2 and the rest 0.* *Proof.* One needs `p_1, p_2` with `p_1, p_2, Ep_1, Ep_2` independent. If `p, Ep, E^2p` are independent, take `q` outside their span, `p_1 = p`, `p_2 = Ep + τq` with small `τ ≠ 0`. Otherwise `E` is, up to a multiple of 1 and a factor, a projection or of square 0, with rank at least 2 and, for a projection, corank at least 2; then `p_1, p_2` are easily found. [] So `ρ(E) >= 156, 315` by Lemma 1(c). The pairs `(E,X)` have `n^2 + nd - 2` = 124, 194 parameters, and the codimension is at least `156 - 124 = 32` and `315 - 194 = 121`.
- *`E` is a multiple of 1 plus a matrix of rank 1.* The count is `c + j - 10` for `n = 6` and `c + j + 16` for `n = 7`. So `n = 7` is done. For `n = 6` one has `j >= 17` for the weights 1, 2, 3, 4 and all coordinate hyperplanes. **[C]** So the `R` with `j <= 16` for some `H` have codimension at least 8, and for `j >= 17` the count is at least 7.
- *`E` is a multiple of 1:* then `β(X·R) = 0`, that is, `(R,S)` is in `B^0`. This is Section 4 for `n = 7, 8` and Section 5 for `n = 6`.

## 4. n = 7, 8, E = 0

**Lemma 3.** *Let `M(t)` be a `u x m`-matrix of linear forms in `t = (t_1, ..., t_q)` over a field `F`, and `A_k` the forms of degree `k`. If for some `k` the map `A_k⊗F^u -> A_(k+1)⊗F^m`, `(f_i) -> Σ_i f_i·(row i of M)`, is onto, then `M(t)` has rank `m` for every `t ≠ 0` over the algebraic closure of `F`.* *Proof.* If `M(t)x = 0` with `t, x ≠ 0`, the image lies in the kernel of `(g_1, ..., g_m) -> Σ g_i(t)x_i`, which is not everything. [] If the map is onto modulo a prime, it is onto over the rational numbers.

**Lemma 4.** *For different weights `m` let `L_m` be a space of tensors in `Curv(V)` of weight `m`, and let `β(X·R) = 0` have only the solution `X = 0` for all `R ≠ 0` in all `L_m`. Then `codim B^0 >= Σ dim L_m`.* *Proof.* Otherwise the closed cone `B^0` meets the sum of the `L_m` outside 0, and the circle has a fixed point in the projective variety of these points. It lies in one `P(L_m)`. []

For `R` of weight `m` the system splits into blocks, one for each weight of `X`. For `L_m` with a basis of `q` tensors each block is a matrix as in Lemma 3. **[C]** The condition of Lemma 3 holds for `n = 7` with dimensions 3, 2, 1 for the weights 1, 2, 3, so with the negative weights the codimension is at least 12, where 8 is needed. For `n = 8` it holds with dimensions 1, 2, 2, 2 for the weights 1, 2, 3, 4, so the codimension is at least 14, where 9 is needed.

## 5. n = 5, 6, E = 0

Tensors with a weight are not enough here. The indices of an orthonormal basis are divided into groups, and only the signs of whole groups are changed. A tensor has as character the set of groups that occur an odd number of times. We take `n+1` tensors:

| `n` | groups | characters of the `n+1` tensors | degree `k` | blocks | columns of a block, at most |
|---|---|---|---|---|---|
| 6 | a = {1,2}, b = {3,4}, c = {5,6} | 0, 0, ab, ab, bc, bc, ac | 4 | 4 | 10400 |
| 5 | a = {1,2}, b = {3}, c = {4}, d = {5} | 0, ab, ac, ad, bc, bd | 10 | 8 | 27496 |

Let `M(t)` be the matrix of the system `β(X·R(t)) = 0`, `R(t) = Σ t_i R_i`. The map of Lemma 3 in degree `k` splits into blocks, one for each class of characters of the monomials and unknowns. **[C]** All blocks are onto modulo 251. So `B^0` meets the span of the `n+1` tensors only in 0, and its codimension is at least `n+1`: 7 for `n = 6`, 6 for `n = 5`. []

## 6. The computations

All tensors have integer entries that are given by a formula in the programs (SHA-256 of the indices), and all ranks are computed exactly modulo a prime; a rank modulo a prime is at most the rank over the complex numbers.

| Statement | Needed | Found |
|---|---|---|
| `n = 5`, pencil, 75 equations, 74 unknowns after leaving out `(1,0)` | condition of Lemma 3 | holds in degree 74 |
| `n = 5`, `ρ(3,2)` | 73 | 74 |
| `n = 5`, rank 2: `j` for the weights 1, 2 | 4 | 7, 5 |
| `n = 5`, rank 1 (i): `j` for the weights 0, ±1, ±2 | 19 | 30, 25, 19 |
| `n = 5`, rank 1 (ii): `j` for the weights -2, ..., 2 | 23 | 26, 31, 35, 31, 26 |
| `n = 5`, rank 1 (iii): `j` for the weights -3, ..., 1 | 23 | 24, 30, 35, 30, 25 |
| `n = 6`, rank 1: `j` for the weights 1, 2, 3, 4 | 17 | 69, 62, 53, 45 |
| `n = 7`, `E = 0`: dimensions 3, 2, 1 | condition of Lemma 3 | holds |
| `n = 8`, `E = 0`: dimensions 1, 2, 2, 2 | condition of Lemma 3 | holds |
| `n = 6`, `E = 0`: the span of Section 5 | all 4 blocks onto | all 4 |
| `n = 5`, `E = 0`: the span of Section 5 | all 8 blocks onto | all 8 |

Controls that must fail do fail: tensors with a weight for `n = 4`, where there are more unknowns than equations, and two diagonal tensors for `n = 5`.

The programs and what they printed are in `experiments/curvature-ranks-2026-12-17/`: `rank_small.py` for all lines but the last two, modulo 2147483629, and `rank_large.py` for the last two, modulo 251. The ranks in all lines but the last two were first found by a reader with a program of their own; `rank_small.py` was written without looking at it and agrees. For the last two lines there is one program. The reader compared it with the equation, proved that its arithmetic makes no rounding error, and tested its elimination against another one.
