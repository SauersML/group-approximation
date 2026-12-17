# Draft: the curvature tensor in dimensions 5 to 8

*17 December 2026. The argument was read as correct by one independent reader; the ranks marked [C] are not yet confirmed. The repair for rank 1 in dimension 5, the spaces of several tensors of one weight, the spans in Section 5 and the proof of Lemma 5(c) are from the reader. Every line marked [C] is a rank that has to be confirmed.*

**State.** Dimensions 7 and 8 need only the ranks of Section 4. The reader has found them with one program; they count as proved when `rank_small.py`, written without looking at the reader's program, agrees. In dimensions 5 and 6 the case `E ≠ 0` needs the ranks of Sections 2 and 3 (same program), and the case `E = 0` needs the test of Section 5 (`rank_large.py`), whose outcome is open.

**Which files belong together.** This text; `rank_small.py`, sha256 6043eaeceeaa; `rank_large.py`, sha256 e8568825d3d0. The older `low_dims.py` (41561eda97b3) is not used any more.

Notation: `V` of dimension `n` with its bilinear form, over the complex numbers; `d = n(n-1)/2`; `C_n = dim Curv(V)` = 50, 105, 196, 336. G1 and G2 hold for a generic metric for all `n >= 5`. Left is G3, about the equation

    β( S∘E - X·R ) = 0.                                                       (*)

`B^r` = pairs `(R,S)` with a solution `(E,X) ≠ 0` and `rank E <= r`; `B_3` = pairs with a solution that is not a multiple of `(1,0)`. Needed: `codim B_3 > n` for `n = 6, 7, 8`; for `n = 5` it is enough that `codim B^r > 5 - r` for `r = 0, ..., 4`, where `B^4 = B_3`.

## 1. E of small rank

Let `E ≠ 0` have the kernel `H`, and let `ρ(E)` be the rank of `S -> β(S∘E)` on `ker β`.

**Lemma 5.** *(a) If (*) holds, then `β(X·R)` vanishes on `Λ^3 H`; this is a linear condition on `X|_H` only. (b) If `E` has rank 1, `ρ(E) = C_n - d`. (c) If `E` has rank 2, `ρ(E) = 2C_n - (2n^2 - 3n)`: 65, 156, 315 for `n` = 5, 6, 7.*

*Proof.* (a) `S∘E` vanishes on `H`, and `β(X·R)(a,b,c)` contains only `X(a), X(b), X(c)`.
(b) `E = e⊗f`; `S(e)` is arbitrary in `Curv(V)`, and the kernel of `Z -> β(f⊗Z)` is `Λ_f`.
(c) Let `E = e_1⊗f_1 + e_2⊗f_2`.
*The pair `(S(e_1),S(e_2))` is arbitrary.* Let `A_1, A_2` in `Curv(V)` be the linearised curvatures of the quadratic metrics `h_1, h_2`. A metric with linear coefficients is a Lie derivative `L_η` of the flat one with a quadratic field `η`; take this for `∂_2h_1 - ∂_1h_2`. Choose a cubic field `ζ` with `∂_2ζ = η` and replace `h_1` by `h_1 - L_ζ`; this does not change `A_1`. Now `∂_2h_1 = ∂_1h_2`, so there is a cubic `h` with `∂_1h = h_1`, `∂_2h = h_2`, and the derivative of its curvature is the `S` wanted.
*The kernel of `(A_1,A_2) -> β(f_1⊗A_1 + f_2⊗A_2)` has dimension `2n^2-3n`.* Let `p_1, p_2` be dual to `f_1, f_2`, and `h, h'` in `H`, of dimension `n-2`. The conditions are `A_1(h,h') = 0`, `A_2(h,h') = 0` and `A_1(p_2,h) = A_2(p_1,h)`. By the first two, `A_s` consists of three quadratic forms `a_s(q,q')(h,h') = A_s(p_q,h;p_q',h')` on `H`, symmetric in `q,q'`; of two linear forms `A_s(p_q,h;p_1,p_2)`; and of the number `A_s(p_1,p_2;p_1,p_2)`. The third says `a_1(2,q') = a_2(1,q')` for `q' = 1,2`, so 4 of the 6 quadratic forms are free, and it leaves 3 of the 4 linear forms free. Together `4(n-2)(n-1)/2 + 3(n-2) + 2 = 2n^2 - 3n`. []

*Counts.* Let `j` be the rank of `X|_H -> β(X·R)|_(Λ^3 H)`, a map on a space of dimension `(n-q)d`, `q = rank E`. The pairs `(R,S)` with a solution of this kind, for `R` in a set of codimension `c` (for each `H`), have codimension at least
- `c + (C_n - d) - (2n-1) - ((n-1)d - j) - d + 1` for `q = 1`;
- `c + 2C_n - (2n^2-3n) - (4n-4) - ((n-2)d - j) - 2d + 1` for `q = 2`.

*Weights.* For different integers `w` in a set `I = -I` let `V` have the basis `e_w`, `<e_w,e_-w> = 1`, and let `λ(z)e_w = z^w e_w`. If `j <= j_0` for some `H` is a closed condition on `R`, then `c` tensors of different weights for which `j > j_0` holds for all coordinate subspaces `H` show that this set of `R` has codimension at least `c`: the fixed points of `λ` are pairs of a line of one of the weights and a coordinate subspace.

## 2. n = 5, E ≠ 0

- *`B^4 = B_3`: codimension at least 2.* A pencil of pairs `(R,S)` for which the system has rank 74 everywhere. **[C]** (part `rest`, last line: onto in degree 74)
- *Rank exactly 3: at least 3.* If all `E - s` have rank at least 3, then `E` degenerates to the nilpotent type (3,2). `ρ(3,2) >= 73` **[C]** gives `73 - (21 + 50 - 1) = 3`. Otherwise `E = s·(projection of rank 3)`, so `ρ(E) = ρ(1 - E/s) = 65` by Lemma 5(c), and these `E` form a set of dimension 13: `65 - (13 + 50 - 1) = 3`.
- *Rank exactly 2: at least 4.* By the count, `c + j` has to be at least 4. It is enough that `j >= 4` for the weights 1 and 2 (and so -1, -2) and all coordinate `H` of dimension 3. **[C]**
- *Rank exactly 1: at least 5.* The count gives `c + j - 18`. **[C]:** (i) for the weights 0, ±1, ±2 one has `j >= 19` for all coordinate hyperplanes; (ii) for `H` spanned by all basis vectors but `e_0`, five weights have `j >= 23`; (iii) the same for all but `e_2`. Every hyperplane is equivalent under the orthogonal group to the one in (ii) or the one in (iii). *Proof from (i)-(iii).* The `R` with `j <= 18` for some `H` have codimension at least 5 by (i). For a fixed `H` the `R` with `j <= 22` have codimension at least 5 by (ii) and (iii); with `j >= 19` the count is at least `5 + 1`. If `j >= 23`, it is at least 5.

So `B^1, B^2, B^3, B^4` minus `B^0` have codimension at least 5, 4, 3, 2, as needed.

## 3. n = 6, 7, 8, E not a multiple of 1

*`n = 8`:* by the count on the proof page. *`n = 6, 7`:* take `E` modulo multiples of 1.
- *`E` is not a multiple of 1 plus a matrix of rank at most 1.* **Lemma 6.** *Then `E` degenerates to `E_2`, nilpotent with two blocks of size 2 and the rest 0.* *Proof.* One needs `p_1, p_2` with `p_1, p_2, Ep_1, Ep_2` independent. If `p, Ep, E^2p` are independent, take `q` outside their span, `p_1 = p`, `p_2 = Ep + τq` with small `τ ≠ 0`. Otherwise `E` is, up to a multiple of 1 and a factor, a projection or of square 0, with rank at least 2 and, for a projection, corank at least 2; then `p_1, p_2` are easily found. [] So `ρ(E) >= 156, 315`, and the codimension is at least `156 - 124 = 32` and `315 - 194 = 121`.
- *`E` is a multiple of 1 plus a matrix of rank 1.* The count is `c + j - 10` for `n = 6` and `c + j + 16` for `n = 7`. So `n = 7` is done. For `n = 6` it is enough that `j >= 17` for the weights 1, 2, 3, 4 and all coordinate hyperplanes. **[C]** (the `R` with `j <= 16` then have codimension at least 8)
- *`E` is a multiple of 1:* then `β(X·R) = 0`. Sections 4 and 5.

## 4. n = 7, 8, E = 0

**Lemma 7.** *Let `M(t)` be a `u x m`-matrix of linear forms in `t = (t_1, ..., t_q)` over a field `F`, and `A_k` the forms of degree `k`. If for some `k` the map `A_k⊗F^u -> A_(k+1)⊗F^m`, `(f_i) -> Σ_i f_i·(row i of M)`, is onto, then `M(t)` has rank `m` for every `t ≠ 0` over the algebraic closure of `F`.* If the map is onto modulo a prime, it is onto over the rational numbers.

**Lemma 8.** *For different weights `m` let `L_m` be a space of tensors in `Curv(V)` of weight `m`, and let `β(X·R) = 0` have only the solution `X = 0` for all `R ≠ 0` in all `L_m`. Then `codim B^0 >= Σ dim L_m`.* *Proof.* Otherwise the closed cone `B^0` meets the sum of the `L_m` outside 0, and the circle has a fixed point in the projective variety of these points. It lies in one `P(L_m)`. []

For `R` of weight `m` the system splits into blocks, one for each weight of `X`. For `L_m` with a basis of `q` tensors each block is a matrix as in Lemma 7. The map `e_w <-> e_-w` gives `L_-m` from `L_m`.

**[C]** `rank_small.py`, parts `7` and `8`: for `n = 7` dimensions 3, 2, 1 for the weights 1, 2, 3, so codimension at least 12, where 8 is needed; for `n = 8` dimensions 1, 2, 2, 2 for the weights 1 to 4, so at least 14, where 9 is needed. Part `4` is a control: for `n = 4` there are more unknowns than equations, so it must fail.

## 5. n = 5, 6, E = 0: open

*What fails.* The span of the first version (two diagonal tensors, and tensors with the sign character `{i,i+1}`): each tensor of the second kind is bad by itself, and for `n = 5` two diagonal tensors always have a bad combination. Tensors with a weight give at least 2 for `n = 5` and at least 4 for `n = 6`; needed are 6 and 7.

*The new span.* The indices are divided into groups, and only the signs of whole groups are changed. A tensor has as character the set of groups that occur an odd number of times.

| `n` | groups | characters of the `n+1` tensors | degree `k` | blocks | columns of a block, at most |
|---|---|---|---|---|---|
| 6 | a = {1,2}, b = {3,4}, c = {5,6} | 0, 0, ab, ab, bc, bc, ac | 4 | 4 | 10400 |
| 5 | a = {1,2}, b = {3}, c = {4}, d = {5} | 0, ab, ac, ad, bc, bd | 10 | 8 | 27496 |

If `M(t)` satisfies the condition of Lemma 7 for this span, `B^0` meets it only in 0, so its codimension is at least `n+1`, and the dimension is done. `rank_large.py` works modulo 251: a success modulo any prime is a proof. A failure in one degree proves nothing; one degree more has more room, and other entries can be tried. Control: two diagonal tensors for `n = 5`, which must fail in every degree.

## 6. What would follow

If all lines [C] come out, a generic metric has G1, G2 and G3 (for `n = 5` the weaker G3') in all dimensions `n >= 5`, and the theorem holds for all of them. If only Section 5 fails, dimensions 5 and 6 stay open.
