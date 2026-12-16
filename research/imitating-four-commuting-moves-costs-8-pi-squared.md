---
rg: 2
id: imitating-four-commuting-moves-costs-8-pi-squared
kind: claim
title: "Four n x n unitary matrices that almost commute and carry the index m have commutators whose squared Frobenius norms add up to at least 8 pi^2 |m|, up to a factor that tends to 1 as the commutators tend to 0, and this is sharp; the same holds for 2k matrices with an explicit sharp constant for every k"
distinct_from:
  dadarlat-linear-groups-have-nonzero-h2-windings: "That is about which groups have almost representations with a nonzero winding number. This is about how large the errors must be, for the groups Z^(2k), with the exact constant."
---

**The question.** Two moves commute if their order does not matter. Matrices of size `n` can imitate two commuting moves with a small error and still be far from every pair that commutes exactly. The best known example is due to Voiculescu: the shift `u` moves each basis vector to the next one, around a circle of `n` places, and the clock `v` multiplies the place `j` by `q^j`, where `q = e^(2 pi i/n)`. Then `uv = q vu`, up to the choice of direction. The error is about `2 pi/n`. What keeps this pair away from the commuting ones is a whole number, its *index*. It is 0 for matrices that commute, and it cannot change under small changes.

So an index is something an imitation carries although the original does not have it. What does it cost to carry it? How small can the errors be?

**Definitions.** For a matrix `X` let `||X||` be the operator norm and `||X||_p` the Schatten norm, `(sum of s^p over the singular values s)^(1/p)`. There is no factor `1/n`. `||X||_2` is the Frobenius norm: the root of the sum of the squares of all entries. Let `U_1, ..., U_d` be unitary `n x n` matrices, `[U_i, U_j] = U_i U_j - U_j U_i`, and `e` the largest of all `||[U_i, U_j]||`. If `e` is smaller than a constant `e_d`, a vector bundle of rank `n` over the torus `T^d` belongs to them: glue the opposite sides of the cube `[0,1]^d` with the matrices `U_i` and correct the small mistakes at the corners. For `d = 2k` the *index* `m` is the integral of the top part `ch_k` of its Chern character, a whole number. (It is not the usual Chern number `c_k`: lower Chern classes enter, and a factor. For example `m = -c_2` for `k = 2` if `c_1 = 0`.) It is 0 if the `U_i` commute, it adds up for block sums, and it does not change under small changes as long as `e < e_d`. Section 1 of the proof has the exact construction. Two cases can be computed by hand:

- for two matrices, `m = (i/2 pi) Tr log(U_1 U_2 U_1^* U_2^*)`;
- if all pairs commute up to numbers, `U_i U_j = e^(2 pi i t_ij) U_j U_i` with `|t_ij| < 1/2`, then `m = (-1)^k n Pf(t)`. For four matrices this is `m = n (t_12 t_34 - t_13 t_24 + t_14 t_23)`. Here `e` need not be small, `|t_ij| < 1/2` is enough.

**Theorem.** The constants `C` and `e_(2k)` depend only on `k`, not on the size `n`.

1. *The price.* If `2k` matrices with `e < e_(2k)` have the index `m`, the sum over all pairs `i < j` satisfies

        sum ||[U_i, U_j]||_k^k   >=   (1 - C e) z_k |m|,        z_k = k (2 pi)^k / (1 * 3 * 5 ... (2k-3)).

   So `z_1 = 2 pi`, `z_2 = 8 pi^2`, `z_3 = 8 pi^3`. (For `k = 1` the empty product is 1.) For four matrices: *the six squared Frobenius norms add up to at least* `8 pi^2 |m|`, *up to the factor* `1 - C e`.
2. *It is sharp.* For every `k` and `m` there are such matrices, of growing size, with `e -> 0` for which the sum tends to `z_k |m|`, and all its terms tend to the same number. For `k = 1` one can take the shift and the clock, and for `k = 2` the matrices below.
3. *How small can all errors be at once?* Fix `k`, `m` not 0, and `k < p <= infinity`. Among all `2k` matrices of size `n` with index `m`, the least possible value of the largest `||[U_i, U_j]||_p` lies, for all large `n`, between two constants times `n^(1/p - 1/k)`. The constants depend on `k`, `m` and `p`. For two and for four matrices it is

        (1 + o(1)) 2 pi |m| n^(1/p - 1)       and       (1 + o(1)) 2 pi sqrt(|m|/3) n^(1/p - 1/2).

4. *Two matrices, for all errors.* If only `e < 2`, then still `||[U_1, U_2]||_1 >= 4 |m|` and `||[U_1, U_2]|| >= 2 sin(pi |m|/n)`.

![The errors get smaller, their total does not](../notes/index/price.svg)

**The number.** `8 pi^2 = 78.96` is known from physics: it is the action of one instanton, the smallest amount of energy with which a field in four dimensions can carry one unit of topological charge. Four almost commuting matrices are such a field on a world with a single point. The theorem says that the price is the same there in the limit of small errors, with a bound that does not depend on the size. In fact the two worlds translate into each other: every field on a torus can be written as a family of large matrices with the same index and, in the limit, the same total error, and every family of matrices with small errors comes from a field that costs no more, up to the factor `1 + C e`.

**An example to check by hand.** Take the shift `u` and the clock `v` of size `N >= 3`, and

    U_1 = u x 1,   U_2 = v x 1,   U_3 = 1 x u,   U_4 = 1 x v        (matrices of size n = N^2, x is the tensor product).

Four of the six pairs commute. In the other two the commutator is `(q - 1)` times a unitary matrix of size `N^2`. So the sum is `2 N^2 |q - 1|^2 = 8 N^2 sin^2(pi/N)`, which tends to `8 pi^2` from below. Here `t_12 = t_34 = 1/N`, all others are 0, and the index is `N^2/N^2 = 1`.

**A better one, if every single error counts.** Let `q = e^(2 pi i/(3a))`. Take `u, v` of size `3a` with `uv = q vu`, and `u', v'` of size `a` with `u'v' = q^3 v'u'`, and

    U_1 = u x 1,   U_2 = v x 1,   U_3 = u^(-1) v x u',   U_4 = uv x v'        (size n = 3a^2).

Now all six pairs commute up to the same small factor `q` or `1/q`. All `t_ij` are `1/(3a)`, only `t_24` is `-1/(3a)`, so the index is `3a^2 * 3/(9a^2) = 1`. All errors are `2 sin(pi/(3a))`, about `2 pi/sqrt(3n)`. This is smaller by the factor `1/sqrt(3)` than in the first example, and by part 3 no quadruple with an index other than 0 does better in the limit. Already `a = 1` is pretty: four matrices of size 3, one for each of the four directions in the plane with nine points.

**The idea.** The errors are the curvature of a bundle over the torus, and the index is the integral of a polynomial of degree `k` in the curvature. For two matrices it is linear, so the errors themselves must add up to `2 pi |m|`. For four it is quadratic, so the squares must add up. This is the inequality of Bogomolny. The point to prove is that the bundle can be built such that its curvature is nowhere larger than the errors, up to terms of second order, and with constants that do not depend on `n`: the curvature is at every place at most an average of the errors, each turned by a unitary matrix.

For the sharpness look at the round sphere of dimension `2k` and its half-spin bundle. There all inequalities are equalities at every point. The quantity that counts does not change if the space is stretched differently at different places without changing angles, so one may unroll the sphere, put it on a large torus, and read off matrices from a fine grid.

**What it says.**
- *Large matrices do not make it cheaper, they only spread the cost.* The single error goes to 0, the total stays.
- *The norm decides which index one can see.* In a norm with `p <= k` the index of `2k` matrices forces an error that does not go to 0; for `p > k` the error can go to 0. That the index vanishes for `p <= k` is a theorem of Glebe for all countable groups (arXiv:2509.25869), and for `Z^(2k)` Dadarlat and Glebe have the examples for `p > k`. The theorem above gives the size of the jump at the border `p = k`, in the limit `e -> 0`.

**Who can use this.**
- *Physics on small lattices.* The one-point lattice with large matrices is a standard model for gauge theory (Eguchi and Kawai; Gonzalez-Arroyo and Okawa). Part 1 is the energy bound for a given topological charge there, for all matrices with small errors, with a proof that does not depend on the size.
- *Numerical work.* Whoever has four matrices with small commutators and wants to know whether commuting ones are near: if the total is clearly below `8 pi^2` and `e` is small, the index is 0, and this obstruction is absent. (For a practical test one needs the constants `C` and `e_4`; we have not computed them.)
- *Stability of groups.* If a group contains four commuting elements, the bound holds for the matrices that imitate these four.

**Open.**
- What is the exact constant in part 3 for six and more matrices? If the errors must be spread evenly over a huge space, the round sphere is no longer the best shape.
- What is the least total for four matrices with index 1 if `e` need not tend to 0, only `e < e_4`? In the first example the total is below `8 pi^2` for every `N`. Physicists know small instantons on lattices that are cheaper than `8 pi^2` (Hernandez and Sundrum, hep-lat/9604009).
- Is there an exact price for other groups with an index in dimension 4? For products of two surface groups yes, and it is smaller than `8 pi^2`: `index-of-surface-group-products-has-a-polygon-price`. For other groups we do not know.

**Literature** (2026-12-16; eight web searches; the papers of Glebe and of Dadarlat and Glebe read in part, van Baal's pages 1 to 14). The index of two almost commuting unitary matrices is due to Voiculescu and to Exel and Loring; the case of two matrices is a direct consequence of their formula. Glebe (arXiv:2509.25869v2) proves the vanishing for `p <= k`, and in Corollary 1.2 that matrices of size `N r^k` with operator norm errors below `c/r` have `ch_k = 0`, where `c > 0` is not given; so for the operator norm the exponent in part 3 is known. Dadarlat and Glebe (arXiv:2509.23950, Section 8) build examples for `Z^d` from tensor products and block sums of Voiculescu's pair, and remark that their matrices do not have the smallest possible size. The second example above belongs to the "twist eating" matrices of physics ('t Hooft; Gonzalez-Arroyo and Okawa; van Baal, Comm. Math. Phys. 92 (1983), 1-18). Van Baal computes the energy of such matrices and finds multiples of `8 pi^2` in his normalization. One-point matrices with a topological charge were studied by Kiskis, Narayanan and Neuberger (hep-lat/0203005) and by Kikukawa and Suzuki (hep-lat/0207009). Kikukawa and Suzuki treat matrices that come from a lattice field with values in `U(1)`. For these they bound the charge by the size `n` and the largest error (after their formula (3.25)); solved for the error this is the operator norm bound with the constant `2 pi (|m|/((2k-1)!! n))^(1/k)`, the same as in our proof. They also compute the action for constant fields and bound it from below with a constant that is not sharp (3.27, 3.28). What we add is the bound for all matrices, in the norms where the total does not depend on `n`, and the sharpness. We found no earlier statement of these.
