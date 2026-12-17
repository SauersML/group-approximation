---
rg: 2
id: no-group-has-a-clock-at-bounded-area-proof
kind: route
title: "In a van Kampen diagram with few faces the long periodic stretches are glued to each other, and their lengths can be changed until the exponent is 0"
target: no-group-has-a-clock-at-bounded-area
requires: []
---

Notation as in the claim: `F` is a free group of finite rank, `R` a finite set of words, `v` in `F`, `w(x)` a word in the letters of `F` and one more letter `x`, and `K` a set of integers that contains a nonzero multiple of every `m ≥ 1`. For all `k` in `K` the element `w(v^k)` has area at most `A`, that is, it is a product in `F` of at most `A` conjugates of elements of `R` and their inverses. We show the same for `w(1)`.

**0. Preparation.** If `v = 1` in `F`, there is nothing to show. Otherwise write `v = h v' h^-1` with `v'` cyclically reduced, and put `h` into the constants of `w`. So let `v` be cyclically reduced. Write

    w(x) = g_0 x^(e_1) g_1 ... x^(e_m) g_m      with all e_i nonzero.

If `m = 0`, then `w(1) = w(v^k)` and we are done. One of the two sets `{k in K : k > 0}` and `{-k : k in K, k < 0}` still contains a multiple of every number; for if the first fails for `m_1` and the second for `m_2`, then `K` fails for `m_1 m_2`. Replacing `x` by `x^-1` if necessary, we use positive `k` only. Let `H` be the sum of the lengths `|g_i|`, and `r` the largest length of a word in `R`.

**1. The diagram.** Let `k > 0` be in `K`. By van Kampen's lemma there is a connected, simply connected planar complex `D` with at most `A` faces, each reading an element of `R` or its inverse, whose boundary cycle reads the word

    W = g_0 v^(k e_1) g_1 ... v^(k e_m) g_m

exactly as it is written; if `W` is not reduced, add edges that stick out for the pairs that cancel. The stretches `v^(k e_i)` are called *blocks*.

**2. Few segments.** A *corner* is a pair of neighbouring letters of the cyclic word `W`. The corners that do not lie inside a block are called *marked*. They lie in the `m` cyclic gaps between the blocks, and a gap with a constant of length `l` has `l + 1` corners. So there are at most `H + m` marked corners. Shrink each connected union of closed faces to a point. These unions are simply connected, because `D` is, so what remains is a tree. Call a vertex of the tree *special* if it comes from faces, or carries a marked corner, or does not have degree 2.
- At most `A` vertices come from faces, and at most `H + m` carry a marked corner.
- At a leaf that does not come from faces the word `W` turns back, `y y^-1`. This does not happen inside a block, because `v` is cyclically reduced. So such a leaf carries a marked corner, and the leaves are among the vertices counted so far.
- There are fewer vertices of degree at least 3 than leaves.

So there are at most `B = 2(A + H + m)` special vertices. They cut the tree into fewer than `B` segments, and `B` does not depend on `k`.

**3. Long segments.** Call a segment *long* if it has at least `2|v|` edges. The boundary cycle runs along each of its two sides once.
- A letter of a constant `g_i` has marked corners at both ends. So its edge is a segment of length 1, which is not long. Inside a long segment no corner is marked. So each side of a long segment lies in one block.
- The two sides lie in blocks of opposite directions, `v^+` and `v^-`. Otherwise a word `u` with `|u| ≥ |v|` and its inverse would both be subwords of powers of `v`, or both of powers of `v^-1`. Then `v` would be conjugate to `v^-1`, which is impossible in a free group for `v ≠ 1`.

Number the long segments `j = 1, ..., s`, with `s < B`. Let `n_ij` be 1 if one side of segment `j` lies in block `i`, and 0 otherwise. Let `l_j` be the length of segment `j`. Every other letter of a block lies on a face (at most `A r` letters) or on a side of a short segment (at most `4 B |v|` letters). So for each `i`

    0 ≤ k |e_i| |v| - Σ_j n_ij l_j ≤ C      with C = A r + 4 B |v|.            (1)

**4. Changing the lengths.** Let `D_1, ..., D_s` be any integers. The label `u` of the long segment `j` begins with a cyclic rotation `v_j` of `v` or of `v^-1`. Replace this label by `v_j^(D_j) u`, as an element of `F`. A simply connected planar complex whose edges carry elements of `F` still has as its boundary word a product of conjugates of the labels of its faces and their inverses, one for each face. The faces have not changed. So the new boundary word has area at most `A`.

What has happened to the blocks? If a block `v^a p ...` is cut at the point after `v^a p`, where `p` is a beginning of `v` and the next `|v|` letters are `v_j`, then `v_j = p^-1 v p`, and `v^a p v_j^(D_j) = v^(a + D_j) p`. The same holds on the other side with inverses. So the block `v^(k e_i)` becomes the power of `v` with exponent `sign(e_i) (k |e_i| + Σ_j n_ij D_j)`. The constants `g_i` stay. Hence, for every integer `q`:

    if |e_i| (q - k) = Σ_j n_ij D_j for all i with integers D_j,
    then w(v^q) has area at most A.                                             (2)

**5. Reaching the exponent 0.** There are only finitely many matrices `N = (n_ij)`, because `s < B` and the entries are 0 or 1. Let `e = (|e_1|, ..., |e_m|)`; this is not 0.
- If `e` is not in the rational span of the columns of `N`, then the distance of `k |v| e` from the real span of the columns grows linearly with `k`, and (1) allows only finitely many `k`. Let `k_0 ≥ 1` be at least as large as every `k` that is allowed by such a matrix.
- If `e` is in the rational span of the columns, then some positive multiple `d_N e` is a combination of the columns with integer coefficients.

Let `d` be the product of all these `d_N`. Choose `k` in `K` that is a positive multiple of `2 d k_0`. Then `k > k_0`, so its matrix `N` is of the second kind, and `d_N` divides `k`. So `-k e` is a combination of the columns of `N` with integer coefficients, and (2) with `q = 0` says that `w(v^0) = w(1)` has area at most `A`. QED

**The method is not ours.** Changing the lengths of periodic pieces of a solution along a system of linear equations with integer unknowns is Bulitko's lemma (V. K. Bulitko, Equations and inequalities in a free group and a free semigroup, 1970); see section 4.3 of F. Dahmani and V. Guirardel, arXiv:0901.1830, and section 8 of N. Touikan, arXiv:0912.0924. There it is used to make exponents small. Here it is used, together with divisibility, to make one of them 0.
