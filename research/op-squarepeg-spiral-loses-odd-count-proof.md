---
rg: 2
id: op-squarepeg-spiral-loses-odd-count-proof
kind: route
title: Self-similarity reduces the infinite arc to a finite check in exact integer arithmetic, and the count lemma does the rest
target: op-squarepeg-spiral-loses-odd-count
requires: [op-squarepeg-mod2-count-lemma]
artifacts: [research/artifacts/op-squarepeg/spiral_germ_exact.py]
---
**The arc.** `E_0` runs from `1` to `1 + 5i/12` on the line `x = 1`, so `|z|` increases strictly along it from `1` to `13/12`.
By scaling `|z|` increases strictly along `E_k` from `|mu|^k` to `|mu|^(k+1)`. So `alpha` meets each circle about `0` in one
point, and since `nu a(r) != a(r)`, `G` is simple. The chord `[1, nu]` lies in `|z| <= 1` and meets `|z| = 1` only in its ends;
so `G'` is simple.

**Reduction.** Let `M = 56`, `d = |mu|^(-M) = (12/13)^56 < 0.0114`. Order `G` from `alpha` (outside to inside) through `0` to
`nu alpha` (inside to outside).

*Part 1.* Suppose `G` has a cyclic square. Its corners different from `0` lie on edges `E_k` or `nu E_k`; let `K` be the
largest index that occurs. Multiply by `mu^(-K)`: now the largest index is `0`. A corner on an edge of index `0` has
`|z| >= 1`. A corner that is `0` or lies on an edge of index `<= -M-1` lies in the disc `D = {|z| <= d}`. Two corners in `D`
are impossible: the side would be at most `2d`, all corners would have `|z| <= d + 2 sqrt(2) d < 1`. So there are two cases.

(A1) All corners are on the edges `E_k, nu E_k` with `-M <= k <= 0`, and at least one is on an edge of index `0`.

(A2) One corner `w` is in `D`, and the three others are on these edges, at least one on an edge of index `0`. In the order of `G`,
`w` comes after the corners on `alpha` with index `>= -M` and before those on `nu alpha`.

(A1) is a finite list of quadruples of edges. For a fixed quadruple and orientation `o = +-1` the corners `z0, z1, z2, z3`
form a square if and only if `z1 = ((1+oi) z0 + (1-oi) z2)/2`, `z3 = ((1-oi) z0 + (1+oi) z2)/2`, `z0 != z2`. With
`z_j = P_j + t_j D_j`, `t_j` in `[0,1]`, this is a linear system for `(t0,t1,t2,t3)`. Eliminating `t1, t3` by the cross
products with `D1, D3` leaves two equations for `(t0, t2)`. Three corners of a square are not on one segment, so
quadruples with three equal edges are left out. If two consecutive corners are on one edge, their parameters have to
increase.

(A2) is a finite list of triples of edges `e1, e2, e3`, the cyclic order being `w, e1, e2, e3`. Put `z1 = w + p`,
`z3 = w + oi p`, `z2 = w + (1+oi) p`. The two conditions that `z1` and `z3` lie on the lines of `e1` and `e3` determine `p` as
an affine function of `w` (the determinant is checked to be non-zero). The triple is excluded if, for all `w` in the box
`|Re w|, |Im w| <= d`, either `z2` is not on the line of `e2`, or one of the parameters of `z1, z2, z3` on its edge is outside
`[0,1]`. These are affine functions of `w`, so their exact range on the box is known.

After multiplication by a common denominator all numbers are integers, and the script
`research/artifacts/op-squarepeg/spiral_germ_exact.py` (pure Python integers; only `d` is rounded, upwards; about three seconds) finds:
no solution in (A1), for 114 edges; all 25988 cases of (A2) excluded, no determinant zero. So `G` has no cyclic
square.

*Part 2.* Let a cyclic square of `G'` have a corner on `[1, nu]`. If all its other corners are on the chord or on edges of index
`0 <= k <= M`, it is in the finite list of quadruples from the `2(M+1)` edges and the chord, with at least one corner
on the chord (a linear system with determinant zero and a solution with `t0, t2` in `[0,1]` occurs neither here nor in (A1); the script would report it). Otherwise let `K >= M + 1` be the largest index and multiply by `mu^(-K)`. The corners on the chord are now
in `D`, since `|mu|^(-K) < d`; so are the corners on edges with original index `<= K-M-1`; one corner is on an edge of index
`0`. As before exactly one corner is in `D`, and it lies in the order between the corners on `alpha` and
those on `nu alpha`. This is case (A2), which was excluded for every position of `w` in the box. The finite list gives exactly three solutions. They are, with the edges `alpha_k = E_k`,
`beta_k = nu E_k`, the chord `c`, and in the order of `G'`:

- `alpha_8, alpha_4, c, beta_4`; `alpha_7, alpha_6, c, beta_1`; `alpha_4, alpha_2, c, c`.

In all three the four parameters are strictly between `0` and `1` and the determinant of the linear system is not zero.

*Transversality.* At a square, `F` of the lemma, as a function of `(z0,z1,z2,z3)` in `C^4 = R^8`, is a submersion to `R^4`: the first
entry is `z0 - z1 + z2 - z3`, and with this fixed `d0, d1` are free, and the differentials of `|d0|^2 - |d1|^2` and `d0.d1` are
independent as `d0 != 0`. Near the square its zero set is the linear space of the two equations for `z1, z3` above, for
the given `o`. So `dF` restricted to the edge directions is injective exactly if the linear system has a non-zero
determinant.

*Part 3.* The length of `E_k` is `(5/12)|mu|^k`, so `J` has finite length. At points other than `0` it is locally a polygon
without cusps, hence locally monotone. At `0` it is not, as it winds round `0` infinitely often. *Small squares:* a sequence of cyclic
squares of `J` with sizes tending to `0` has a subsequence whose parameters tend to one point `y`. If `y` is not the
parameter of `0`, this contradicts monotonicity near `y` (Step 3 in the proof of the lemma). If it is, the squares are eventually in
`G`, against part 1. So for some `e0 > 0`, `J` has no cyclic square of size `<= e0`; every `e <= e0` is admissible. Let
`J_k` be `J` with the part of `G` in `|z| <= |mu|^(-k)` replaced by the chord `C_k = mu^(-k)[1, nu]`. It is a simple closed polygon, and
`J_k -> J` uniformly. By items 2 and 3 of the lemma `I_e(J_k) = I_e(J)` for large `k`, and the total count of `J_k` is `1`.
Take `e < min(e0, 1/2)`. A cyclic square of `J_k` of size `<= e` has a corner on `C_k`, otherwise it would be a cyclic
square of `J`. So for large `k` it lies in `|z| <= |mu|^(-k) + e < 1`, hence on the part of `mu^(-k) G'` there. So it is one of the images of the three squares
of part 2 under `z -> mu^(-k) z`, and for large `k` all three images do lie in `|z| < 1` and have size `<= e`. So, with affine parameters on each edge and because the count is additive, the count of the
squares of size `<= e` is `3 = 1` mod 2, and `I_e(J) = I_e(J_k) = 1 - 1 = 0`.

If locally monotone Jordan curves `c_n` converge to `J`, then for small `e` and large `n` item 2 gives
`I_e(c_n) = I_e(J) = 0`, and the total count of `c_n` is `1` by item 3. So the count of the squares of size `<= e` is `1`.
