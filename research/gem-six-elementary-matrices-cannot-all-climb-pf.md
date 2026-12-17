---
rg: 2
id: gem-six-elementary-matrices-cannot-all-climb-pf
kind: route
title: The highest of six neighbours belongs to a commutator, and a short walk goes down at every step and ends higher than it began
target: gem-six-elementary-matrices-cannot-all-climb
requires: []
---
## The identities

Let `c = a_ik` be one of the six, `j` the third index, `a = a_ij`, `b = a_jk`. Then `ab = cba`, and `c` commutes with `a` and `b`. So `a^p b^q = c^(pq) b^q a^p` for `p, q >= 0`.
Fix `N = 14` and `h = b^2 c^-N`. For `1 <= m <= 6` and all `i`:

    (1)  b^N c^-N h^i     = b^(N-2m) c^(N(m-1)) h^(i+m),
    (2)  a^N c^-N h^(i+m) = c^(N(m-1)) b^(2m) a^N h^i.

(1): both sides are powers of `b` and `c`; compare exponents. (2): `a^N c^-N h^m = a^N b^(2m) c^(-N-Nm) = c^(2Nm-N-Nm) b^(2m) a^N`. All exponents of `a, b, c` in front of `h` on the right are nonnegative, as `2m <= 12 < N`.

`F` is the finite set of all products of consecutive letters that occur below. The number of steps does not depend on the imitation. So if `e` is small enough, all identities and all inequalities `f(ax) > f(x)` that we use hold at all points outside a share `e' < 1/1000`. "At good
points" means outside such a share.

## Points

For each `x` one of the six numbers `f(a_ij^N x)` is the largest. So for one of the six, call it `c`, this happens for a share of at least `1/6` of the `x`. Let `E` be the set of the good points `c^N x` for these `x`. Its share is at least `1/6 - e'`, and for `y` in `E`

    f(y) >= f(a^N c^-N y)   and   f(y) >= f(b^N c^-N y).

*Let `1 <= m <= 6`. If `y` and `h^m y` were both in `E`,* then by (1) and (2) with `i = 0`

    f(y) >= f(b^N c^-N y) = f(b^(N-2m) c^(N(m-1)) h^m y) >= f(h^m y) >= f(a^N c^-N h^m y) = f(c^(N(m-1)) b^(2m) a^N y) > f(y).

This is impossible. So the seven sets `h^i E`, `i = 0, ..., 6`, are disjoint, up to a share `21 e'` in all. Their shares add up to at least `7 (1/6 - e')`, which is more than `1 + 21 e'`. Contradiction. QED

## Matrices

Write `m_g = g^* m g^` with `g^` the matrix of `g` (so `m_g` is "`m` at the point `gx`"). For self-adjoint `U, V` write `U >~ V` if `U = V + P + Z` with `P >= 0` and `rank Z <= C e d`, where `C` is a number that depends only on the number of steps used so far. This relation may be added up,
chained and conjugated a bounded number of times. The assumption gives `m_a >~ 2m` for the six `a`, since `Y - pYp` has rank at most `2 rank(1-p)`. The rank condition gives `m_(gk) >~ k^* m_g k^ >~ m_(gk)`. So `m_(wg) >~ 2^l m_g` if `w` is a product of `l` of the six matrices.

*A small rank costs little.* If `U, V` are positive and invertible, `U, V >= T >= 0`, and `rank(U-V) <= r d`, then `|tau(T U^-1) - tau(T V^-1)| <= r`: both `T^(1/2) U^-1 T^(1/2)` and `T^(1/2) V^-1 T^(1/2)` have eigenvalues in `[0,1]`, and their difference has rank at most `r d`.
The same bound holds for `tau(T (T+R)^-1)`, `T, R >= 0`, when `T` changes by a small rank and `R` stays, because this number is `1 - tau(R (T+R)^-1)`. So in such a quotient both `T` and `R` may be changed, one after the other.

*The highest of six.* Let `S` be the sum of the six `m_g`, `g = a_ij^N`. The six numbers `tau(m_g S^-1)` add up to `1`. So for one of the six, call it `c`, with `a, b` as above, and as inversion reverses the order,

    1/6 <= tau( m_(c^N) (m_(c^N) + m_(a^N) + m_(b^N))^-1 ).

For `i = 0, ..., 6` let `u_i = m_(h^i)`, `v_i = m_(a^N c^-N h^i)`, `w_i = m_(b^N c^-N h^i)`. Conjugate by the matrix of `c^-N h^i`, which does not change the trace. It carries the three matrices to `u_i, v_i, w_i` up to a small rank. So

    1/6 - C e <= tau( u_i (u_i + v_i + w_i)^-1 )      for i = 0, ..., 6.

*The walk.* By (1), `w_i >~ 2^(N-2) u_(i+m)`: for `m = 1` there are `N - 2` letters in front of `h^(i+1)`, and for `m >= 2` there are `N - 2m + N(m-1) >= N`. By (2), `v_(i+m) >~ 2^N u_i`. So for each `i` and each `l != i` in `0, ..., 6` we have
`v_i + w_i >~ 2^(N-2) u_l`. Take the average over the six `l`. As `2^(N-2) >= 6`, `u_i + v_i + w_i >~ u_0 + ... + u_6 =: U`. So `u_i + v_i + w_i = U + P + Z` with `P >= 0` and `Z` of small rank, and both `U + P` and `u_i + v_i + w_i` are at least `u_i`. Hence

    1/6 - C' e <= tau( u_i (U + P)^-1 ) <= tau( u_i U^-1 ).

Add up over `i = 0, ..., 6`: `7/6 - 7 C' e <= tau(U U^-1) = 1`. This is false for small `e`. QED
