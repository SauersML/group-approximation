---
rg: 2
id: full-p-shift-over-hyperbolic-group-not-direct-prime-proof
kind: route
title: A one-sided inverse splits the full p-shift into itself and the image of the defect idempotent
target: full-p-shift-over-hyperbolic-group-not-direct-prime
requires:
  - direct-finiteness-fails-in-every-positive-char
---
Let `G` be the group of the premise for the prime `p`, with `S, T` in `F_p[G]`, `ST = 1` and `TS != 1`. Let `F_p[G]` act on `F_p^G` by right translations, extended linearly. These are continuous linear maps that commute with the shift, and the action is faithful.

Put `q = 1 - TS`. Then `q^2 = q`, `Sq = 0` and `qT = 0`. Let `X = q F_p^G`. It is the kernel of `1 - q`, so it is closed and invariant, a subshift; and it has more than one point because `q != 0`.

The map `x -> (Sx, qx)` from `F_p^G` to `F_p^G x X` is continuous and commutes with `G`. The map `(y, z) -> Ty + z` is its inverse:
- `T(Sx) + qx = x`;
- `S(Ty + z) = y + Sz = y`, because `z = qz` and `Sq = 0`;
- `q(Ty + z) = qTy + qz = z`.

So `[p]^G = [p]^G x X`, and repeating this gives `[p]^G = [p]^G x X^k`. Neither factor is a point, so `[p]^G` is not direct prime.

**Corollary.** Suppose `[p]^G = P_1 x ... x P_a` and `X = Q_1 x ... x Q_b` with nontrivial direct prime flows, `a, b >= 1`. Then `[p]^G = [p]^G x X` is also the product of all `a + b` of them, a direct prime factorization of a different length. If there are no such
factorizations, then one of the two flows is an expansive flow that is not a finite product of direct prime flows. []
