---
rg: 2
id: two-higman-relations-are-mf-but-not-matricially-stable-pf
kind: route
title: "The shared letter has finite odd order in every exact solution, so its square root is one of its powers; in the amalgam it isn't"
target: two-higman-relations-are-mf-but-not-matricially-stable
requires:
  - amenable-edge-graphs-of-rf-groups-are-mf-with-traces
---

**1. `K` is MF with traces.** `K_2` is the amalgam of `< a, b | b a b^-1 = a^2 >` and `< b, c | c b c^-1 = b^2 >` along `<b>`. Both groups are copies of `BS(1,2)`, which is solvable, so amenable, and `b` has infinite order in both. In the same way `K_3` is the amalgam of `K_2` and `< c, d | d c d^-1 = c^2 >` along the infinite cyclic group `<c>`. So `K` is the fundamental group of a path of groups with amenable vertex groups and infinite cyclic edge groups. By `amenable-edge-graphs-of-rf-groups-are-mf-with-traces` it is MF with traces.

**2. `w` is not 1 in `K`.** As `K_2` embeds in `K_3`, it is enough to look at `K_2`. From `c x c^-1 = b` we get `c x^2 c^-1 = b^2 = c b c^-1`, so `x^2 = b`. If `x = b^j`, then `b^(2j-1) = 1`, which is false because `b` has infinite order. So `x` lies in the second factor and not in `<b>`. The element `a` lies in the first factor and not in `<b>`: that factor is the semidirect product of `Z[1/2]`, which contains `a ≠ 1`, with `<b>`. Therefore

    w = x · a · x^-1 · a · x · a^-1 · x^-1 · a^-1

is an alternating product of eight elements outside the amalgamated subgroup. By the normal form theorem it is not 1.

**3. `w` is 1 in finite dimension.** Let `A, B, C` be unitary matrices with `B A B^-1 = A^2` and `C B C^-1 = B^2`. The matrices `B` and `B^2` have the same finite set `Z` of eigenvalues. So squaring maps `Z` onto `Z`, and it permutes `Z`. Hence there is `k >= 1` with `z^(2^k) = z` for all `z` in `Z`, and `B` has finite odd order `m`. The matrix `X = C^-1 B C` has the same order, and `X^2 = B` as in step 2. So

    X = X^(m+1) = (X^2)^((m+1)/2) = B^((m+1)/2).

So `X` is a power of `B` with a positive exponent, and `X A X^-1` is a power of `A`. It commutes with `A`, so `w(A,B,C) = 1`.

**4. The distance.** Let `eps > 0`. By step 1 and the definition of MF with traces there are unitary matrices `u = (u_a, u_b, u_c)`, and `u_d` for `K_3`, of some size `n`, that fulfil the relations of `K` up to `eps` and have `|tr w(u)| < 1/100`, where `tr` is the normalized trace. (Take a map on a finite set that contains all subwords of the relators and of `w`, with a small enough error.) Then

    ||w(u) - 1||^2 >= tr((w(u) - 1)* (w(u) - 1)) = 2 - 2 Re tr w(u) > 1.98.      (*)

Let `v` be any tuple of unitary matrices of one size, possibly 0, and suppose that an exact solution `(A, B, C)`, or `(A, B, C, D)`, has distance at most `1/12` from `u ⊕ v` at the letters `a, b, c`. As a word in the letters `a, b, c` and their inverses, `w` has length 16: `x` has three letters and occurs four times with its inverse, and `a` occurs four times with its inverse. For unitary matrices the distance of two products is at most the sum of the distances of the factors. So

    ||w(u ⊕ v) - w(A,B,C)|| <= 16/12 = 4/3.

By step 3, `w(A,B,C) = 1`. And `w(u ⊕ v) = w(u) ⊕ w(v)`. So `||w(u) - 1|| <= 4/3`, and `||w(u) - 1||^2 <= 16/9 < 1.98`, against (*). QED

**Where finite dimension is used.** Only in step 3: the set of eigenvalues is finite, so squaring permutes it. On a Hilbert space of infinite dimension the regular representation of `K` is an exact solution with `w` not 1.
