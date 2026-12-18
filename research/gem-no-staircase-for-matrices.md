---
rg: 2
id: gem-no-staircase-for-matrices
kind: claim
title: A positive matrix cannot be doubled by every one of finitely many unitary matrices that mix well, even if a small corner is exempt
distinct_from:
  internal-kazhdan-commutants-normalize-under-compressors: that is the full normalization theorem for commutants in matrix ultraproducts; this is only its last step, for one finite matrix size, with explicit constants and a half-page proof.
  kazhdan-compression-pairs-normalize-all-tracial-models: that is normalization in every tracial model, which its route all-trace-normalization-via-thom-no-drift derives from internality by Thom's no-drift theorem; this isolates an elementary inequality that can play the role of "no drift" once the commutants are honest algebras.
---

**Status.** Complete proof below. A second AI agent has redone every step, see `research-reviews/gem-no-staircase-for-matrices.md`; not read by a
human expert. The comparison with the papers under "Credit" has not been made.

**Credit.** The idea is not new. The size operator below is, up to a factor, the quotient of block size and multiplicity in Thom's paper arXiv:2609.27795
(conditional no-drift theorem), where it is also shown to grow with the algebra. Liu's normalization theorem uses the same kind of size. What
is offered here is a short elementary proof with explicit constants. We have not compared it line by line with those proofs.

**In words.** In a finite house there is no staircase on which every door leads up. For matrices "the floor" is a positive matrix, not a number.

`M_d` is the algebra of complex `d x d` matrices, `tau` the average of the diagonal, `<u,v> = tau(u* v)`, `|v|^2 = <v,v>`.

## Statement

**1. The local head count.** Let `A` be a unital *-subalgebra of `M_d`, `a_1, ..., a_D` an orthonormal basis of `A`, and `k_A = sum_j a_j a_j*`.
- `k_A` does not depend on the basis, `k_A >= 1`, `tau(k_A) = dim A`, and `k_(uAu*) = u k_A u*` for unitary `u`.
- If `A` lies in the *-subalgebra `B`, then `k_A <= k_B`. If moreover `B` contains a unitary `c` that is perpendicular to `A`, then `2 k_A <= k_B`.

**2. No staircase.** Let `k` in `M_d` be positive and invertible, let `t_1, ..., t_m` be unitary, and `g > 0` with

    sum_i |t_i x t_i* - x|^2  >=  g^2 |x - tau(x)|^2      for all self-adjoint x in M_d.

Suppose there are projections `p_i` with `tau(1 - p_i) <= e` and `p_i (t_i k t_i*) p_i >= 2 p_i k p_i` for all `i`. Then `e >= g^2 / (24 m + 8 g^2)`.

So the doubling must fail on a corner whose share is bounded below by a number that does not depend on `d` or on the size of `k`.

## Proof of 1

A unitary change of basis does not change `sum a_j a_j*`. The matrix 1 has length 1, so it can be the first basis vector, and `k_A >= 1`. The trace is
`sum |a_j|^2 = D`. If `A` lies in `B`, extend the basis: positive terms are added. Now let `c` be as stated. As `c` is unitary,
`<a_i c, a_j c> = tau(c* a_i* a_j c) = <a_i, a_j>`. And `<a_i c, a_j> = tau(c* a_i* a_j) = <c, a_i* a_j> = 0`, since `a_i* a_j` is in `A`. So `a_1, ..., a_D,
a_1 c, ..., a_D c` is an orthonormal family in `B`, and `k_B >= sum a_j a_j* + sum a_j c c* a_j* = 2 k_A`. QED

## Proof of 2

For `s > 0` let `f(k) = k (k + s)^-1`. If `s` grows from 0 to infinity, `tau(f(k))` falls continuously from 1 to 0. Choose `s` with `tau(x) = 1/2` for
`x = f(k)`. Fix `i`, write `t = t_i`, `p = p_i`, `q = 1 - p`, `k' = t k t*`. So `f(k') = t x t*`.

*Step 1: the corner costs at most `e`.* Let `0 < h < 1`. By Cauchy-Schwarz `k <= (1+h) p k p + (1 + 1/h) q k q`. On the range of `p` the matrix `p k' p` is
invertible, as it is at least `2 p k p`; so for large `N` also `k' + N q >= (1-h) p k' p`. With `h' = (1-h)/(1+h)` this gives `2 h' k <= k' + N q` for
large `N`. The function `f` is operator monotone, so `f(2 h' k) <= f(k' + N q) = f(k') + z`. Here `z = s (k'+s)^-1 - s (k'+Nq+s)^-1` satisfies
`0 <= z <= 1`, and its rank is at most the rank of `q`. Let `h -> 0` and take a limit point of the matrices `z`:

    f(2k) <= t x t* + z,     0 <= z <= 1,     tau(z) <= e.

*Step 2: `x` is almost a projection.* As functions of `k`, `f(2k) - f(k) = x(1-x)/(1+x) >= x(1-x)/2`. Take traces: `tau(x(1-x)) <= 2 tau(f(2k) - x) <= 2e`.

*Step 3: `t` hardly moves `x`.* Let `y = t x t* + z - x`. By step 1 and `f(2k) >= x` we have `0 <= y <= 2` and `tau(y) = tau(z) <= e`. So `|y|^2 <= 2e` and
`|z|^2 <= e`, and `|t x t* - x|^2 <= (sqrt 2 + 1)^2 e <= 6e`.

*Step 4: the mixing.* `|x - 1/2|^2 = 1/4 - tau(x(1-x)) >= 1/4 - 2e`. So `g^2 (1/4 - 2e) <= 6 m e`, which is the claim. QED

## What it is for

Let a subgroup `H` and moves `t_i` satisfy: `t_i H t_i^-1` lies in `H`, and some `c` commutes with all `t_i H t_i^-1` but is turned by a character of `H`.
If the matrices that commute with `H` form an algebra `A`, then `t_i A t_i*` contains `A` and `c`, and `c` is perpendicular to `A`. So `k_A` is doubled by every
`t_i`. With one `t` and no errors the trace gives the contradiction. With average errors and one `t` the doubling can drift through the space, and
nothing is wrong: one unitary never mixes (it commutes with itself). With several `t_i` that mix, part 2 ends the drift.

**Where finiteness is used.** Part 2 holds for infinite matrices with a trace as well. Finiteness enters only in part 1: `k_A` exists because `A` has
finite dimension.

## Attempts

- **What is missing for a group.** Three things, for models with average errors: (a) the matrices that almost commute with `H` must be close to an honest
  algebra; (b) "`A` almost lies in `t_i A t_i*`" must become an inclusion outside a small corner; (c) one must cut down to a piece of the space on which the
  `t_i` mix. If `q` is a projection that commutes with the `t_i`, then `q k q` is still doubled, so (c) needs only such a `q` on which the errors stay
  small. Alekseev, Liu and Thom (arXiv:2609.37761) prove (a) under a spectral gap condition; we know no short proof.
- **A way around (c).** `gem-rooms-of-matrices-draw-lots` uses part 1 without part 2: the sizes of three commuting rooms and of the entire hotel commute,
  and swaps of the rooms give the contradiction, so no moves have to mix. There a failure on a share below 1/6 is allowed. What stays open on both roads
  is (a), and (b) once (a) is known.
- **Rank ruler.** Part 1 uses a scalar product and part 2 uses positivity. We have no version over finite fields.
- **Doors for which the staircase alone gives nothing.** Let `K` be the group generated by the `t_i`, and `h : K -> Z` a homomorphism with `h(t_i) >= 1` for
  all `i` (for example `K` free on the `t_i`). Let `S e_j = e_(j+1)` be the cyclic shift of `C^J`, let `k = diag(2^-1, ..., 2^-J)`, and let `t_i` act as
  `r(t_i) (x) S^(h(t_i))`, where `r` is any finite-dimensional unitary representation of `K`. Then `t_i (1 (x) k) t_i* >= 2 (1 (x) k)` on all `e_j` with
  `j > h(t_i)`. So the doubling fails only on the share `h(t_i)/J`, and the relations of `K` hold exactly. A contradiction for such a `K` has to use
  more than the staircase. This does not say that a group with such doors can be imitated.
- **Amenable doors.** Let `N` be the normal subgroup generated by everything except the doors. If `N` is sofic and the quotient is amenable, the whole
  group is sofic (sofic by amenable). So then no argument can work, whether or not such an `h` exists.
