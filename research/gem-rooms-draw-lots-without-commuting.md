---
rg: 2
id: gem-rooms-draw-lots-without-commuting
kind: claim
title: Rooms can draw lots for matrices that do not commute; with three rooms a small corner may fail, and with twelve or more rooms every comparison may also be rotated a little
distinct_from:
  gem-rooms-of-matrices-draw-lots: "That is the election for four commuting matrices, read off in a common basis. Here nothing commutes, and the comparisons may hold only after a small rotation and outside a small corner."
  gem-no-staircase-for-matrices: "That ends the drift by moves that mix well. Here only swaps of order 2 are used, and nothing has to mix."
  gem-three-rooms-draw-lots: "That is the election for permutations and numbers."
---
**Status.** A written proof exists; nobody but its author has read it: `research/artifacts/drafts-1217/gem-rooms-draw-lots-without-commuting-draft.md`.

`tau` is the average of the diagonal of a `d x d` matrix, `|v|^2 = tau(v* v)`. For a self-adjoint matrix `e` and a number `s`, `1_(e<s)` is the projection to the
eigenvectors with eigenvalue below `s`.

**Setting.** There are `n` rooms. Room `k` has a size, a self-adjoint matrix `e_k`, and a swap, a unitary matrix `s_k` with `s_k^2 = 1`. The size of the hotel seen
from room `k` is `h_k = s_k e_k s_k`. So a swap exchanges a room with the hotel. A room cannot be larger than the hotel more often than smaller.

## Statement

**A. Three rooms.** Let `n = 3`, let the `e_k` be positive and invertible, and suppose that for `j != k` there is a projection `p` with `tau(1-p) <= e` and
`p (h_k - 2 e_j) p >= 0`. Then `e >= 1/24`.

**B. Many rooms.** Suppose that for `j != k` there are a unitary matrix `w` with `|w - 1| <= a` and a projection `r` that commutes with `h_k`, with `tau(r) <= e`, such that

    (1 - r) 1_(h_k <= s) (1 - w 1_(e_j < s) w*) = 0      for all real s.

(Without `r` and `w` this says that `h_k` is larger than `e_j` in the order of spectral projections.) Then

    sqrt(2)/n + sqrt(2e) + 3a + 2 sqrt(a)  >=  1/8.

So for `n >= 12` rooms this is impossible if `a` and `e` are small enough, however large `d` and the sizes are.

**The idea of B in words.** If you are one of many, the chance that you are the highest is small. For matrices this is a telescoping sum: let `A(s)` be the average
over the rooms of `1_(e_k < s)`. It climbs from `0` to `1`, and the sum over all steps of `tau((step) A(s)^2)` is at most the integral of `x^2` from `0` to `1`, by
the trace inequality of Klein for convex functions. So a room is above the others with probability about `1/3` at most. But the swap says `1/2`.

## What it is for

For a *-algebra `N` in `M_d` with `1` let `k_N` be the size from part 1 of `gem-no-staircase-for-matrices`. Let `N_k` be an algebra for room `k` (what commutes with
the programs `A_k`), and `s_k N_k s_k` the algebra for the hotel seen from room `k`. Let `j != k`.

- If `N_j` and a unitary matrix perpendicular to `N_j` lie in `s_k N_k s_k`, then `2 k_(N_j) <= h_k`, and A applies. No reason is needed why the sizes of different rooms should commute.
- If `w N_j w*` and a unitary matrix perpendicular to it lie in `P = s_k N_k s_k`, then `h_k = k_P` is central in `P` and commutes with `w e_j w*`, and `h_k >= 2 w e_j w*`. For
  commuting positive matrices this gives `1_(h_k <= s) <= w 1_(e_j < s) w*` for all `s`, the assumption of B with `r = 0`.

`gem-rooms-of-matrices-draw-lots` lists as open (a): the matrices that almost commute with finitely many programs are close to an honest algebra, and (b): an algebra
that almost lies in another one does so outside a small corner. **B replaces (b) by something weaker:** the algebra may first be rotated by a unitary matrix that is close to `1` on average. The assumption
`|w - 1| <= a` does not give an inequality outside a corner of small rank, and B does not need one.

## Attempts

- **What is still missing for a group.** (a), as above. And one sentence between (a) and B: if every unitary matrix of an algebra `N` is within `a` of the algebra `P` in the average norm, then
  a rotation `w` close to `1` carries `N`, cut down to a large corner, into `P`. Statements of this kind go back to Christensen (Subalgebras of a finite algebra, 1979). Neither the reduction to the exact form
  of B nor the case of a corner that does not lie in `P` has been written out here.
- **Where finiteness is used.** Not in A or B: both hold in every algebra with a finite trace. It is used in the existence of `k_N`.
- **Two rooms are not enough.** Put points `u_1, v_1, u_2, v_2, ..., u_m, v_m` on a circle. Let `s_2` exchange `u_i` and `v_i`, and `s_1` exchange `v_i` and `u_(i+1)`. Let `e_1(u_i) = 4^i`, `e_2(v_i) = 2 * 4^i`,
  `e_2(u_i) = 4^-i`, `e_1(v_i) = 4^-i / 2`. Then `h_1 >= 2 e_2` and `h_2 >= 2 e_1` at all points except `u_1` and `v_m`, where the circle closes. So with two rooms the share of the failures can be as small as one likes.
- **The factor 2 in A.** The same proof works for a factor `R > 4/3`. For `n` rooms and factor `R` it needs `R > 2(n-1)/n`.
- **Rank ruler.** Both proofs use positivity. We have no version over finite fields.
