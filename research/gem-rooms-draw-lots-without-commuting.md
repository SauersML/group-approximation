---
rg: 2
id: gem-rooms-draw-lots-without-commuting
kind: claim
title: Twelve or more matrix algebras cannot each be swapped with an algebra that almost lies in all the others and misses a unitary matrix of each; the errors are averages and nothing has to commute
distinct_from:
  gem-rooms-of-matrices-draw-lots: "That is the election for four commuting matrices, read off in a common basis. Here nothing commutes, and an algebra only has to lie in another one up to a small average error."
  gem-no-staircase-for-matrices: "That ends the drift by moves that mix well. Here only swaps of order 2 are used, and nothing has to mix."
  gem-three-rooms-draw-lots: "That is the election for permutations and numbers."
---
**Status.** Proved on `gem-rooms-draw-lots-without-commuting-pf`. Another AI agent of the project redid every step by hand and found it correct, see `research-reviews/gem-rooms-draw-lots-without-commuting-pf.md`. No human expert has read it.

**Changed on 17 December.** The first version of this page asked for a rotation close to `1` in part B, and its section on the use for groups had an inclusion in the wrong direction (more programs leave fewer commuting matrices, not more). Both are repaired. Part A is unchanged.

`tau` is the average of the diagonal of a `d x d` matrix, `<u,v> = tau(u* v)`, `|v|^2 = <v,v>`. "Algebra" means a set of matrices that contains `1` and is closed under sums, products and adjoints. `E_N` is the perpendicular projection of `M_d` onto the algebra `N`.

## Main statement

There are `n` rooms. Room `k` has an algebra `N_k` in `M_d` and a unitary matrix `s_k` with `s_k^2 = 1`. Let `H_k = s_k N_k s_k`, the algebra of the hotel seen from room `k`. Suppose that for all `j != k`

1. every unitary matrix in `H_k` has distance at most `a` from `N_j`;
2. some unitary matrix `c` has distance at most `a` from `N_j`, and `|E_(H_k)(c)| <= b`.

Then `sqrt(2)/n + 3 sqrt(35a + 18b) >= 1/8`. So for `n >= 12` rooms this is impossible if `a` and `b` are small enough, *however large `d` is*.

**In words.** The hotel is strictly smaller than every other room, up to small errors, and yet every room can be exchanged with the hotel. Among many, each would be the extreme one half of the time.

## The three parts

**A. Three rooms with sizes.** Let `e_1, e_2, e_3` be positive invertible matrices, `h_k = s_k e_k s_k`, and suppose that for `j != k` there is a projection `p` with `tau(1-p) <= e` and `p (h_k - 2 e_j) p >= 0`. Then `e >= 1/24`. Any factor `R > 1` in place of 2, and any number `n >= 3` of rooms, is also enough, with a bound that depends on `R` and `n`.

**B. Many rooms with sizes.** Let `e_1, ..., e_n` be self-adjoint, `h_k = s_k e_k s_k`. For self-adjoint `x, y` let `Prob(x <= y)` be the sum of `tau(1_(x = t) 1_(y = s))` over all eigenvalues `t <= s`. If `Prob(h_k <= e_j) <= q` for all `j != k`, then
`sqrt(2)/n + sqrt(2) (6q)^(1/4) >= 1/8`.

**C. Almost inside means smaller.** For an algebra `N` let `k_N` be the sum of `b b*` over an orthonormal basis of `N`. Let `N, P` be algebras, let every unitary matrix in `N` have distance at most `a` from `P`, and let a unitary `c` have distance at most `a` from `P`, with `|E_N(c)| <= b`.
Then `Prob(k_P <= k_N) <= (35a + 18b)^2`.

B with `e_k = 1/k_(N_k)` and C with `N = H_k`, `P = N_j` give the main statement.

**The ideas.** *B:* if you are one of many, the chance that you are the highest is small. For matrices this is a telescoping sum: let `A(s)` be the average over the rooms of `1_(e_k < s)`. It climbs from `0` to `1`, and the sum of `tau((step) A(s)^2)` is at most the integral of `x^2`,
which is `1/3`, by the trace inequality of Klein. But the swap says `1/2`. *C:* a random unitary matrix of `N` lands in `P`. Where `P` is not larger than `N`, all of `P` is needed for `N`, and no room is left for `c`.

## What it is for

Let a group contain `n` rooms: subgroups `A_k` and elements `s_k` with `s_k^2 = 1`, such that `s_k A_k s_k = A` is one and the same subgroup for all `k`, and `A` contains `A_j` for all `j`. For `j != k` let some `c` commute with `A_j`, and let some `z` in `A` turn it: `z c z^-1 = w c` with `w` central of finite order, `w != 1`. In an imitation with
average errors in which `w` does not go to `1`, cut down to a piece where `w` is a number different from `1`, let `N_k` be an algebra that stands for "all matrices that almost commute with the programs `A_k`". If there are such algebras, then `H_k` stands for the same with `A`, and 1. and 2. hold. That is what `gem-rooms-of-matrices-draw-lots` lists as (b), and C is a proof of (b) that needs neither a corner nor a rotation.

**So of the open points (a), (b), (c) of `gem-no-staircase-for-matrices` only (a) is left:** the matrices that almost commute with finitely many programs are close to an honest algebra. For program groups with property (T) this is known, see `kazhdan-commutants-are-internal` and Alekseev, Liu and Thom (arXiv:2609.37761). We know no short proof for any program group.

## Attempts

- **Without an honest algebra.** The proof of C uses only: a random unitary of `N`, that `k_N` commutes with `N`, and that `E_P(xq) = E_P(x) q` for spectral projections `q` of `k_P`. For the span of the least disturbed matrices the last two fail, because this span can be dominated by matrices that live mostly in the small corner
  where the imitation is bad. We have no version for such spans.
- **Where finiteness is used.** Not in A or B: both hold in every algebra with a finite trace. In C it is used in the existence of `k_N`.
- **Two rooms are not enough.** Put points `u_1, v_1, u_2, v_2, ..., u_m, v_m` on a circle. Let `s_2` exchange `u_i` and `v_i`, and `s_1` exchange `v_i` and `u_(i+1)`. Let `e_1(u_i) = 4^i`, `e_2(v_i) = 2 * 4^i`,
  `e_2(u_i) = 4^-i`, `e_1(v_i) = 4^-i / 2`. Then `h_1 >= 2 e_2` and `h_2 >= 2 e_1` at all points except `u_1` and `v_m`, where the circle closes. So with two rooms the share of the failures can be as small as one likes.
- **Fewer than 12 rooms.** The number comes from the estimate, not from an example. We do not know whether three rooms are enough in the main statement.
- **The factor 2 in A.** An earlier version of this page said that the proof needs `R > 2(n-1)/n`. That was too careful: the review shows that every `R > 1` is enough for `n >= 3`. For `n = 2` no factor `R` is enough: take the circle above with `R^2` in place of `4` and `R` in place of `2`.
- **Rank ruler.** The proofs use positivity. We have no version over finite fields.
