---
rg: 2
id: imitation-degree-detects-sofic-actions-proof
kind: route
title: Read the position of each lamp off the coordinates of the labels, and use many independent points to find every lamp
target: imitation-degree-detects-sofic-actions
requires:
  - imitation-order-carries-the-sofic-radical
  - copies-of-a-hyperbolic-group-are-logarithmically-apart
  - sofic-radical-does-not-determine-the-imitation-degree
---

Write `G = D wr_X Q`. Its elements are pairs `(f, q)` with `(f, q)(f', q') = (f . q f', q q')`, where `(q f')(x) = f'(q^(-1) x)`. The step from 2 to 3 is trivial.

## From 1 to 2

Let a finite set `F_1` in `G` and `eps > 0` be given. Let `F` in `Q` be a finite symmetric set that contains `1` and the second components of the elements of `F_1` and of `F_1 F_1`. Let `E` in `X` be a finite set that contains the supports of the first components of the elements of `F_1` and of `F_1 F_1` and their images under `F`. Take `s`, `A`, `A_0`, `B` and `pi_a` as in the definition for `F`, `E` and `eps`. We may
take `B` as a finite set of coordinates of `H`.

For `(f, q)` in `G` let `phi(f, q)` in `H wr Sym(A)` have the permutation `s(q)`. If `q` is in `F`, `f` has support in `E` and `s(q) a` is in `A_0`, its label at `a` is the element of `H` with the entry `f(x)` in the coordinate `pi_(s(q) a)(x)`, for `x` in `E`, and `1` in all others. This is well defined, as `pi_(s(q) a)` is injective. In all other cases the label is `1`.

*Defect.* Let `(f, q)` and `(f', q')` be in `F_1`, and let `a` be a point such that `a`, `b = s(q') a` and `s(q) b` are in `A_0` and `s(q) b = s(q q') a`. This holds for all but a share `4 eps` of the points. The label of `phi(f, q) phi(f', q')` at `a` is the product of the label of the first at `b` and of the second at `a`. The first has the entry `f(x)` in the coordinate `pi_(s(q) b)(x)`. The second has the entry `f'(y)` in the coordinate
`pi_b(y)`. For `y` in the support of `f'` and `x = q y` we have `pi_b(y) = pi_(s(q) b)(x)`, so this is the entry `(q f')(x)`. The product has the entry `f(x) (q f')(x)` in the coordinate `pi_(s(q q') a)(x)`. This is the label of `phi((f, q)(f', q'))` at `a`.

*Share.* Let `s' : Q -> Sym(Z)` be a sofic approximation of `Q`, and let `(f, q)` act on `A x Z` by `(a, z) -> (s(q) a, s'(q) z)` with the label of `phi(f, q)` at `a`. If `q != 1`, this moves all but a small share of the points. If `q = 1` and `f != 1`, the label at `a` is not `1` for all `a` in `A_0`. So `G <=_1 H`.

## From 3 to 1

Let `G <= H` with share `c > 0`, and let `phi_k : G -> H wr Sym(Y_k)` be models for finite sets that exhaust `G`, with defect tending to `0` and share at least `c - o(1)`. Write `s_k(e)` for the permutation part. Changing `s_k(1)` to `1` costs `o(1)`. Every homomorphism from `G` to a sofic group is trivial on each `D_x`, so `Rad(G)` contains all of them. For `i` in `Y_k` and `x` in `X` let `C_i(x)` be the finite set of coordinates in
which the label at `i` carries `D_x`, as in `sofic-radical-not-enough-proof`. The proofs of (a), (b) and (c) there hold for every group `Q` and every action on a countable set. They use only that `D_x` lies in `Rad(G)`, that `D` is finitely presented, that commuting nontrivial images of `D` in `D` do not exist, the share `c`, and the relation `q a_x q^(-1) = a_(qx)`. So for fixed `x != y` in `X` and `q` in `Q`:

- (a) `C_i(x)` and `C_i(y)` are disjoint for almost all `i`;
- (b) `C_i(x)` is not empty for a share at least `c - o(1)` of the `i`;
- (c) `C_(s_k(q) i)(q x) = C_i(x)` for almost all `i`.

Let `F` in `Q` and `E` in `X` be finite and `eps > 0`. Choose `m` with `|E| (1 - c/2)^m < eps/2`. Let `A = Y_k^m`, and let `q` act on `A` by `s(q) (i_1, ..., i_m) = (s_k(q) i_1, ..., s_k(q) i_m)`. The defect of `s` on `F` is at most `m` times the one of `s_k`, so it tends to `0` as `k` tends to infinity. For `a = (i_1, ..., i_m)` let `C_a(x)` be the set of all pairs `(l, j)` with `1 <= l <= m` and `j` in `C_(i_l)(x)`.

- By (b) and independence, `C_a(x)` is empty for a share at most `(1 - c + o(1))^m` of the `a`. So for large `k`, for all but a share `eps/2` of the `a`, `C_a(x)` is not empty for any `x` in `E`.
- By (a), for all but a share `o(1)` of the `a`, the sets `C_a(x)`, `x` in `E`, are pairwise disjoint.
- By (c), for all but a share `o(1)` of the `a`, `C_(s(q) a)(q y) = C_a(y)` for all `q` in `F` and `y` in `E`.

Let `A_0` be the set of all `a` for which these three statements hold. For large `k` it has more than `(1 - eps)|A|` elements. Fix a total order on the countable set of all pairs `(l, j)` in which every nonempty set has a least element, and let `pi_a(x)` be the least element of `C_a(x)`, for `a` in `A_0` and `x` in `E`. The map `pi_a` is injective on `E`, since the sets are disjoint. Its values lie in a finite set `B`. If `q` is in `F`, `a` and `s(q) a` are in
`A_0`, and `x` and `y = q^(-1) x` are in `E`, then `C_(s(q) a)(x) = C_a(y)`, so `pi_(s(q) a)(x) = pi_a(q^(-1) x)`. So the action is sofic. QED
