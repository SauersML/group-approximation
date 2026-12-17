---
rg: 2
id: gem-one-parent-or-no-labels-is-not-enough
kind: claim
title: In the fair comparison of matrix lists the second parent, a switch and the generations cannot be dropped
distinct_from:
  gem-each-matrix-family-has-a-later-quieter-child: "That page is the positive step with two parents, generations and four patterns. This page shows what fails if the second parent, the switches or the generations are dropped."
---

This is a statement about the METHOD, not about groups. Words as in `gem-each-matrix-family-has-a-later-quieter-child`. `d = 2^m`, and a *Pauli list* is a list of multiples
of Pauli matrices (the `4^m` products of the usual ones; they are orthonormal unitaries, self-adjoint up to a factor).

**1. One parent is not enough.** For every `e > 0` and all large `d` there is a family `X` with the following property. Let `X1` be any full list whose members are
one generation later than the members of `X`, with the same weights (for example all `v x_I/2` with four patterns). Let `k(j,j')` be any rule with values in `[-1,1]` that is
fair, `k(j',j) = -k(j,j')`. Then for every unitary `sigma`
`sum_{u in X1, v in X} k(j(u),j(v)) |(sigma u) v|^2 <= 4e`.

**2. Without generations no fair rule works.** Let `F(X,Z)` be real, bilinear in the quadratic forms `r -> sum_{u in X} |<u,r>|^2` of the two lists, antisymmetric, and
`|F| <= 1` on full lists of `d x d` matrices. Suppose `F(X,X1) >= c` whenever `X` is a full symmetric list, `x_1, x_2, w_1, w_2` are Pauli matrices such that `w_a` commutes with
`X` and with `x_b` for `b != a`, and anticommutes with `x_a`, and `X1` consists of all `v1 v2 x_I/sqrt 8` and their adjoints. Then `c <= 1/N` for every `N < 4^(m-2)`.

**3. How many patterns two parents need.** Let `B >= 1`, `b > 1` and `0 <= h < 1`. Call a list `b`-fine if `sum_u b^j(u) |<u,r>|^2 <= B |r|^2` for all `r`. Suppose that for every full symmetric
`b`-fine `Y` the list of all `v1 v2 x_I/sqrt q` with `q` patterns `I` and generation `1 + max(j(v1), j(v2))`, multiplied by `sqrt(1-h)`, is `b`-fine again. Then `q >= 2b(1-h)`. So
- with generations counted in powers of 2 and a small filler `h` four patterns are needed (`q = 2` and `q = 3` are too few for `h < 1/4`);
- with two patterns, that is with one switch, `b <= 1/(1-h)` is forced.

**4. Without any switch nothing can work.** If the only pattern is `1`, then the list `(1)` has the same form as its child in every dimension, and no move changes it.

**Correction.** An earlier version of this page said in its title that four patterns are needed. That is true only if fineness is counted in powers of 2. `gem-one-switch-heights-read-off-afterwards`
shows that one switch is enough: there `b = 1/(1-h)`, the two patterns pay for the two parents, and the filler alone makes each generation lighter than the one before. By part 4
one switch is the least possible number.

Status: proofs below, not yet read by anybody else. So this page has no route.

## Proofs
**1.** Take disjoint sets `F_0, F_1, ..., F_J` of Pauli matrices with `|F_j| = 2^j`. Let `p_j = e(1-e)^j` for `j < J` and `p_J = (1-e)^J`. Let `X` consist of the
matrices `sqrt(p_j/2^j) P`, `P` in `F_j`, with generation `j`. It is full and symmetric (up to signs, which do not change the forms), and `sum 2^j(u) |<u,r>|^2 <= |r|^2`.
Each `v` in `X` is a multiple of a unitary, so `|(sigma u) v|^2 = |u|^2 |v|^2` for every matrix `u`: the generations of `u` and `v` are independent. Those of `v` have the law `p`, those of `u` the law
`p` shifted by one. The two laws differ in total variation by at most `e + p_J <= 2e`, if `J` is large. With `p` in both places the sum is `0`, as the rule is fair. Changing one law by `2e` in total variation changes the sum by at most `4e`.

**2.** The Clifford group is the finite group of unitaries that permute the Pauli matrices up to factors. Conjugation by `g` in it turns `X`, its switches and its child
`X1` into a list, its switches and its child. So we may replace `F` by its average over this group. For Pauli matrices `P, Q` let `k(P,Q)` be the value of `F` on the
forms of the lists `(P)` and `(Q)`. If `P` and `Q` are different and both different from `1`, some `g` exchanges them up to factors: the group acts on the
Pauli matrices as the symplectic group on the vectors of `F_2^(2m)`, and by Witt's theorem two different nonzero vectors can be exchanged. So `k(P,Q) = k(Q,P) = -k(P,Q) = 0`. The
only values left are `k(1,Q) = -k(Q,1)`, the same number for all `Q != 1`, of size at most 1. Hence `F(X,X1)` is this number times (weight of `1` in `X` minus weight of `1` in `X1`), for
Pauli lists. Let `X` consist of `P/sqrt N` for `N` different Pauli matrices `P != 1` that commute with `w_1, w_2`; there are `4^(m-1) - 1` such matrices, so `N < 4^(m-2)` is possible. Then
`1` has weight `0` in `X`. A product `v1 v2 x_I` is a multiple of `1` only for `I` empty and `v2` the same matrix as `v1`, so `1` has weight `1/(4N)` in `X1`. So `c <= 1/(4N)`.

**3.** Let `0 < a < 1`. For large `J` there is a whole number `N` such that `a' = NB/b^J` is as near to `a` as we like. Let `Y` consist of `sqrt(1-a') 1` with generation 0 and
`sqrt(a'/N) P` with generation `J`, for `N` different Pauli matrices `P != 1` (in large enough dimension). It is `b`-fine: for `r = 1` the sum is `1-a' <= B`, for `r = P` it is `b^J a'/N = B`. In the direction
`r = P x_I` the products `1 P x_I` and `P 1 x_I` give at least `(1-h) 2 b^(J+1) (1-a') a'/(N q) = 2b(1-h)(1-a') B/q`. This must be at most `B`, and `a` may be as small as we like. So `q >= 2b(1-h)`. As `b > 1`,
`q = 2` gives `b <= 1/(1-h)`.

**4.** The averages `L_i` and all moves leave the matrix `1` where it is, and `1 1 = 1`. So all lists `C_i` and `V` have the form of `(1)`, `D = 1`, `y = sqrt h`, and the child
has the form of `(1)`. QED

## What this means for a shorter proof
- As long as lists are compared by a fair rule that is bilinear in their forms, the step "each family has a child that wins" needs a second parent, a switch, and generations. The
  generations need not be part of the lists: in `gem-one-switch-heights-read-off-afterwards` they are read off from the fixed point. This does not contradict part 2, where the rule may
  look only at the forms of the two lists, and not at the family tree.
- The numbers 6, 16 and 3 + 3 of the short paper were not needed: 2 parents and 2 patterns do it, and neither number can be made smaller.

## Attempts
- **One parent and very many switches** (generation `+ a` for one parent, `2^a` patterns). Part 1 with `4ae` in place of `4e`: still no uniform gain.
- **Three patterns** (a switch with three positions) with generations counted in powers of `3/2`: allowed by the count in part 3, since `2 . 3/2 = 3`. Overtaken by one ordinary switch. It needs a central element of order 3
  and gives up `x = x*`. Not simpler.
- **A single number in place of the draw** (entropy, dimension, a bounded average): it would have to grow by a fixed amount for each child, for ever, in large Pauli matrices. Impossible if it is bounded
  independently of `d`.
