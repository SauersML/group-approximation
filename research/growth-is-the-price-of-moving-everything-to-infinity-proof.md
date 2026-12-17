---
rg: 2
id: growth-is-the-price-of-moving-everything-to-infinity-proof
kind: route
title: "Count what leaves a ball; and carry everything from net to coarser net"
target: growth-is-the-price-of-moving-everything-to-infinity
requires: []
---

The notation is that of the claim. `|γ|` is the length of `γ` with respect to `S`, `B_r` the ball and `S_r` the sphere of radius `r` in `Γ`, and `V(r) = |B_r|`.

**What we quote.** (a) *Growth.* If `V(r) <= C r^D` for some `C, D` and infinitely many `r`, then `Γ` is virtually nilpotent (M. Gromov 1981; in this form L. van den Dries and A. Wilkie 1984), and then `c r^d <= V(r) <= C r^d` for all `r >= 1`, with a whole number `d` (Y. Guivarc'h, H. Bass). So for `d = ∞` we have `V(r)/r^D -> ∞` for every `D`. (b) *Nets.* Let `Γ` act freely, and let `R >= 1`. There is a measurable set `N` in `X` such that `x` and `γx` are never both in `N` if `0 < |γ| <= R`, and such that every `x` has a `γ` with `|γ| <= R` and `γx` in `N` (A. Kechris, S. Solecki and S. Todorcevic 1999: a maximal independent set in a graph with bounded degrees).

## Part 1: the lower bound

Let `h_s` solve (1) with `f = 1`, and put `H = sum_s |h_s|`. Take the equation at the points `γx` for all `γ` in `B_r` and add:

```text
V(r) = sum_s ( sum_(γ in B_r) h_s(γx)  -  sum_(γ in s^-1 B_r) h_s(γx) ).
```

Elements that lie in both `B_r` and `s^-1 B_r` cancel. If `γ` lies in only one of them, then one of `|γ|`, `|sγ|` is at most `r` and the other is larger, and they differ by 1, so `|γ|` is `r` or `r + 1`. So for almost all `x`

```text
V(r) <= sum over γ in S_r ∪ S_(r+1) of H(γx).
```

This stays true if `H` is replaced by `min(H, V(r))`: either one of the terms is at least `V(r)`, or nothing changes. Now integrate. The measure is invariant, so

```text
V(r) <= ( |S_r| + |S_(r+1)| ) ∫ min(H, V(r)) dμ.                                  (2)
```

*The case `d < ∞`.* The numbers `|S_r| + |S_(r+1)|` for `r = R, ..., 2R - 1` have the sum at most `2 V(2R)`. So one of them is at most `2 V(2R)/R`. For this `r`, (2) gives

```text
∫ min(H, V(2R)) dμ  >=  V(R) R / (2 V(2R))  >=  c R.
```

With `V(2R) <= C R^d` this says: there is `c' > 0` such that for all large `m`

```text
∫ min(H, m) dμ  >=  c' m^(1/d).                                                   (3)
```

Suppose that `H^(1 - 1/d)` is integrable. (For `d = 1` this is the constant 1, so it is no assumption.) The functions `m^(-1/d) min(H, m)` tend to 0 at every point where `H` is finite: for `m > H` they are `m^(-1/d) H`. And they are at most `H^(1 - 1/d)`: for `H <= m` because `m^(-1/d) H <= H^(-1/d) H`, and for `H > m` because `m^(1 - 1/d) <= H^(1 - 1/d)`. (For `d = 1` they are at most 1. If `H = 0`, they are 0.) By dominated convergence their integrals tend to 0. This contradicts (3).

So `H^(1 - 1/d)` is not integrable, and for `d = 1` there is no solution. Since `H^p <= sum_s |h_s|^p` for `p <= 1`, for one `s` the function `|h_s|^(1 - 1/d)` is not integrable. On a probability space it is then not integrable for any larger power either.

*The case `d = ∞`.* Here `p = 1`. If all `h_s` were integrable, the left side of (1) would have integral 0, and the right side has integral 1.

## Part 2: the upper bound

Let the action be free, `f` integrable, and `0 < p < 1 - 1/d`. So `d >= 2`. It is enough to treat `f >= 0`; for the general case take the difference of the solutions for the positive and the negative part of `f`.

**The plan.** Choose nets `N_j` that get thinner. Carry all goods from the points of `N_j` to near points of `N_(j+1)`. The traffic gets heavier, but on fewer and fewer roads.

**The nets.** Let `N_0 = X`, and for `j >= 1` let `N_j` be a net as in (b) with `R = R_j = 2^j`. The sets `γ N_j` with `|γ| <= 2^(j-1)` are pairwise disjoint: if `γy = γ'y'` with `y, y'` in `N_j`, then `y' = γ'^-1 γ y` and `|γ'^-1 γ| <= 2^j`, so `y = y'`, and `γ = γ'` because the action is free. So

```text
μ(N_j) <= 1 / V(2^(j-1)).                                                         (4)
```

**One step.** For `x` in `N_j` let `γ_j(x)` be the first element `γ`, in a fixed list of `Γ` ordered by length, with `γx` in `N_(j+1)`. Its length is at most `2^(j+1)`. Put `m_0 = f`, and let `m_(j+1)(y)` be the sum of `m_j(x)` over all `x` in `N_j` with `γ_j(x) x = y`. Then `m_j` is zero outside `N_j`, and by invariance of the measure

```text
∫ m_j dμ = ∫ f dμ     for all j.                                                  (5)
```

In particular `m_j` is finite almost everywhere. For each element of `Γ` fix a shortest word in `S` and its inverses. Let `m_j(x)` units go from `x` to `γ_j(x) x` along the word of `γ_j(x)`; to go from `y` to `s^-1 y` means to add a negative amount to `h_s(s^-1 y)`. Adding this up over all `x` in `N_j` gives measurable functions `h_s^(j)` with

```text
sum_s ( h_s^(j) - s.h_s^(j) ) = m_j - m_(j+1).                                    (6)
```

**The price of one step.** For `p < 1` we have `(a + b)^p <= a^p + b^p`. Each `x` in `N_j` puts `m_j(x)` on at most `2^(j+1)` edges. By invariance, and by the inequality of Hölder on the set `N_j`,

```text
sum_s ∫ |h_s^(j)|^p dμ  <=  2^(j+1) ∫_(N_j) m_j^p dμ
                        <=  2^(j+1) μ(N_j)^(1-p) ( ∫ m_j dμ )^p
                        <=  2^(j+1) V(2^(j-1))^(-(1-p)) ( ∫ f dμ )^p     (j >= 1).
```

For `j = 0` the first two lines give a finite number.

**The sum.** Let `d < ∞`. Then the last line is at most a constant times `2^(j (1 - d(1-p)))`. Since `p < 1 - 1/d`, we have `d(1-p) > 1`, so the sum over `j` is finite. Let `d = ∞`. Choose `D` with `D(1-p) > 1`; then `V(r) >= r^D` for large `r`, and the sum is finite too. Again by `(a + b)^p <= a^p + b^p`, the function `sum_j |h_s^(j)|` is in `L^p`. So it is finite almost everywhere, and `h_s = sum_j h_s^(j)` converges absolutely almost everywhere and is in `L^p`.

**Nothing is left behind.** By (6), the sum of the first `j` steps satisfies (1) with `f - m_j` on the right. By (4) and `d >= 2` the sum of all `μ(N_j)` is finite. So almost every point lies in only finitely many `N_j` (Borel and Cantelli), and there `m_j = 0` for all large `j`. The series converge absolutely at almost every `x` and at all its translates. So in the limit the `h_s` solve (1) with `f` on the right.

If `f` has integer values, so have all `m_j` and all `h_s^(j)`. At almost every point the series is absolutely convergent with integer terms, so only finitely many terms are not 0, and `h_s` has integer values. The nets and the `h_s` do not depend on `p`, so one solution serves all `p < 1 - 1/d`. QED

## The two consequences

*Vector fields on `Z^2`.* Let `v` be a stationary random vector field on the edges of `Z^2` with divergence 1. Take for `X` the space of all vector fields with the law of `v`, with the shift action of `Z^2`, `S = {(1,0), (0,1)}`, and for `h_s` the value of the field on the edge from `0` to `s` (with the direction of the action chosen to fit). Then (1) holds with `f = 1`. By part 1 with `d = 2`, `|v_y|^(1/2)` has no finite mean for at least one of the two directions of edges `y`.

*Forests.* Let `X` be the space of forests as in the claim, with the invariant law, and `d >= 2`; for `d = 1` part 1 shows that there is none. If `sx` is the parent of `x`, put `h_s(x) = D(x)` for one such `s`, and `0` for all others. Here `S` is taken symmetric. Then the left side of (1) at a vertex is its own `D` minus the sum of `D` over its children, which is 1. By part 1 `D^(1 - 1/d)` has no finite mean.
