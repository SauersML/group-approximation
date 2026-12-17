---
rg: 2
id: ghosts-bound-the-rokhlin-supremum-proof
kind: route
title: Beside the absorbed action and independent labels, store the letters of disjoint windows together, which costs less than h per site
target: ghosts-bound-the-rokhlin-supremum
requires:
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - bernoulli-entropy-or-paradox
---
`R` is Rokhlin entropy, `H` Shannon entropy. `R(W | F)` for a factor `F` of `W` is the infimum of `H(b | F)` over the partitions `b` that generate `W` together with `F`.

**Proof of the theorem.** Suppose that `h <= s(G)`. Let `B_h = A^G` with `H(A) = h`, and let `z(g)`, `g` in `G`, be the letters of the right side of `X x B_h = B_h`. So `z` is a function of the point of `X x B_h` and determines it. The `z(g)` are independent with entropy `h`. Let `U = (U(g))` be independent labels,
uniform in `[0,1]`, independent of `X x B_h`.

*The true price.* `X` is a factor of `X x B_h = B_h`. So `X x [0,1]^G` is a factor of a Bernoulli shift, so it is weakly contained in every free action (Abert and Weiss). `B_h` is free. By Seward (arXiv:1602.06680, Theorem 1.2) and his formula

    R(X x B_h x [0,1]^G | X x [0,1]^G) = R(B_h) = min(h, s(G)) = h.                                    (1)

*A window that depends on `X`.* If `z` on `K` were independent of `X` for every finite `K` in `G`, then `z` would be independent of `X`. But `X` is a function of `z`, so `X` would be a point. So there is a finite `K` such that `z` on `K` is not independent of `X`. We may enlarge it, so let `1` be in `K`. Then
`H(z on K | X) < |K| h`. The process is stationary, so the same holds with the same value for each `gK`.

*A cheaper code.* Call `g` *chosen* if `U(g) < U(g')` for all `g' != g` such that `gK` and `g'K` meet. There are finitely many such `g'`, so `g` is chosen with a probability `v > 0`. The sets `gK` with `g` chosen are disjoint. So a site lies in their union with probability `v |K|`. Let `b(g)` be
- the word of `z` on `gK`, if `g` is chosen;
- a blank, if `g` is not chosen and lies in `g'K` for a chosen `g'`;
- `z(g)`, in all other cases.

From `U` and `b` one reads `z`, and so the point of `X x B_h`. So `b` generates together with `X x [0,1]^G`. Which case holds is a function of `U`, and `U` is independent of `(X, z)`. Hence

    H(b(1) | X, U) <= v H(z on K | X) + (1 - v |K|) h < v |K| h + (1 - v |K|) h = h.

This contradicts (1). []

**The consequences.** The first and the second need no more proof; for `ST = 1 != TS` the absorption `X x B_h = B_h` with `h = n log|F|` is in `stable-finiteness-failure-is-algebraic-bernoulli-absorption`. For the third let `B_h = B_h' x Z` with `h < h'`, and `a = h' - h`. Then `B_h = B_h x (B_a x Z)`, so `B_h` absorbs `B_a x Z`, which is not a point. So `s(G) < h`. []
