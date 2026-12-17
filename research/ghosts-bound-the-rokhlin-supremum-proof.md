---
rg: 2
id: ghosts-bound-the-rokhlin-supremum-proof
kind: route
title: Beside the absorbed factor and a cheap coin, the die partition can be coded with less than its entropy
target: ghosts-bound-the-rokhlin-supremum
requires:
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - seward-rokhlin-entropy-subadditivity
  - bernoulli-entropy-or-paradox
---
`R(X)` is Rokhlin entropy and `R(X | F)` its relative form: the infimum of `H(b | F)` over the countable partitions `b` that generate `X` together with the factor `F`. For finite `h`, `R(B_h) = min(h, s(G))`.

Suppose `s(G) > h + t`. Choose `c > 0` with `h + t + c <= s(G)`.

**A lower bound.** `B_(h+t+c) = B_h x X x Y x B_c`, where `X x Y = B_t`. By subadditivity over the factor `X x Y x B_c = B_(t+c)`,

    h + t + c = R(B_h x X x Y x B_c) <= R(X x Y x B_c) + R(B_h x X x B_c | X x B_c) = t + c + R(B_h x X x B_c | X x B_c).

Under `B_h x X = B_h` the factor `X` on the left becomes a factor `D` of `B_h`, not a point. Put `D' = D x B_c`, a factor of `B_h x B_c`. So

    (1)   R(B_h x B_c | D') >= h.

`G` acts freely on `D'`, because it does on `B_c`.

**A cheaper code** (Seward's argument, https://arxiv.org/abs/1501.03367, Theorem 3.3 and Corollary 3.4). Let `a` be the partition of `B_h` by the symbol at the identity; `H(a) = h`, and `a` with its translates generates `B_h`. `B_c` is independent of `B_h`, so conditioning on `D'` is the same as conditioning on `D` for sets in `B_h`.

- If `a` is not independent of `D`, then `H(a | D') = H(a | D) < h`, and `a` generates together with `D'`. This contradicts (1).
- So `a` and all its translates are independent of `D`. For finite `F` in `G` let `a^F` be the join of the translates of `a` that records the symbols at the places of `F`. Some finite `F`, which we may take to be symmetric and to contain the identity, has `a^F` not
  independent of `D`, because the `a^F` generate `B_h` and `D` is not a point. Put `d(x) = |F| h - H(a^F | D)(x)`, where `H(. | D)(x)` is the entropy of the conditional law at `x`. Then `d >= 0`, and `d > 0` on a set of positive measure.
- As `G` acts freely on `D'`, there is a `D'`-measurable set `M` of positive measure on which `d > 0` and such that the translates `fM`, `f` in `F`, are disjoint. Let `b` be the partition that records at a point of `M` the whole pattern `a^F`, records nothing at the
  other points of the union of the `fM`, and records `a` elsewhere. The set `M` is known to `D'`, so `b` and `D'` together recover `a`, and hence generate. And

      H(b | D') = h (1 - |F| measure(M)) + integral over M of (|F| h - d) = h - integral over M of d < h.

  This contradicts (1).

So `s(G) <= h + t`. With `Y = B_h` we have `X x Y = B_h`, that is `t = h`.

**Consequences.** A ghost is an action `X` as in the theorem, so an infinite `s(G)` excludes ghosts. If `B_h = B_h' x Z` with `h < h'`, then `B_(h'-h) x Z` is a ghost, absorbed by `B_h`. So `s(G) <= 2h` for every height `h` of a paradox, and if there is no
ghost there is no paradox, so an additive entropy exists. For sofic groups `R(B_h) = h` for all finite `h`, so `s(G)` is infinite. If `ST = 1 != TS` in `M_n(F[G])`, then `x -> (Sx, qx)` with `q = 1 - TS` shows that `B_h` absorbs `q(F^G)^n` for `h = n log|F|`. []
