---
rg: 2
id: tester-host-has-zero-rokhlin-entropy-proof
kind: route
title: A strict automaton makes the Rokhlin supremum finite, and unbounded finite subgroups then make it zero
target: tester-host-has-zero-rokhlin-entropy
requires:
  - direct-finiteness-fails-in-every-positive-char
  - stable-finiteness-failure-refutes-surjunctivity
  - one-host-fails-surjunctivity-at-every-alphabet-size
  - strict-automaton-bounds-rokhlin-supremum
  - rokhlin-supremum-dichotomy-with-centralized-self-copies
  - tester-host-pos-iff-maximal-bernoulli-rokhlin-entropy
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
---
1. By the first two premises `G_p` carries an injective, non-surjective automaton on `p` symbols. `G_p` is countable, and it is
   infinite, since it is torsion-free and not trivial (`F_p[1]` is commutative). By `strict-automaton-bounds-rokhlin-supremum`,
   `h_sup(G_p) < infinity`.
2. Let `Gamma = G_p x (C_2 wr Z)`. The first factor is infinite with finite supremum. The second factor commutes with it, meets
   it trivially, and contains `C_2^n` for every `n`. By the theorem in `rokhlin-supremum-dichotomy-with-centralized-self-copies`
   (Seward, arXiv:1501.03367, for direct products), `h_sup(Gamma) = 0`.
3. `U` is not surjunctive, by `one-host-fails-surjunctivity-at-every-alphabet-size`. So `h_sup(U) < infinity`, as in 1. By
   `tester-host-pos-iff-maximal-bernoulli-rokhlin-entropy`, `h_sup(U)` is `0` or infinite, and the existence of a free ergodic
   action of positive Rokhlin entropy is equivalent to `h_sup(U) = infinity`. So `h_sup(U) = 0` and there is no such action.
   Seward's formulas (items 1 and 2 of the last premise) then give Rokhlin entropy `min(H, 0) = 0` for a base of finite entropy
   `H`, and `0` for a base of infinite entropy.
