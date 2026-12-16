---
rg: 2
id: direct-finiteness-fails-in-every-positive-char
kind: claim
title: For every prime p some torsion-free hyperbolic group G has a, b in F_p[G] with ab = 1 and ba != 1 (Mghirbi–Douglas; for p = 2 the group and a, b are OpenAI's)
distinct_from:
  kaplansky-direct-stable-finiteness-one-universal-group: that reduces direct and stable finiteness over all groups to one tester group; this says that they fail.
  stable-finiteness-failure-refutes-surjunctivity: that turns a one-sided inverse over a finite field into a strict automaton; this supplies the one-sided inverse.
  direct-finiteness-not-inherited-by-quotients: that is about quotients of rings; this is about group algebras.
  leavitt-unit-group-algebra-not-directly-finite: that asks for a failure on the binary Leavitt unit group; the groups here are given by random graphs, and nothing is said about that group.
artifacts:
  - https://arxiv.org/abs/2611.04599
---
**ESTABLISHED (literature import)** by `direct-finiteness-fails-in-every-positive-char-citation`.
The theorem is due to N. Mghirbi and S. Douglas, building on OpenAI.

**Statement.** For every prime `p` there are

- a finitely presented, torsion-free, word-hyperbolic group `G_p` with a finite two-dimensional classifying space, and
- elements `a, b` of `F_p[G_p]` with `ab = 1` and `ba != 1`.

Consequently, for every field `K` of characteristic `p`, the group algebra `K[G_p]`

1. is not directly finite,
2. contains an idempotent other than `0` and `1`, namely `e = ba`,
3. contains zero divisors, `e(1 - e) = 0`,
4. contains a unit of order `p` that is not of the form `lambda g`, namely `1 + b(1 - e)`.

**Why 1–4 follow.** `K[G]` contains `F_p[G]` as a unital subring. `e^2 = b(ab)a = e`. If `e = 0` then
`1 = (ab)(ab) = a(ba)b = 0`. For `n = b(1 - e)`: `(1 - e)b = b - b(ab) = 0`, so `n^2 = 0`, and `an = 1 - e != 0`.
So `1 + n` is a unit with inverse `1 - n`, and `(1 + n)^k = 1 + kn`. If `1 + n = lambda g`, then `g != 1`, since a scalar
of square zero is `0`. Then `1, g, g^2` are distinct because `G` is torsion-free, and
`n^2 = lambda^2 g^2 - 2 lambda g + 1` has coefficient `1` at the identity, against `n^2 = 0`.

**Not sofic, not surjunctive.** By Elek and Szabó (J. Algebra 280, 2004), group algebras of sofic groups are directly finite,
and a surjunctive group has directly finite group algebras over finite fields. So `G_p` is neither.

**What this does not say.**

- Nothing in characteristic zero, where every group algebra is directly finite (Kaplansky).
- `G_p` depends on `p`.
- It says nothing about hyperlinearity.
- It does not name a familiar group. The groups come from random labelled graphs.
