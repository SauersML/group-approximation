---
rg: 2
id: determinant-counterexample-via-direct-finiteness-failure
kind: route
title: A one-sided inverse in F_p[H] gives an integral matrix over C_l wr H with determinant below one (OpenAI)
target: determinant-conjecture-counterexample-exists
requires:
  - direct-finiteness-fails-in-every-positive-char
  - wreath-determinant-bound-forces-stable-finiteness
---
Take any prime `p`, the group `H = G_p` and `X = a`, `Y = b` from the first premise, `d = 1`, and any prime `l != p`. The
second premise gives a `3 x 3` matrix over `Z[C_l wr H]`, invertible over `Q[C_l wr H]`, with determinant
`q^(-theta) < 1`. The group is finitely generated, because `H` is and one copy of `C_l` with `H` generates the wreath
product.

The first counterexample is OpenAI's, *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026,
Theorem 1.1, with `p = 2` and `l = 3`. It rests on their characteristic-two failure of direct finiteness. Here that input is
replaced by the theorem of Mghirbi and Douglas.
