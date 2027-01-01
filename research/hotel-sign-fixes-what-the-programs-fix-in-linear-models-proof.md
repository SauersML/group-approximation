---
rg: 2
id: hotel-sign-fixes-what-the-programs-fix-in-linear-models-proof
kind: route
title: "A subgroup that is conjugate into itself has the same fixed space as its conjugate, counted with errors"
target: hotel-sign-fixes-what-the-programs-fix-in-linear-models
requires: []
---

Notation of the claim. `S` is the set of the seven programs and `A` the subgroup of `G` that they generate.

## What is used about G

From the relations (`notes/short-proof/short.tex`, Lemma "Eight programs are enough", and `TenLetters.lean` of the package
`hotel-group-not-hyperlinear`) there are words `z, x, t` in the ten letters and, for each `s` in `S`, a word `q_s` in the seven programs, with, in `G`:

1. `q_s = t s t^(-1)`  (`t = p sigma`, and `q_s` is the program `s` run in one room alone);
2. `x q_s = q_s x`  (`x` is a switch in another room);
3. `z` is a word in the programs, and `z x = c x z`  (the check of that room notices the switch);
4. `c x = x c`.

## The case of exact relations

Let `rho` be a representation of `G` and `F` the fixed space of `S`. By 1, every `q_s` is a word in `S`, so it fixes `F`. So `t s t^(-1)` fixes `F`,
that is `F` lies in `rho(t) F`. The dimensions agree, so `rho(t) F = F`. So the fixed space of all `q_s` is `rho(t) F = F`. By 2, `x` maps it to itself.
Let `v` be in `F`. Then `x v` is in `F`, so `z x v = x v`, and `z v = v`. By 3, `x v = c x z v = c x v`. By 4, `x c v = x v`, so `c v = v`. []

## With errors

Each of the finitely many identities 1-4, and `s = s`, is an equality `w = w'` in `G`, so `w w'^(-1)` lies in the normal closure of `R` in the free group.
For `w` in this normal closure there is a number `N_w` with `rank(rho(w) - 1) <= N_w D` for all `K`, `V`, `rho`: this holds for `w` in `R` with
`N_w = 1`, it is clear for `w = 1`, and `rank(ab - 1) <= rank(a - 1) + rank(b - 1)`, `rank(a^(-1) - 1) = rank(a - 1)` and
`rank(b a b^(-1) - 1) = rank(a - 1)`.

So for each identity there is a subspace `E` of codimension at most `N D` on which `rho(w) rho(w')^(-1) = 1`.

- Let `F'` be the fixed space of all `rho(q_s)`. Since `q_s` is a word in `S`, `F` lies in `F'` with no error.
- Let `T = rho(t) F`, the fixed space of all `rho(t s t^(-1))`. On the intersection `E_1` of the spaces of the identities 1, a vector is fixed by all
  `rho(q_s)` exactly if it is fixed by all `rho(t s t^(-1))`, up to the choice of side of the error: put `a = rho(q_s)`, `b = rho(t s t^(-1))` and
  `E = ker(a b^(-1) - 1)`. If `u` in `E` satisfies `a u = u`, then `a b^(-1) u = u` gives `b^(-1) u = a^(-1) u = u`, so `b u = u`. So `F' n E_1`
  lies in `T`, and `dim F' <= dim T + N_1 D = dim F + N_1 D`. Hence `F` has codimension at most `N_1 D` in `F'`.
- Let `W` be the space of `v` in `F` such that, with `u = rho(x) v`: `u` lies in the kernel of `[rho(q_s), rho(x)] - 1` for all `s`; `rho(c) u`
  lies in the space of the identity 3; and `rho(x) rho(c) v` lies in the space of the identity 4. Here `[a, b] = a b a^(-1) b^(-1)`. These are finitely
  many linear conditions on `v`, each of codimension at most `N D`.
- For `v` in `W`: `rho(q_s)` fixes `v`, so `[rho(q_s), rho(x)] u = rho(q_s) u`, and the first condition says `rho(q_s) u = u`. So `u` is in `F'`.
  The `v` in `W` with `u` in `F` have codimension at most `N_1 D` in `W`, because `rho(x)` is injective and `F` has codimension at most `N_1 D` in `F'`.
- For such `v`: `z` is a word in `S`, so `rho(z)` fixes `u` and `v`. So `rho(z x) v = u`, and `rho(c x z) v = rho(c) u`. By the condition on the
  identity 3 these agree, so `rho(c) u = u`. By the condition on the identity 4, `rho(c) rho(x) v = rho(x) rho(c) v`. So `rho(x) (rho(c) v - v) = 0`,
  that is `rho(c) v = v`.

So the vectors of `F` that `rho(c)` fixes have codimension at most `C D` in `F`, where `C` is the sum of the finitely many numbers `N`. []

## Tensor powers

For `m` factors `rank(rho(r)^(tensor m) - 1) <= m rank(rho(r) - 1) n^(m-1)`. If `rho(c) = -1` and `m` is odd, then `c` acts by `-1` on `V^(tensor m)`,
and the theorem applies to `rho^(tensor m)`. []
