---
rg: 2
id: some-group-has-contradictory-eigenvalue-lists
kind: claim
title: "In some group the relations, taken one at a time, allow no consistent lists of eigenvalues"
refuted_by:
  - eigenvalue-lists-never-obstruct-mf
---

**REFUTED** by `eigenvalue-lists-never-obstruct-mf`.

**Statement.** There are a group `G`, a finite subset `F`, a finite set `R` of relations `g_1 g_2 ... g_k = 1` that hold in `G` with all `g_i` in `F`, and `e > 0`, such that for no `n` one can give each `g` in `F` a list `L(g)` of `n` complex numbers of absolute value 1 with all of these properties:

- conjugate elements have the same list, and for `g` other than 1 the list contains a number at distance at least `sqrt 3` from 1;
- if `g` and `g^j` are in `F`, the `j`-th powers of `L(g)` can be matched with `L(g^j)` so that partners are at distance at most `e`;
- for each relation in `R` there are unitary matrices `U_1, ..., U_k` with the lists `L(g_1), ..., L(g_k)` and `||U_1 ... U_k - 1|| <= e`.

**Why it was wanted.** A proof that a group is not MF by a chain of inequalities between the eigenvalues of the factors of single relations needs it: see `non-mf-via-the-ordering-of-eigenvalues`.
