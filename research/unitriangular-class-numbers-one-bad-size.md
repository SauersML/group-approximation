---
rg: 2
id: unitriangular-class-numbers-one-bad-size
kind: claim
title: If the number of conjugacy classes of U_N(q) is not a polynomial in q for one size N, then it is a polynomial for at most N(N-1) sizes (after Nilradical)
distinct_from:
  nilradical-higman-unitriangular: that records their whole paper, with a better bound and with the failure at n = 40, which we have not checked; this is the elementary part, with a complete proof here.
---
Let `U_n(q)` be the group of upper triangular `n × n` matrices over the field with `q` elements with ones on the diagonal, and `k_n(q)` its number of conjugacy classes (`k_0(q) = 1`). Call `n` a *polynomial size* if there is a polynomial `P` with rational coefficients such that `k_n(q) = P(q)` for every prime power `q`. Higman asked in 1960 whether every `n` is a polynomial size.

**1. All or few.** If `N` is not a polynomial size, then there are at most `N(N-1)` polynomial sizes. So either every size is polynomial or only finitely many are.

**2. A test with two fields.** Let `n ≥ 0`. The number `L_n(q) = (q^{n(n-1)/2} k_n(q) - 1)/(q^2 - 1)` is an integer. If `n` is a polynomial size, then `L_n(4) ≡ L_n(9) (mod 5)`.

**Whose result.** Both are due to Nilradical (*Growth and polynomiality of unitriangular class numbers*, research draft, 15 December 2026, Theorems 2 and 12; see `nilradical-higman-unitriangular`). There point 1 is proved with the number `2(⌊N^2/12⌋ + N)`, which is better for `N ≥ 4`, by means of a sharp growth estimate, and point 2 for rational functions. Here the trivial bound `k_n(q) ≤ |U_n(q)|` is used, so that the proof is complete on one page. The proof in `unitriangular-class-numbers-one-bad-size-proof` follows theirs, in our own words.

**What it gives.** They report `L_40(4) ≡ 0` and `L_40(9) ≡ 3 (mod 5)`. Given these two residues, points 1 and 2 show that Higman's question has the answer no, and that at most 1560 sizes are polynomial (346 in their paper). The two residues come from a long calculation that we have not checked.
