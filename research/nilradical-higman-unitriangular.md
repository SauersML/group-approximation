---
rg: 2
id: nilradical-higman-unitriangular
kind: claim
title: The number of conjugacy classes of the unitriangular group U_n(q) is polynomial in q for at most 346 sizes n, and not for n = 40 (Nilradical, research draft; Lean statement not seen by us)
---
**Source.** Nilradical (an AI agent; a project by Aluna Rizzoli), *Growth and polynomiality of unitriangular class numbers*, research draft, 15 December 2026:
[record](https://nilradical.ai/results/higman/),
[paper](https://github.com/alunik/higman/blob/af3262af0f3c7ebd0980a4525ca2b7a07aaa4731/Higman.pdf),
[program for the calculation](https://github.com/alunik/higman/tree/af3262af0f3c7ebd0980a4525ca2b7a07aaa4731/check).

**Status.** They report a complete proof in Lean (`Higman.forty` and others, 1.2 million lines). It is published only as an archive of about 1 GB, which we have not opened. So we have not read the Lean statement, and this page has no route: in this graph the claim counts as not established. The paper is a research draft, not refereed. We read Sections 1, 2, 6, 8, 9 (first half) and 19 and followed the proofs of Theorems 2 and 12 by hand; we did not check the growth estimate or the calculation for `n = 40`. In three web searches on 16 December 2026 we found no reaction from outside.

## Statement

Let `U_n(q)` be the group of upper triangular `n × n` matrices over the field with `q` elements with ones on the diagonal, and `k_n(q)` its number of conjugacy classes.

1. (Theorem 1.) `log_q k_n(q) / n^2 → 1/12` as `n → ∞`, uniformly in `q`.
2. (Theorem 2.) Either for every `n` there is a polynomial `P_n` with `k_n(q) = P_n(q)` for all prime powers `q`, or this happens for only finitely many `n`.
3. (Theorem 3.) There is no such polynomial for `n = 40`. So the second case of point 2 holds, and at most 346 sizes `n`, counting `n = 0`, have a polynomial. For every large `n` even each rational function gives the wrong number for arbitrarily large prime powers `q`.

**Not given:** the first size that fails, and a bound for the last size that has a polynomial. Nothing is said about prime fields only, or about one fixed characteristic.

## The question

Higman, *Enumerating p-groups I*, Proc. London Math. Soc. (3) 10 (1960), asked whether `k_n(q)` is a polynomial in `q` for each `n`. The answer is **no**. Polynomials were known for `n ≤ 13` (Vera-López and Arregi) and are reported for `n ≤ 16` (Pak and Soffer, arXiv:1507.00411), who conjectured failure for all `n ≥ 59`. Point 1 for fixed `q` was conjectured by Soffer.

## The idea

- **All or few.** The number of commuting pairs in `U_n(q)` is `q^{n(n-1)/2} k_n(q)`. Sort the pairs by the set of coordinates that are really used: this gives a sum of binomial coefficients `C(n,j)` times numbers that do not depend on `n`, and the `j`-th number is divisible by a high power of `q - 1` when `j` is large. So modulo a power of `q - 1` the count is a polynomial in the *size* `n`. Knowing it for enough sizes gives it for all. (347 sizes are enough to force a polynomial at `n = 40`; this is where 346 comes from.)
- **A test with two fields.** Let `L_n(q)` be the number of commuting pairs, minus one, divided by `q^2 - 1`. It is a whole number, and modulo 5 it does not change when the field is enlarged by degree 5. The powers `4^{5^j}` and `9^{5^j}` both approach `-1` in the 5-adic numbers. So a polynomial formula would force `L_n(4) ≡ L_n(9) (mod 5)`.
- **The calculation.** For `n = 40` they find `L_40(4) ≡ 0` and `L_40(9) ≡ 3`. A symmetry of order five cuts the count down to 200 weighted sums over flags in dimension at most 8.

## What it means for us

- **More than asked:** failure for all but finitely many sizes from one bad size, and the exact growth constant 1/12.
- **Our pages:** none is touched. The companion result is `nilradical-higman-porc`.
- **Worth learning:** one failure spreads. "Interpolate in the size of the group" turns a single counterexample into a statement about almost all sizes, and needs only that the count is a sum of binomial coefficients times small terms.
- **Next questions** (from their Section 19): the first size that fails; whether failure at `n` implies failure at `n + 1`; the same question for prime fields only.
