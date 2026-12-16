---
rg: 2
id: simple-groups-maximal-index-density-proof
kind: route
title: Published bounds on maximal subgroups for large groups, exact inclusion-exclusion from tables for small ones
target: simple-groups-maximal-index-density
requires: []
artifacts: [research/artifacts/op-rings/simple_density_check.py]
---
Every index of a proper subgroup is a multiple of the index of a maximal subgroup. So `δ(S)` is the density of the multiples of the maximal indices, and `δ(S) <= E(S)`, the sum of `1/m` over the distinct indices `m` of maximal subgroups of `S`. Write `m_1` for the smallest of them, and `[GM]` for Garonzi–Margolis, https://arxiv.org/abs/2509.25118v2. All arithmetic below is done by `research/artifacts/op-rings/simple_density_check.py` (standard library only; sections 1, 2 and the finite sums in rational numbers); its section numbers are given in brackets.

**Bounds for `Π`** (Rosser and Schoenfeld, Illinois J. Math. 6 (1962), 64–94). For `x > 1`, `∏_{p<=x} p/(p-1) < e^γ ln x (1 + 1/ln² x)`. For `n >= 3`, `Π(n) = n/φ(n) < e^γ L + 2.50637/L` with `L = ln ln n` (Theorem 15 has the constant `5/2` with one exceptional `n`, for which `2.50637` is right). As a function of `L >= 1` the right side `R(L)` has `d ln R/dL <= 1/L`, and it is increasing for `L >= 1.2`.

**Alternating groups.** `A_6` has maximal indices `6, 10, 15`: density `4/15`, `Π = 15/4`, product `1`. For `7 <= n <= 12` the lists are in the program [2]; the products are `7/8, 15/16, 53/96, 37/72, 253/576, 823/1800`. For `13 <= n <= 19` [3] a maximal subgroup of `A_n` is intransitive, of index `C(n,k)` with `1 <= k < n/2`; or transitive and imprimitive, of index `n!/(a!^b b!)` with `ab = n`, `a, b > 1`; or primitive. There are at most 22 primitive groups of degree `n` in this range, and those not containing `A_n` have order at most `322560 = |AGL_4(2)|` (Dixon and Mortimer, *Permutation Groups*, Appendix B). The sum of all these reciprocals times `Π(n!)` is at most `0.513`. For `n >= 20`, inequality (7) of [GM] gives `E(A_n) <= 1/n + 10/n²`, and `Π(n!)(1/n + 10/n²) <= e^γ(ln n + 1/ln n)(1/n + 10/n²)`, which is decreasing and at most `0.445` at `n = 20`. The primes dividing `|Aut A_n|` are those dividing `|A_n|`.

**Sporadic groups and the Tits group** [2]. For the five Mathieu groups the full lists give products at most `11/16`. For the others [GM, Table 1] gives the smallest index and a bound for the number of classes; the quotient is at most `1/10`, and `∏_{p <= 71} p/(p-1) < 8.1`.

**`L_2(q)`, `7 <= q <= 64`** [1]. By Dickson's theorem the maximal subgroups have index `q+1`, `q(q-1)/2`, `q(q+1)/2`, or are subfield subgroups `L_2(q_0)`, `PGL_2(q_0)`, or `A_4`, `S_4`, `A_5`. The program takes all indices that can occur (extra ones can only increase the density) and multiplies by `Π` over the primes dividing `|S|` and `2f`, `q = r^f`. The values are `7/8, 1/2, 1` for `q = 7, 8, 9`, `11/16` for `q = 11`, and at most `1/3` afterwards.

**Other groups of Lie type of small rank** [2, 4]. Let `S` be classical of dimension `n <= 12` over the field of `q` elements (`q²` for unitary groups), or exceptional. [GM, Tables 3 and 5] give a constant `C` such that `S` has at most `C + log_2 log_2 q` isomorphism types of maximal subgroups, and `m_1` is known: it is `(q^n-1)/(q-1)` for `L_n(q)`, and for `S_n(q)` with `q > 2`; `2^{n/2-1}(2^{n/2}-1)` for `S_n(2)`; `120` and `119` for `O_8^+(2)` and `O_8^-(2)` (S. Guest, J. Morris, C. E. Praeger and P. Spiga, Trans. Amer. Math. Soc. 367 (2015), 7665–7694, Table 4; ATLAS), apart from groups treated by full lists below; for the other families we use the values or lower bounds in [GM, Tables 2 and 5]. So `E(S) <= (C + log_2 log_2 q)/m_1`. Moreover `|Aut S| <= 6nq · q^{n²}` in the classical case and `|Aut S| <= 18q · q^r` with `r` from [GM, Table 5] in the exceptional case. With the bound `R` for `Π` the product is below `1` for all prime powers `q < 2000` (for `L_2(q)`: `64 < q < 2000`) except for the following groups.

* `L_3(3), L_3(4), L_3(5), L_4(3), L_5(2), U_3(3), U_3(5), U_4(2) ≅ S_4(3), S_6(2)`, and `L_3(2) ≅ L_2(7)`, `L_4(2) ≅ A_8`: here the full lists of maximal indices from the GAP Character Table Library, https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/, which are those of the ATLAS, give exact products, all at most `15/16`.
* `L_3(7), L_4(4), S_8(2), O_8^+(2)`: here `Π` is computed exactly from the primes dividing `q^i - 1`, `i <= n`. The products are at most `0.89`.
* `L_6(2)`: here the number of classes is only `7` [GM, proof of Proposition 4.6], and `m_1 = 63`; with this the general bound is below `1`.

For larger `q` the bound only decreases. Put `u = ln q`. The logarithmic derivative in `u` of `C + log_2 log_2 q` is at most `1/(C u ln 2)`, and that of `R` is at most `1/(uL)`; for `n >= 3` and for the exceptional groups their sum is less than `1`, while that of the lower bound for `m_1` is at least `1.4`. For `L_2(q)`, `q > 64`, the sum is less than `0.2` and that of `m_1 = q+1` is more than `0.9`.

**Classical groups of dimension `n >= 13`** [5]. Let `d = 2` for unitary groups and `d = 1` otherwise. By [GM, Lemma 4.3] at most `k = 3n/2 + 14√n + 12 + log_2 log_2 q` isomorphism types of maximal subgroups have order at least `q^{3dn}`. The remaining ones have distinct orders below `q^{3dn}` if we count each index once, so these orders add up to at most `q^{6dn}`. With `m_1 >= q^{n-2}` [GM, Lemma 4.5],

`E(S) <= k/q^{n-2} + q^{6dn}/|S|`.

From the order formulas and `∏_{i>=1}(1-4^{-i}) > 0.688`, `∏_{i>=2}(1-2^{-i}) > 0.577` one gets `q^{6dn}/|S| <= 6q^{-n(n-13)/2}` for `n >= 14`, and for `n = 13` at most `4q^{-89}` (linear) and `2.5q^{-11}` (unitary). (The worst case is `PΩ_{2m}^±(q)`, `q` odd, with `|S| >= 0.218 q^{n(n-1)/2}`.) For `n = 13` there remain the groups `PΩ_13(q)`, `q` odd. If `q >= 5`, [GM, Lemma 4.4] bounds the number of types by `2·13^{5.2} + 13 log_2 log_2 q`. If `q = 3`, the orders below `3^{39}` are divisors of `|S|`, which has `703296` divisors, so they contribute at most `703296 · 3^{39}/|S| < 10^{-10}`. The program evaluates the product with `R` for `n <= 40` and the first 30 prime powers; the maximum is below `0.64`. It decreases in `q` as before. For `n >= 40` use `k <= 5n + q` and `Π(m) <= 1 + log_2 m`, which holds because the `j`-th prime is at least `j+1`; with `|Aut S| <= 6nq^{n²+1}` this gives `Π <= 2n²q`, and the product is at most `2n²q((5n+q)q^{2-n} + 6q^{-n(n-13)/2}) < 10^{-4}`. ∎

**The value for `A_5`.** The maximal indices are `5, 6, 10`; the density of the multiples of `5` or `6` is `1/5 + 1/6 - 1/30 = 1/3`, and `Π = 15/4`.
