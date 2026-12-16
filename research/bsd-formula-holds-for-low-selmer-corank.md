---
rg: 2
id: bsd-formula-holds-for-low-selmer-corank
kind: claim
title: "The full Birch--Swinnerton-Dyer formula holds for every elliptic curve over Q whose q-power Selmer group has corank 0 or 1 for some prime q (OpenAI)"
---

**ESTABLISHED (literature import)** by `bsd-formula-holds-for-low-selmer-corank-citation`. The result is OpenAI's, not ours.

Let `E` be an elliptic curve over `Q` and `q` a prime such that the full `q`-power Selmer group of `E` has corank `s` equal to 0 or 1.

**Theorem.** The rank `r` of `E(Q)` and the order of vanishing of `L(E,s)` at `s = 1` are both equal to this corank, the Tate--Shafarevich group `Sha` is finite, and

    L^(r)(E,1) / r!  =  Omega Reg |Sha| (product of the c_l over all primes l) / |E(Q)_tors|^2.

Here `Omega` is the integral of `|w|` over `E(R)` for the Neron differential `w`, `c_l` is the index of `E_0(Q_l)` in `E(Q_l)`, and `Reg` is the determinant of the matrix `(H(P_i + P_j) - H(P_i) - H(P_j))/2` for a basis `P_1, ..., P_r` of `E(Q)` modulo torsion (1 if `r = 0`), where `H(P)` is the limit of `4^(-n) log max(|a|,b)` with `x(2^n P) = a/b` in lowest terms and `b > 0`.
There is no further condition on reduction, torsion, isogenies, complex multiplication or Galois representations.

**What it gives us.**

- The formula holds for every `E` over `Q` of analytic rank 0 or 1. Proof: by Gross, Zagier and Kolyvagin the rank is then equal to the analytic rank and `Sha` is finite, so every Selmer corank is equal to the rank, and the theorem applies.

**What it does not say.** Curves of analytic rank 2 or more are not treated. It is not enough to know that the rank of `E(Q)` is 0 or 1: the condition is on the corank of a Selmer group. So the conjecture of Birch and Swinnerton-Dyer is proved here only for the curves of analytic rank 0 or 1, which are exactly the curves with such a prime `q`.

Source: OpenAI, *Exact Birch-Swinnerton-Dyer Formula from Low Selmer Corank*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026
