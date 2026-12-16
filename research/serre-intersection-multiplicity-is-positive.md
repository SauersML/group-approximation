---
rg: 2
id: serre-intersection-multiplicity-is-positive
kind: claim
title: Over every regular local ring the intersection multiplicity of two nonzero finitely generated modules of complementary dimension whose tensor product has finite length is positive (OpenAI)
---

**ESTABLISHED (literature import)** by `serre-intersection-multiplicity-is-positive-citation`. The result is OpenAI's, not ours.

Let `R` be a commutative Noetherian regular local ring of dimension `d`. For finitely generated `R`-modules `M`, `N` whose tensor product has finite length, Serre's *intersection multiplicity* is the integer

`chi(M, N) = sum over i from 0 to d of (-1)^i length Tor_i^R(M, N)`.

**Theorem.** If `M` and `N` are nonzero, their tensor product has finite length and `dim M + dim N = d`, then `chi(M, N) > 0`.

There is no condition on the characteristic or on ramification.

**What it gives us.**

- *Below and at the complementary dimension.* Let the tensor product of `M` and `N` have finite length. If `dim M + dim N < d`, then `chi(M, N) = 0` by Roberts and by Gillet and Soulé; if `dim M + dim N = d` and both are nonzero, then `chi(M, N) > 0`.
- *Symbolic powers* (stated in the paper, by a theorem of Kurano and Roberts). Let `R` be ramified of mixed characteristic with maximal ideal `m`, that is, the residue characteristic lies in `m^2`, and let `P`, `Q` be primes with `ht P + ht Q = d` such that `m` is
  the radical of `P + Q`. Then the intersection of `P` with the symbolic power `Q^(r)` lies in `m^(r+1)` for all `r >= 1`.
- No page of ours uses it so far.

**What it does not say.** The theorem gives positivity and no better lower bound. For primes `P` and `Q` that satisfy the hypotheses, the paper derives that `chi(R/P, R/Q)` is at least the product of the
multiplicities of `R/P` and `R/Q` in the case where the tangent cones meet in dimension at most one; it does not treat the other cases.

Source: OpenAI, *Positivity of Serre's Intersection Multiplicity*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Positivity-of-Serres-Intersection-Multiplicity-September-23-2026
