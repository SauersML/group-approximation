---
rg: 2
id: determinant-bound-forces-mod-p-trace-bound
kind: claim
title: If a group satisfies the determinant conjecture, then K_0 of its group algebra mod p has a state extending the canonical trace on idempotents that lift to Z_(p)
distinct_from:
  wreath-determinant-bound-forces-stable-finiteness: that applies the integral matrix construction to one projection over a wreath product; this states what the construction gives for all idempotents over the group itself, and packages it as a state on K_0.
  determinant-conjecture-iff-serre-class-spectra: that reformulates the conjecture by spectral measures; this is a consequence in characteristic p.
artifacts:
  - https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Group-Ring-Determinant-Conjecture-September-23-2026
---
Let `G` be a discrete group and `p` a prime. Write `Z_(p)` for the rationals with denominator prime to `p`, `P'` for the
reduction mod `p` of a matrix `P` over `Z_(p)[G]`, and `tau(P)` for the sum over the diagonal of the coefficients at `1`.
Suppose that every square matrix over `Z[G]` that is invertible over `Q[G]` has Fuglede--Kadison determinant at least `1`.

1. **Trace bound.** If `P = P^2` in `M_m(Z_(p)[G])` and `P' = uv` with `u` of size `m x r` and `v` of size `r x m` over
   `F_p[G]`, then `tau(P) <= r`.
2. **Comparison.** If `P = P^2` and `Q = Q^2` are matrices over `Z_(p)[G]` and `Q' = x P' y` for some matrices `x, y` over
   `F_p[G]`, then `tau(Q) <= tau(P)`.
3. **State.** There is a state `s` on the preordered group `K_0(F_p[G])` with order unit `[F_p[G]]` such that
   `s([P']) = tau(P)` for every idempotent matrix `P` over `Z_(p)[G]`. In particular `s` takes the value `1/|F|` on the averaging idempotent of
   every finite subgroup `F` of order prime to `p`.

**Quantitative form of 1.** If `tau(P) > r`, there is a matrix in `M_(r+m)(Z[G])`, invertible over `Q[G]`, with determinant
`q^(r - tau(P)) < 1`. Here `q > 1` is any power of `p` with `q = 1 mod D`, where `D` is a positive integer prime to `p` and
`D P` is integral.

**How far the state is determined.** It is fixed only on classes of idempotents that lift to `Z_(p)[G]`. On the rest of `K_0`
the extension is a choice.

**Credit.** The quantitative form for self-adjoint `P` and `p = 2` is Proposition 4.3, with Lemmas 3.1 and 3.2, of OpenAI,
*A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026, and item 1 follows at once. The proof here
follows theirs, with two changes: block shears are removed by multiplicativity of the determinant, and `P` need not be
self-adjoint. Items 2 and 3 were not found there. No priority is claimed. Checked by an independent referee
(`research-reviews/determinant-bound-forces-mod-p-trace-bound-proof.md`).

Route: `determinant-bound-forces-mod-p-trace-bound-proof`.
