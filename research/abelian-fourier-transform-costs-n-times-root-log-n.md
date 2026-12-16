---
rg: 2
id: abelian-fourier-transform-costs-n-times-root-log-n
kind: claim
title: "The Fourier transform of a finite abelian group of order N costs about N times the square root of log N, and not N log N (OpenAI)"
---
**ESTABLISHED (literature import)** by `abelian-fourier-transform-cost-via-openai`. The theorem is due to
OpenAI, [*The logarithmic exponent of finite Fourier transforms*](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026), 24 November 2026.

Earlier steps are in OpenAI, [*An explicit power saving for the exact discrete Fourier transform*](https://github.com/openai/math/tree/main/preprints/An-explicit-power-saving-for-the-exact-discrete-Fourier-transform-September-25-2026), 25 September 2026, and in
OpenAI, [*Finite tensor savings and exact Fourier circuits*](https://github.com/openai/math/tree/main/preprints/Finite-tensor-savings-and-exact-Fourier-circuits-September-25-2026), 25 September 2026.

**In plain words.** The fast Fourier transform splits a signal of `N` values into its frequencies with about `N log N` additions and multiplications by fixed numbers. For sixty years nobody
knew whether the factor `log N` is needed. It is not: about `N` times the square root of `log N` is enough, and this is the truth, up to very slowly growing factors.

**Statement.** Let `G` be a finite abelian group of order `N >= 2`, and `K` a field in which `N` is invertible and which contains a primitive root of unity whose order is the exponent of `G`. Count the
gates of a circuit whose gates form `a u + b v` from two values `u, v` found before, with fixed `a, b` in `K`.
1. There is an absolute constant `c > 0`, and for every `e > 0` a constant `C_e`, such that the smallest circuit for the Fourier transform of `G` over `K` (or for its inverse) has at least
   `c N (log N)^(1/2)` and at most `C_e N (1 + log N)^(1/2 + e)` gates.
2. For `J` transforms of groups of the same order `N` the same holds with the factor `J`, even if the gates mix the inputs and the groups are different.
3. (From the paper of 25 September on the algorithm.) One deterministic algorithm finds the complex transform of length `n`, for every `n`, in `O(n (log n)^(1 - 10^(-13)))` steps, where the preparation of the constants
   from one given root of unity and the handling of addresses are counted too.
4. Let a circuit add, subtract and multiply, but not divide, and compute all coefficients of the product of two polynomials of degree less than `n >= 2` as formal expressions in the given coefficients. Over every field the smallest such circuit has at least
   `c n (log n)^(1/2)` and at most `C_e n (1 + log n)^(1/2 + e)` gates.

**History, as told in the papers.** The bound `O(n log n)` is due to Cooley and Tukey (with ideas of Good), for every length by Bluestein. Lower bounds of order `n log n` were known if the coefficients are bounded
(Morgenstern) or the steps are restricted (Papadimitriou, Ailon). Alman and Rao had improved the constant factor. After the September papers, with savings along a sequence of lengths and then for all lengths, Sussman,
Kartal (with constructions of CubeJerry, Cinna Davis and Ali Romman), and Yao and Liu improved the saving in the exponent; the last step that the paper of November names, a saving of more than `0.0039`, is by Bebel. The paper of November finds the exponent.

**What it gives us.** The Fourier transform of `G` is the isomorphism from the group algebra `K[G]` to the product of `N` copies of `K`. Our remark: two transforms, `N` products and one inverse transform multiply two
elements of `K[G]`. So the product in the group algebra of a finite abelian group needs at most `C_e N (1 + log N)^(1/2 + e)` operations over such a field, with another constant. No page here depends on this yet.

**Not said.** The theorem leaves open whether a constant times `N (log N)^(1/2)` gates suffice. Nothing is claimed about non-abelian groups or about lengths that occur in practice; the constants in part 3 are enormous. On errors in the gates
the paper of November has a bound for the Walsh--Hadamard transform only (Proposition 5.2), and part 3 is about exact complex numbers.
