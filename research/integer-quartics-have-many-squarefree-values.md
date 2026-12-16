---
rg: 2
id: integer-quartics-have-many-squarefree-values
kind: claim
title: "An irreducible integer polynomial of degree four takes squarefree values with the expected positive density, unless some prime square divides all its values (OpenAI)"
---
**ESTABLISHED (literature import)** by `integer-quartics-have-many-squarefree-values-via-openai`. The theorem is due to
OpenAI, [*Squarefree values of quartics and power-free values of polynomials*](https://github.com/openai/math/tree/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026), 24 September 2026.

**In plain words.** Take a formula such as `n^4 + 2` and insert `n = 1, 2, 3, ...`. How often is the result not divisible by any square larger than one? Already in 1953 Erdos named `n^4 + 2` as an open case. The answer is what one would guess: a fixed positive share of all `n`, which one can calculate from the behaviour at each prime.

**Statement.** Let `f` be a polynomial with integer coefficients, irreducible over the rational numbers, of degree `d` with `4 <= d <= 8`, and let `k = d - 2`. For a prime `p` let `r(p)` be the number of residues `a` modulo `p^k` with `f(a) = 0` modulo `p^k`, and suppose `r(p) < p^k` for every `p`. Then the number of `n <= X` for which `f(n)` is not zero and not divisible by the `k`-th power of a prime is
`c X + o(X)`, where `c > 0` is the product of `1 - r(p)/p^k` over all primes. For `d = 4` this is about squarefree values.

With an earlier theorem of Browning the same holds for every `d >= 4`.

**History, as told in the paper.** Ricci had the case `k >= d`, and Hooley `k = d - 1`, after Erdos had shown that there are infinitely many such values; so cubic polynomials were done. For `k = d - 2` Nair had `d >= 24`, Heath-Brown `d >= 10` and Browning `d >= 9`. For irreducible polynomials of the form `x^d + c` Heath-Brown had it for `d >= 6`, with a better error term. Granville derived the statement on squarefree values from the abc conjecture. Two preprints claim cases of degree four: one by Carella (2023) asymptotic formulas for `n^4 + 1` and `n^4 + 2`, and one by Zapata Ceballos and Jalalvand (2026) a positive density for a class of polynomials of even degree that contains `n^4 + 1`. The paper says that it uses neither claim, and it does not judge the proofs. We have not opened these preprints.

**What it gives us.** No page here depends on it yet.

**Not said.** For irreducible polynomials of degree five and more nothing is said about squarefree values, only about values free of higher powers. For products there is more: Corollary 1.3 of the paper gives the density of the squarefree values also for polynomials without repeated factors whose irreducible factors all have degree at most four, if no prime square divides all values. The paper does not claim that the error term is uniform in `f`.
