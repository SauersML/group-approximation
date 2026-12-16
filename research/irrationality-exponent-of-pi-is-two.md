---
rg: 2
id: irrationality-exponent-of-pi-is-two
kind: claim
title: "Fractions with denominator q do not come closer to pi than about one over q squared (OpenAI)"
---
**ESTABLISHED (literature import)** by `irrationality-exponent-of-pi-is-two-via-openai`. The theorem is due to
OpenAI, [*The irrationality exponent of pi is 2*](https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026), 24 September 2026.

**In plain words.** `22/7` and `355/113` are very good approximations of pi. How good can fractions get, compared with the size of their denominators? For every irrational number some fractions reach `1/q^2`. For pi no fraction is much better than that,
apart from finitely many exceptions.

**Statement.** For every real `v > 2` there is a number `Q` such that `|pi - p/q| >= q^(-v)` for all integers `p` and `q` with `q >= Q`. So the irrationality exponent of pi is `2`, the smallest possible value for an irrational number.

Consequence: the Flint--Hills series, the sum of `1/(n^3 sin^2 n)` over all `n >= 1`, converges. More generally the sum of `1/(n^a |sin n|^b)` with `a, b > 0` converges exactly if `a > max(1, b)`.

**History, as told in the paper.** Mahler proved in 1953 that the exponent is finite (at most `30`). It was lowered by Mignotte, Hata, and Salikhov, and then by Zeilberger and Zudilin to `7.1032...`; a preprint of Bai of September 2026 claims `7.1018...`. That the series converges if the exponent is less than `5/2` is due to Meiburg; Alekseyev had
shown that convergence implies an exponent of at most `5/2`. Carella has claimed the exponent two and, more strongly, that the partial quotients of pi are bounded. The paper uses neither claim. It says that a sign in the displayed proof of the stronger statement comes out contrary to what that
proof needs, and that this objection decides neither the claim on the exponent nor whether the stronger statement is true.

**What it gives us.** No page here depends on it yet.

**Not said.** The number `Q` is not effective. The theorem does not say that `q^2 |pi - p/q|` stays away from zero, so it does not say whether the partial quotients of the continued fraction of pi are bounded.
