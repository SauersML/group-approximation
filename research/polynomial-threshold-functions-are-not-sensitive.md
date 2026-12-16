---
rg: 2
id: polynomial-threshold-functions-are-not-sensitive
kind: claim
title: "The sign of a real polynomial of degree d on the cube of n signs has average sensitivity at most 8 d sqrt(n) (OpenAI)"
---
**ESTABLISHED (literature import)** by `polynomial-threshold-functions-sensitivity-via-openai`. The theorem is due to
OpenAI, [*Average sensitivity of polynomial threshold functions*](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026), 25 September 2026.

**In plain words.** Let `n` voters say yes or no, and let the decision be the sign of a polynomial in their votes. If all votes are random, how many voters are there on average who could turn the decision by changing only their own vote? For a simple majority it is the square root of `n`, up to a constant factor. For a polynomial of degree `d` it is at most `8 d` times the square root of `n`.

**Statement.** Let `1 <= d <= n`, let `p` be a real polynomial of degree at most `d` in `n` variables, linear in each of them, and let `f(x)` be `1` if `p(x) >= 0` and `-1` otherwise. For a uniform `x` in `{-1, 1}^n` the expected number of coordinates `i` for which `f` changes when `x_i` changes its sign is at most `8 d sqrt(n)`.

The order `d sqrt(n)` is best possible for `1 <= d <= sqrt(n)`: for these `d` there are such `f` with average sensitivity at least a fixed multiple of it. For `d` much larger than `sqrt(n)` it is not, since the average sensitivity is never larger than `n`; for `d >= sqrt(n)/8` the bound of the theorem is at least `n` and says nothing new.

**History, as told in the paper.** Gotsman and Linial conjectured which function is the exact maximum. That is false, by examples of Chapman and of Kim, Maldonado and Wellens; what is proved here is the bound that the conjecture would give up to a constant. Harsha, Klivans and Meka, and Diakonikolas, Raghavendra, Servedio and Tan, had bounds below `n` for fixed degree. Kane had
`sqrt(n)` times a power of `log n` for each fixed `d`. Two preprints of 2026, by Chang, Slote, Volberg and Zhang and by Tseng and Volberg, study other moments of the number of such coordinates; for the average they also lose a power of `log n`.

**What it gives us.** No page here depends on it yet.

**Not said.** The constant `8` is not claimed to be the best, and no maximal function is named.
