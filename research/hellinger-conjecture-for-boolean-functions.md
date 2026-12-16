---
rg: 2
id: hellinger-conjecture-for-boolean-functions
kind: claim
title: "For Boolean f on the uniform cube with mean m and noise rho: sqrt(1-m^2) - E sqrt(1-(T_rho f)^2) <= 1 - sqrt(1-rho^2), with equality for coordinates (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Hellinger contraction with arbitrary Boolean output bias*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `f` be a function from `{-1, 1}^n` to `{-1, 1}` with mean `m` for the uniform probability, let `-1 <= ρ <= 1`, and let `T_ρ` be the noise operator: `T_ρ f(x)` is the mean of `f(y)`, where each `y_i` is independently `x_i` with probability `(1 + ρ)/2` and `-x_i` otherwise. Then `√(1 - m^2) - E √(1 - (T_ρ f)^2) <= 1 - √(1 - ρ^2)`. For `f(x) = ±x_i` both sides are equal.

Corollary 8.1 (the bound of Courtade and Kumar): if `Y` arises from a uniform `X` by flipping each coordinate independently with probability `ε <= 1/2`, then the mutual information of `f(X)` and `Y` is at most `1 - h(ε)` bits, where `h` is the binary entropy.

**The question it answers.** The Hellinger conjecture of Anantharam, Bogdanov, Chakrabarti, Jayram and Nair, who proved that it implies the conjecture of Courtade and Kumar. The paper names three other recent preprints that announce proofs of the latter (Chen and others; Ky and Tran; Mahdavifar and Beirami). A second paper of OpenAI of the same day, [*Sharp binary-information contraction on the discrete cube*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/main.pdf),
proves it in another way and in a stronger form.

**What it gives us.** No page of ours uses the theorem yet.
