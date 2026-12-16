---
rg: 2
id: entropy-photon-number-inequality
kind: claim
title: "The entropy photon-number inequality holds for two independent inputs of finite energy (OpenAI)"
---
**ESTABLISHED (literature import)** by `entropy-photon-number-inequality-via-openai`. The theorem is due to
OpenAI, [*The entropy photon-number inequality*](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026), 24 September 2026.

**In plain words.** A half-silvered mirror mixes two independent beams of light. The disorder of a beam can be measured by the brightness of an ordinary warm beam with the same disorder. The inequality says that the measured value after the mixture is at least the average of the two values before,
weighted by how much of each beam passes. It is the quantum form of a well-known inequality of Shannon for sums of random numbers.

**Statement.** Let `n >= 1`, and let `r` and `s` be states of two independent systems of `n` bosonic modes each, both with finite mean energy. For `0 <= t <= 1` let `m` be the state of the modes `c_j = t^(1/2) a_j + (1 - t)^(1/2) b_j`, where `a_j` and `b_j` are the modes of the two systems.
Write `S` for the von Neumann entropy (natural logarithm), `g(x) = (x + 1) log(x + 1) - x log x`, and `N(r) = g^(-1)(S(r)/n)`. Then

```text
N(m) >= t N(r) + (1 - t) N(s).
```

The modes inside each of the two systems may be entangled.

Consequence: if `n` equal copies of an attenuator with thermal noise act on a state of given entropy and finite energy, the smallest possible entropy of the output is the one for a product of `n` equal thermal states. A second consequence is the exact capacity region of a broadcast channel with pure loss and two receivers, one of which gets a weakened form of what the other gets (Corollary 7.1); Guha, Shapiro and Erkmen had derived it from an inequality that was then a conjecture.

**History, as told in the paper.** The inequality was conjectured by Guha, Erkmen and Shapiro. Weaker inequalities for all inputs are due to Koenig and Smith and to De Palma, Mari and Giovannetti. The inequality itself was known for Gaussian inputs (De Palma). When one input is thermal, De Palma, Trevisan and Giovannetti had it for one mode,
and for several modes if the other input is diagonal in a product basis. For several modes and any other input De Palma had it when the thermal noise is so strong that the attenuator destroys entanglement. If both inputs have the same entropy, it follows from the inequality of Koenig and Smith.

**What it gives us.** No page here depends on it yet.

**Not said.** Only two inputs are treated. Products of thermal states, with one mean photon number for each system, give equality for every `t`. For `t = 0` and `t = 1` all states do; for `0 < t < 1` the paper does not say which other states do. States of infinite mean energy are not treated.
