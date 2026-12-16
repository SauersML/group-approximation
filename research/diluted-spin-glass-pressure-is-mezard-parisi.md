---
rg: 2
id: diluted-spin-glass-pressure-is-mezard-parisi
kind: claim
title: "For diluted even-spin glasses in the Panchenko-Talagrand class the limiting pressure is the infimum of the Mezard-Parisi functional over all finite hierarchies (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Mézard–Parisi formula for diluted spin glasses*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Mezard-Parisi-formula-for-diluted-spin-glasses-September-23-2026/paper.pdf), 23 September 2026, Theorem 2.1.

**Statement.** Let `p >= 2` be even and `α > 0`. Take `N` spins with values `1` and `-1`, a Poisson number with mean `αN` of independent random interactions, each between `p` spins chosen at random, and independent random fields at the spins; the interactions and the fields have finite first moments. Suppose that each interaction `θ` can be written as `exp θ(s_1, ..., s_p) = a (1 + b f_1(s_1) ... f_p(s_p))` with random `a > 0` and `b`, where the `f_i` are independent copies of one random function and independent of `b`, always
`|b f_1(s_1) ... f_p(s_p)| < 1`, and `E[(-b)^n] >= 0` for all `n >= 1`. Then the expected logarithm of the partition function, divided by `N`, converges as `N -> ∞`, and the limit is the infimum over all `r >= 0` of the infimum of the Mézard--Parisi functional with `r` levels of hierarchy.

**Models in this class.** According to the paper they include the Viana--Bray model, diluted even-spin models with symmetric couplings, and random `K`-SAT with even `K` at every positive temperature.

**The question it answers.** Whether the upper bounds of Panchenko and Talagrand are sharp in the limit: they proved that every finite hierarchy gives an upper bound, and conjectured equality after their Theorem 4. The hierarchical picture is due to Mézard and Parisi, and the first bounds of this kind for diluted models to Franz and Leone.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Whether the infimum is attained: the paper says that its formula does not need this. Odd `p` is not covered; for random 3-SAT the paper refers to a formula with another functional in OpenAI, *Computing the Random 3-SAT Threshold*, 27 September 2026, Theorem 8.4.
