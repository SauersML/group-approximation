---
rg: 2
id: entropy-is-invariant-exactly-from-log-on
kind: claim
title: "Entropy is an invariant of φ-integrable orbit equivalence if and only if log t = O(φ(t)); below that all Bernoulli shifts and all odometers are equivalent"
distinct_from:
  quantitative-dye-theorem: "That is the general theorem. This is the exact threshold for the entropy that follows from it together with the theorem of Kerr and Li."
---

**Status, 2026-12-16.** Proved in `entropy-is-invariant-exactly-from-log-on-proof` from `quantitative-dye-theorem` and a published theorem of D. Kerr and H. Li. Statement and proof were written by an AI agent; another AI agent has read them and found them correct. No human expert has checked them.

**Theorem.** *Let `φ: [0,∞) -> [0,∞)` be nondecreasing. The following are equivalent.*

1. *`log t = O(φ(t))` for `t -> ∞`.*
2. *Any two ergodic transformations that are `φ`-integrably orbit equivalent have the same entropy.*
3. *Some Bernoulli shift and some odometer are not `φ`-integrably orbit equivalent.*

*If they fail, then any two transformations from the following list are `φ`-integrably orbit equivalent: all Bernoulli shifts on more than one point, of finite or infinite entropy, and all ergodic isometries of compact metric spaces without atoms, for example all odometers and all irrational rotations.*

(`φ`-integrable: `φ(|α|)` and `φ(|β|)` are integrable for the two cocycles. The theorem is also true if a constant is allowed, `φ(|α|/C)`.)

**The question.** A. Carderi, M. Joseph, F. Le Maître and R. Tessera, *Belinskaya's theorem is optimal* ([arXiv:2201.06662](https://arxiv.org/abs/2201.06662)), Question 1.5, ask for which unbounded sublinear metric-compatible functions `φ` the entropy is an invariant of `φ`-integrable orbit equivalence. Metric-compatible functions are nondecreasing and subadditive. So the theorem answers this question: *exactly for those with `log t = O(φ(t))`.*

**What was known.** The direction from 1 to 2 (Kerr and Li). C. Correia ([arXiv:2504.02021](https://arxiv.org/abs/2504.02021), Theorem B) showed that it is almost sharp: for `φ(t) = log t / log log ... log t` some transformations of positive entropy are `φ`-integrably orbit equivalent to odometers. New here, as far as we could find: all `φ` between these and `log`, for example `log t / log* t`, and all Bernoulli shifts. A wider search is still running (this sentence was added after the review).

**What is not claimed.** Nothing about functions that are not nondecreasing. Nothing about transformations of positive entropy that are not Bernoulli shifts.
