---
rg: 2
id: henon-lane-emden-conjecture-holds
kind: claim
title: "The Henon-Lane-Emden system -Laplace(u) = |x|^A v^p, -Laplace(v) = |x|^B u^q on R^n without the origin has no positive solution that is continuous on R^n if (n+A)/(p+1) + (n+B)/(q+1) > n - 2 (OpenAI)"
---
**ESTABLISHED (literature import)** by `henon-lane-emden-conjecture-holds-via-openai`. The theorem is due to
OpenAI, [*The Subcritical Hénon–Lane–Emden Conjecture*](https://github.com/openai/math/tree/main/preprints/The-Subcritical-Henon-Lane-Emden-Conjecture-September-24-2026), 24 September 2026.

**In plain words.** Two unknown functions on the whole space each act as the source of the other, with given powers. For which powers can both be positive everywhere? It was conjectured that one simple inequality between the powers, the dimension and the weights forbids such solutions, whatever they look like far away. This is true.

**Statement.** Let `n >= 2`, `p, q > 0` and let `A, B` be real numbers with `(n + A)/(p + 1) + (n + B)/(q + 1) > n - 2`. Then there are no functions `u, v > 0` on `R^n`, continuous everywhere and twice continuously differentiable outside `0`, with

`-Laplace(u) = |x|^A v^p` and `-Laplace(v) = |x|^B u^q` for all `x` other than `0`.

For `A = B = 0` and `n >= 3` this is the Lane-Emden conjecture: there are no positive solutions of class `C^2` on `R^n` if `1/(p+1) + 1/(q+1) > (n-2)/n`.

For `n >= 3` and `A, B > -2` the condition is exact: if the inequality fails, there is a positive solution, even a radial one. This half is a theorem of Bidaut-Veron and Giacomini. If `n = 2`, or `A <= -2`, or `B <= -2`, there is no such solution at all, whether the inequality holds or not (Lemma 2.1 of the paper).

**History, as told in the paper.** For one equation the theorem is by Gidas and Spruck. For systems without weights Mitidieri had first cases, Serrin and Zou the dimension three under a growth condition that Polacik, Quittner and Souplet removed, Souplet the dimension four, and Li, Li and Wei a further range of powers in each dimension from five on. With weights the conjecture is by Phan, who proved cases of it, among them results for bounded solutions and in low dimensions; Fazly and Ghoussoub had, for nonnegative weights,
results for bounded and for stable solutions, Li and Zhang all of dimension three, and Li ranges of powers in dimensions four and five. The form with all real `A, B` is stated as a conjecture by Huang and Zou, who proved it under additional conditions on stability, decay or energy.

**What it gives us.** No page here depends on it yet.

**Not said.** On the critical curve, where both sides are equal, the theorem on nonexistence says nothing, and for `n >= 3`, `A, B > -2` there are solutions. Solutions that are positive only outside the origin are not covered.
