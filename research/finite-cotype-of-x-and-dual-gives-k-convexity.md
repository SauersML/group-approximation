---
rg: 2
id: finite-cotype-of-x-and-dual-gives-k-convexity
kind: claim
title: "A nonzero real Banach space with the approximation property is K-convex exactly when it and its dual have finite cotype (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The cotype–cotype conjecture under the approximation property*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-cotype-cotype-conjecture-under-the-approximation-property-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `X` be a nonzero real Banach space with the approximation property: the identity can be approximated by operators of finite rank, uniformly on each compact set, with no bound on their norms. Then `X` is K-convex if and only if `X` and its dual `X*` both have finite cotype.
By theorems of Maurey and Pisier and of Pisier, K-convex means the same as: `X` has type `p` for some `p > 1`; and the same as: `X` does not contain the spaces `ℓ_1^n` uniformly.

**The question it answers.** The cotype--cotype conjecture, which goes back to a question of Pisier. Pisier had proved it under a restriction on the two cotype exponents, for spaces with the bounded approximation property; he had also shown that a space with the approximation property and with cotype 2 on both sides is isomorphic to a Hilbert space. Without any approximation
hypothesis the statement is false: Pisier constructed a space with cotype 2 that contains `ℓ_1`, whose dual also has cotype 2.

**What it gives us.** For a space with the approximation property the condition "type `p` for some `p > 1`" can be checked by looking at cotype twice, for `X` and for `X*`. No page of ours uses the theorem yet.

**What it leaves open.** An explicit bound for the K-convexity constant; the paper only shows that one exists. Without the approximation property finite cotype on both sides is not enough in general, by the example just named.
