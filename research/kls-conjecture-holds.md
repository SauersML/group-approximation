---
rg: 2
id: kls-conjecture-holds
kind: claim
title: "Reported: the Kannan-Lovasz-Simonovits conjecture holds, so the Poincare constant of an isotropic log-concave probability measure has a bound that does not depend on the dimension"
---

**REPORTED, not refereed as far as we know, and not ours.** Three papers of October 2026 claim a proof:

- Z. Song and X. Zhang, *An O(1) Bound for the KLS Constant*, https://arxiv.org/abs/2610.01447, 1 October 2026, revised since;
- P. Bizeul, B. Klartag and J. Lehec, *Presenting a proof of the Kannan-Lovasz-Simonovits conjecture*, https://arxiv.org/abs/2610.05474, 4 October 2026, revised since;
- K. Balasubramanian and S. Kasiviswanathan, *A Dimension-Free Bound on the Poincaré Constant of Isotropic Log-Concave Measures*, https://arxiv.org/abs/2610.07728, 6 October 2026, revised since.

**The conjecture** (R. Kannan, L. Lovász and M. Simonovits 1995). A probability measure on `R^n` is *log-concave* if it has a density whose logarithm is concave, for example the uniform law on a convex body. It is *isotropic* if its mean is 0 and its covariance is the identity. Let `C_P(μ)` be the least number with `Var_μ(f) <= C_P(μ) E_μ |∇f|^2` for all smooth `f`. **Conjecture.** *There is a number `C` such that `C_P(μ) <= C` for every `n` and every isotropic log-concave `μ` on `R^n`.*

**In plain words.** Cut a convex body into two parts of comparable volume. Then the cut is never much smaller than the best cut by a plane, in whatever dimension.

**What the three abstracts say.** Song and Zhang: a universal constant, for the isoperimetric form and for `C_P`. Bizeul, Klartag and Lehec: a proof of the conjecture. Balasubramanian and Kasiviswanathan: `C_P(μ) <= 25`, by a variational argument.

**How far to trust it.**

- We read the three abstracts and nothing else of the papers.
- They are not three independent proofs. By a search excerpt, the second one uses a criterion of the first.
- [MathWorld](https://mathworld.wolfram.com/Kannan-Lovasz-SimonovitsConjecture.html) writes that Bizeul, Klartag and Lehec state that ChatGPT found most of the proofs and ideas, and that the authors supplied the idea of suspension. It also says that Balasubramanian and Kasiviswanathan credit AI with parts of their argument.
- [Microsoft Research](https://microsoft.com/en-us/research/blog/solving-a-31-year-old-grand-challenge-in-mathematics-the-kls-conjecture) reported in October a shorter version of the first proof that was checked in Lean and not yet released. We have not seen it.

**What would follow** in the usual way: the thin-shell (variance) conjecture, and Bourgain's slicing problem once more. No page here depends on this one.

**When this may get a citation route.** When one of the papers has been refereed, or an independent check has been published. Until then the graph counts the statement as open.
