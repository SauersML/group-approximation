---
rg: 2
id: weak-random-bond-ising-interfaces-are-sle
kind: claim
title: "For weak independent random bonds, at the critical temperature, the interface of the Ising model on the square lattice converges to SLE(3), in probability over the bonds (OpenAI)"
distinct_from:
  random-cluster-interfaces-converge-to-sle: "That page is about models in which all edges have the same weight. Here the bonds are random and stay fixed."
---

**ESTABLISHED (literature import)** by `weak-random-bond-ising-interfaces-are-sle-citation`. The result is OpenAI's, not ours.

Let `rho` be a probability measure on `[-1, 1]` with mean 0 and positive variance. Give the edges `e` of the square lattice independent numbers `x_e` with law `rho`, and bonds `J_e = 1 + eps x_e` with `0 < eps < 1`. The bonds stay fixed; for given bonds, spins have weight `exp(beta sum J_e s_x s_y)`, the sum over neighbours. Let `beta_c(eps)` be the infimum of all `beta` for which the magnetization at the origin with plus boundary spins, in the limit of large boxes, has a positive mean over the bonds.

Let `D` be a bounded domain in the plane bounded by a Jordan curve, with marked boundary points `a` and `b` that are different, and let `D_n` be simply connected domains of the lattice, not depending on the bonds, with mesh tending to 0 and with marked boundary curves that converge uniformly to that of `D`. Fix plus spins on one of the two boundary arcs and minus spins on the other. Let `Q_n` be the law, for given bonds, of the interface that joins the marked points.

**Theorem.** For every `rho` there is `eps_0 > 0` such that for every fixed `eps < min(1, eps_0)` and all `D`, `a`, `b`, `D_n`, at the inverse temperature `beta_c(eps)`: the distance between `Q_n` and the law of chordal `SLE(3)` in `D` from `a` to `b` tends to 0 in probability over the bonds. Here curves are compared uniformly up to change of parameter, and laws by the bounded Lipschitz distance. Moreover `beta_c(eps) = (1/2) log(1 + sqrt(2)) + O(eps^2)`.

**Two more papers**, for bonds `1 + eps` and `1 - eps` with probability 1/2 each and all small fixed `eps`:

- [*Quenched SLE3 Universality for the Weak Random-Bond Ising Model*](https://github.com/openai/math/tree/main/preprints/Quenched-SLE3-Universality-for-the-Weak-Random-Bond-Ising-Model-October-5-2026), 5 October 2026: the theorem above for these bonds.
- [*Quenched SLE Universality for Weakly Disordered FK-Ising Interfaces*](https://github.com/openai/math/tree/main/preprints/Quenched-SLE-Universality-for-Weakly-Disordered-FK-Ising-Interfaces-October-5-2026), 5 October 2026: in the random-cluster model with `q = 2` and edge probabilities `1 - exp(-2 beta_c(eps) J_e)`, one boundary arc wired and the other free, the interface converges in the same sense to chordal `SLE(16/3)`.

**What it does not say.** No value of `eps_0` is given. The convergence is in probability over the bonds, not for almost all bonds along every sequence. All bonds are positive.

Source: OpenAI, *Quenched SLE3 limits for general weak random-bond Ising models*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Quenched-SLE3-limits-for-general-weak-random-bond-Ising-models-October-5-2026
