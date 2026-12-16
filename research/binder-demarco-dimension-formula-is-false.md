---
rg: 2
id: binder-demarco-dimension-formula-is-false
kind: claim
title: "For an open set of quadratic maps of P^2 the measure of maximal entropy has larger dimension than the formula of Binder and DeMarco says (Bianchi and He)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Fabrizio Bianchi and Yan Mary He, [*History-dependent unstable directions and the Binder-DeMarco conjecture*](https://arxiv.org/abs/2610.05602), arXiv 2610.05602v1, 4 October 2026, Theorem 1.1 and Corollaries 1.2 and 1.3.

**Statement.** For a holomorphic endomorphism `F` of `P^k(C)` of degree `d` let `λ_1 ≥ ... ≥ λ_k` be the Lyapunov exponents of its measure of maximal entropy `μ`. There are constants such that for all real `A` and `B` in an explicit unbounded open region the map `(z, w) ↦ (z^2 - A, w^2 - B + z)` has `λ_1 > λ_2 > log 4` and `μ` has Hausdorff dimension `2 log 2 / λ_2`, which is greater than `log 2 / λ_1 + log 2 / λ_2`. The strict inequality persists for small complex perturbations of degree two.

**The question it answers.** Binder and DeMarco had conjectured that the dimension of `μ` is `(log d)(1/λ_1 + ... + 1/λ_k)`. For `k = 1` this is the formula of Mañé and Manning, and for product maps it holds. Dupont had proved that for `k = 2` the sum is a lower bound.

**What it gives us.** By Corollary 1.3 of the paper arbitrarily small perturbations of some product maps, for which the formula is true, are counterexamples as well, so the dimension is not continuous although the exponents are. No page here uses it yet.
