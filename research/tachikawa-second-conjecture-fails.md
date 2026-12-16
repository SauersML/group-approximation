---
rg: 2
id: tachikawa-second-conjecture-fails
kind: claim
title: "Some finite-dimensional symmetric algebra has a non-projective module without self-extensions of positive degree (OpenAI)"
distinct_from:
  auslander-reiten-conjecture-fails: "that is an explicit example over an algebra that is not self-injective; this one is over a symmetric algebra."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A counterexample to Tachikawa's second conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Tachikawas-second-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `k = F_2(q, H_1, H_2)`. There are a finite-dimensional symmetric `k`-algebra `A` and a finite-dimensional `A`-module `M` that is not projective, such that `Ext^i(M, M) = 0` for all `i >= 1`. Symmetric means that `A` is isomorphic to its
dual as a bimodule.

**The question it answers.** Tachikawa's second conjecture: over a finite-dimensional self-injective algebra every finite-dimensional module without self-extensions of positive degree is projective. By the abstract, the endomorphism algebra of the example also refutes the conjectures of Nakayama in the classical, generalized and strong forms, that of Auslander and Gorenstein, and the Wakamatsu tilting conjecture.

**What it gives us.** Group algebras of finite groups are symmetric, but by complexity they satisfy the conjecture for finitely generated modules (see `auslander-reiten-conjecture-fails`). So being symmetric is not the reason why it holds for them. By Corollary 1.3 of the paper the opposite endomorphism algebras of the example also have infinite left finitistic dimension; for a complex algebra
with this property see `little-finitistic-dimension-can-be-infinite`.
