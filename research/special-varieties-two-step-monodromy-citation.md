---
rg: 2
id: special-varieties-two-step-monodromy-citation
kind: route
title: "Cao, Deng, Hacon and Paun, and OpenAI: two-step nilpotent linear monodromy of special varieties"
target: special-varieties-have-two-step-nilpotent-monodromy
requires: []
---
**By citation.** OpenAI, [*Two-step monodromy of special quasi-projective varieties*](https://github.com/openai/math/tree/main/preprints/Two-step-monodromy-of-special-quasi-projective-varieties-September-24-2026), 24 September 2026, Theorem 1.1.

> Let V be a connected smooth special complex quasi-projective variety. For every positive integer d and every representation
> rho: pi_1(V) -> GL_d(C), the image rho(pi_1(V)) has a subgroup of finite index and nilpotency class at most two.

This is the target. The earlier source is J. Cao, Y. Deng, C. D. Hacon and M. Paun, *Two-step nilpotent monodromy of local systems on special varieties*, [arXiv:2603.14539](https://arxiv.org/abs/2603.14539) (version 2 of 7 April 2026); OpenAI's paper names its
Theorem A, equivalently Theorem 6.2. It also gives a counterexample to Theorem E of that version. We do not know whether the proof
of Theorem A there uses Theorem E; OpenAI's own proof does not.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here. The paper of Cao, Deng, Hacon and Paun was not opened; it is cited as
OpenAI's paper cites it.
