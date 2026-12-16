---
rg: 2
id: some-bounded-2-quasitrace-is-not-a-trace
kind: claim
title: "Some separable unital C*-algebra has a normalized 2-quasitrace and no tracial state"
---

**ESTABLISHED (2026-12-16)** by `quasitrace-not-a-trace-via-openai`.

There is a separable unital C*-algebra with a normalized 2-quasitrace and
without a tracial state. A normalized 2-quasitrace is bounded, and if it were
a trace it would be a tracial state. So some bounded 2-quasitrace is not a
trace.

**What it changes for us.** Problem I of Schafhauser, Tikuisis and White
(Kaplansky) has the answer no: `stw99-problem-i-quasitraces-are-traces` is
refuted. Through the equivalences on this graph, each of these concrete
algebras carries a 2-quasitrace that is not a trace: the full C*-algebra of
the free group `F_2`, the full C*-algebra of `PSL_2(Z)`, and the universal
C*-algebra of three projections. Some AW*-factor of type `II_1` is not a von
Neumann algebra. Bruce Blackadar and Mikael Rørdam give an exposition of the proof of OpenAI, with background, in [*On the OpenAI resolution of the quasitrace problem for C*-algebras*](https://arxiv.org/abs/2612.08292), arXiv 2612.08292v1, 4 December 2026. Their version has better constants. By their paper neither text exhibits a nonlinear quasitrace. For exact C*-algebras Haagerup's theorem stands: there every
2-quasitrace is a trace.
