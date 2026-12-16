---
rg: 2
id: no-percolation-at-criticality-cubic-lattice-via-openai
kind: route
title: "OpenAI: a self-contained proof for the cubic lattice"
target: no-percolation-at-criticality-on-the-cubic-lattice
requires: []
---
**By citation.** OpenAI, [*Critical bond and site percolation on the cubic lattice*](https://github.com/openai/math/tree/main/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026), 24 September 2026, Theorem 1.1.

> For nearest-neighbor Bernoulli bond percolation on Z^3, there is almost surely no infinite open cluster at the bond critical parameter. The
> same assertion holds for nearest-neighbor Bernoulli site percolation at the site critical parameter.

This is the target; the continuity is derived in the text after the theorem.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/213.md)): both parts. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
