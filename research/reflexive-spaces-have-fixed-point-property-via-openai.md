---
rg: 2
id: reflexive-spaces-have-fixed-point-property-via-openai
kind: route
title: "OpenAI: nonexpansive maps in reflexive spaces have fixed points for the given norm"
target: reflexive-banach-spaces-have-fixed-point-property
requires: []
---
**By citation.** OpenAI, [*Fixed Points of Nonexpansive Maps in Reflexive Banach Spaces*](https://github.com/openai/math/tree/main/preprints/Fixed-Points-of-Nonexpansive-Maps-in-Reflexive-Banach-Spaces-September-24-2026), 24 September 2026.

- Theorem 1.1 is part 1: "Let X be a real reflexive Banach space, and let C in X be nonempty, norm closed, bounded, and convex. If
  F: C -> C satisfies ||F(a) - F(b)|| <= ||a - b|| (a, b in C), then F has a fixed point."
- Corollary 1.2 is part 2; it combines Theorem 1.1 with a theorem of Bruck on commuting families.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/328.md)): part 1, without separability; commuting families are not mentioned. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
