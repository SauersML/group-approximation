---
rg: 2
id: smooth-metric-is-known-from-one-boundary-patch-via-openai
kind: route
title: "OpenAI: smooth anisotropic uniqueness in the Calderon problem from one boundary patch"
target: smooth-metric-is-known-from-one-boundary-patch
requires: []
---
**By citation.** OpenAI, [*Smooth anisotropic uniqueness in the Calderón problem from one boundary patch*](https://github.com/openai/math/tree/main/preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026), 24 September 2026, Theorem 1.1 (Smooth anisotropic uniqueness from one patch).

- "The conclusion fixes every measured boundary point; it imposes no pointwise condition on the inaccessible boundary."
- "The boundary may have several components and the manifold may be nonorientable."
- The paper states the measurement as an operator from boundary values to functionals on boundary values; the form in the target is the same thing.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list has a [scope page](https://github.com/openai/math/blob/main/lean/docs/365.md) on Lean for the group of papers to which this one belongs, but that page names only one other paper of the group, and what is formalized is the theorem of that paper on conductivities that are bounded and measurable, not this theorem.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
