---
rg: 2
id: borsuk-partition-fails-from-dimension-nine
kind: claim
title: "In every dimension from nine on some compact set cannot be covered by d+1 sets of smaller diameter; in dimension nine it is the space of lines in four-space (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A nine-dimensional counterexample to Borsuk's covering assertion*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 7.1.

**Statement.** Let `X` be the set of the matrices `u u^T` for unit vectors `u` in `R^4`, in the nine-dimensional space of real symmetric 4 x 4 matrices of trace one with the Euclidean norm of matrices. Then `X` has diameter `sqrt(2)` and cannot be covered by ten sets of smaller diameter.
For every `d >= 9` some compact set of positive diameter in `R^d` cannot be covered by `d + 1` sets of smaller diameter.

**The question it answers.** Borsuk asked in 1933 whether `d + 1` sets always suffice. Kahn and Kalai found counterexamples in high dimension. After many improvements the smallest known dimension was 64 (Jenrich and Brouwer), and 63 by a public note of Grinsztajn that the paper cites.

**What it gives us.** A statement about orthogonality that needs no diameter: if the lines through 0 in `R^4` are covered by ten closed sets, then one of the sets contains two orthogonal lines. Indeed `||u u^T - v v^T||^2 = 2 - 2 (u·v)^2` is largest exactly for orthogonal lines, and a compact set without orthogonal
lines has smaller diameter. `X` is a single orbit of the group `O(4)`.

**What it leaves open.** The dimensions from 4 to 8. In dimension three the answer to Borsuk's question is yes.
