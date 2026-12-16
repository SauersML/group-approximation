---
rg: 2
id: cat0-spaces-have-euclidean-sharp-fillings
kind: claim
title: "In a proper CAT(0) space every compactly supported integral cycle of dimension at least two has a filling no larger than the Euclidean ball whose boundary sphere has the same mass (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Sharp integral fillings in CAT(0) spaces*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** Let `X` be a proper CAT(0) space, `n >= 2`, and let `ω` be the volume of the unit ball in `R^{n+1}`. Every compactly supported integral `n`-current `T` with `∂T = 0` is the boundary of a
compactly supported integral `(n+1)`-current `S` with `M(S) <= M(T)^{(n+1)/n} / ((n+1)^{(n+1)/n} ω^{1/n})`, where `M` is the mass. The constant is optimal, and round spheres in Euclidean space attain it.

Consequence: in a complete simply connected Riemannian manifold of nonpositive sectional curvature and dimension `d >= 3`, a bounded domain with smooth boundary has at least as much boundary area as a Euclidean ball of the same volume.

**The question it answers.** The Euclidean Cartan--Hadamard conjecture (the case `d = 2` is classical). Kleiner proved it for `d = 3`, Croke for `d = 4`, and Chen, Ghomi and Wang for `d` from three to nine; see the paper. That CAT(0) spaces have fillings with the Euclidean
exponent and some constant is a theorem of Wenger.

**What it gives us.** For groups that act properly and cocompactly on a CAT(0) space upper bounds with the Euclidean exponent were known (Wenger), and a sharp constant does not survive a change of generators. So this gives no new invariant of groups. It is a
tool for proofs that need the exact constant in a fixed space.
