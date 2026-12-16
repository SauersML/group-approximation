---
rg: 2
id: generalized-abundance-nef-adjoint-divisors-citation
kind: route
title: "Citation of OpenAI, Numerical Semiampleness of Nef Adjoint Divisors, main theorem and its corollary (projective pairs)"
target: generalized-abundance-nef-adjoint-divisors
requires:
  - log-abundance-holds-in-characteristic-zero
  - log-abundance-on-compact-kahler-spaces
  - minimal-models-for-generalized-lc-rational-pairs
  - orbifold-iitaka-subadditivity-holds
---

**By citation.** OpenAI, [*Numerical Semiampleness of Nef Adjoint Divisors*](https://github.com/openai/math/tree/main/preprints/Numerical-Semiampleness-of-Nef-Adjoint-Divisors-October-3-2026), 3 October 2026, main theorem and its corollary (projective pairs).
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Numerical-Semiampleness-of-Nef-Adjoint-Divisors-October-3-2026/paper.pdf

Also: OpenAI, [*Numerical semiampleness of nef adjoint classes on compact Kähler manifolds*](https://github.com/openai/math/tree/main/preprints/Numerical-semiampleness-of-nef-adjoint-classes-on-compact-Kahler-manifolds-October-6-2026), 6 October 2026, main theorem (compact Kähler manifolds).
PDF at the same commit: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Numerical-semiampleness-of-nef-adjoint-classes-on-compact-Kahler-manifolds-October-6-2026/numerical-generalized-abundance.pdf

**Statement used.** The target is the main theorem and its corollary in the first paper and the main theorem of the second. The first paper takes `log-abundance-holds-in-characteristic-zero` as an input, with results on moving jets and Frobenius from the same source, and the terminating program of the paper behind `minimal-models-for-generalized-lc-rational-pairs` (Theorem 1.1 and Section 3.3 there), with Q-factorial generalized klt models. The second one takes the positive-part theorem of the first (Proposition 8.1 there) as an input. It also uses the ordinary divisorial decomposition from *Log abundance for compact Kähler spaces under logarithmic Iitaka subadditivity* (6 October 2026), the paper behind `log-abundance-on-compact-kahler-spaces`; the decomposition is Theorem 2.13 there and the second theorem on that page. That paper assumes logarithmic Iitaka subadditivity; the second paper takes it from Corollary 6.2 of *Orbifold and logarithmic Iitaka subadditivity* (26 September 2026), which is part 2 of `orbifold-iitaka-subadditivity-holds`.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The repository lists no Lean proof for it.

**What we checked.** The statements and the introductions, in the LaTeX source. The proofs were not read here. The second paper is read in its edition of 6 October 2026, the latest one.

**Credit, as the papers give it.** Lazić and Peternell formulated the conjecture; they proved it for surfaces, and for threefolds when `K_X + B` has positive numerical dimension. Chaudhuri proved further cases with a Cartier divisor `M`. For `M = 0` the theorem is equivalent to abundance for klt pairs, by a theorem of Fukuda.
