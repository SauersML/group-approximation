---
rg: 2
id: op-limit-cycles-uniformly-bounded-by-degree
kind: claim
root: true
title: For every d there is a finite B(d) bounding the number of limit cycles of every real planar polynomial vector field of degree at most d
distinct_from:
  op-quadratic-hilbert-number-is-four: that is the exact value for degree at most two only; this is finiteness, with no value, for every degree
---
**Statement.** For each integer d >= 1 there is a finite integer B(d) such that every vector field x' = P(x,y), y' = Q(x,y), with P, Q real polynomials of total degree at most d, has at most B(d) limit cycles in the whole plane. A limit cycle is the image of a nonconstant periodic solution that has an open neighbourhood meeting no other such image. Images are counted once, without multiplicity. No genericity, hyperbolicity or stability is assumed. Writing H(d) for the supremum of the count, the claim is H(d) < infinity for every d. This is the uniform boundedness part of the second half of Hilbert's sixteenth problem.

**Status, checked 2026-12-15: a complete proof is claimed, and it is not independently verified.** This node therefore has no route.

- Claimed proof: OpenAI, *Uniform bounds for planar polynomial limit cycles*, dated 2026-09-24, released 2026-10-06, 160 pages, Theorem 1.1. https://github.com/openai/math/tree/main/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026 . The theorem is the statement above. The bound is not effective: no value of B(d) is given for any d. The repository history shows no revision since release.
- The Lean code released with it proves a different theorem: a classical Lienard system x' = y - F(x), y' = -x with deg F <= 5 has at most two limit cycles. It does not cover this claim.
- An outside AI-assisted reading reports 74 steps re-derived, 15 asserted without argument, 64 that could not be checked and no error found, and says itself that it is not a verification. https://atensecurity.com/blog/rechecking-an-ai-generated-proof/ (2026-11-30).
- A December 2026 paper on cubic systems says that the proof "remains to be independently verified". https://arxiv.org/abs/2612.15971
- We found no reported gap, no withdrawal and no expert endorsement. We have not checked the proof ourselves.

**Individual finiteness is a different statement.** It says that each fixed field has finitely many limit cycles, with no uniformity. It was published by Ilyashenko (1991) and Ecalle (1992). Yeung, *Dulac's Theorem Revisited* (2025), https://doi.org/10.1007/s12346-025-01220-2 , gives evidence of a gap in Ilyashenko's 1991 argument.

**Related results, read at the level of abstract or introduction only.** H(n) >= floor(n/12)^4 for n >= 24 (Lundberg, https://arxiv.org/abs/2612.01169 ), so no cubic bound in the degree can hold if that preprint is right. H(3) >= 25 ( https://arxiv.org/abs/2612.15971 ).
