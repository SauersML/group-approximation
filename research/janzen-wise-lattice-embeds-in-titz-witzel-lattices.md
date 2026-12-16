---
rg: 2
id: janzen-wise-lattice-embeds-in-titz-witzel-lattices
kind: claim
title: The Janzen-Wise lattice embeds, up to index four, in each of the four Titz Mite-Witzel lattices with q = 3
distinct_from:
  radu-bmw-lattice-embeds-in-titz-witzel-kernel: that is the case q = 2, with Radu's lattice; this is the case q = 3, with the lattice of Janzen and Wise.
---

**Literature input.** T. Titz Mite and S. Witzel, *Non-residually finite C2-tilde-lattices*, https://arxiv.org/abs/2509.05054v2. Let

```text
Gamma_JW = < a,b,x,y | a x a y,  a x^-1 b y^-1,  a y^-1 b^-1 x^-1,  b x b^-1 y^-1 >.
```

1. (Example 3.7, Proposition 3.8) `Gamma_JW` acts simply transitively on the vertices of a product of two 4-regular trees. It is an extension of `pi_1(S_JW)` by a group of order 4, where `S_JW` is a finite square complex with four vertices.
   So `pi_1(S_JW)` is a subgroup of index 4 in `Gamma_JW`.
2. (Section 4.4 and Appendix A) For `k = 1,2,3,4` the complex `Y_k^3` contains a subdivision of `S_JW` as a subcomplex, and by Lemma 2.2 (local convexity) `pi_1(S_JW)` embeds in `Gamma_k^3 = pi_1(Y_k^3)`.
3. (Theorem A and the remarks after Corollary B) The finite residual of `Gamma_k^3` has index 4 for `k = 1,2` and index 8 for `k = 3,4`. By Corollary B it is simple.

**Trust.** The source is a preprint without a journal reference on arXiv. The indices in item 3 are found there with a computer. Corollary B is deduced together with Theorem A of Lecureux and Witzel, https://arxiv.org/abs/2605.06163, another preprint.
