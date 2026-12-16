---
rg: 2
id: one-sample-matroid-prophet-inequality
kind: claim
title: "With one sample of each value, an online rule for any known finite matroid gets 2^-310 of the expected best weight, even if the order is chosen by someone who sees everything (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `M` be a known finite matroid on the set `E`. For every `e` in `E` let `S_e` and `V_e` be independent nonnegative random numbers with one common law `D_e`, all of them independent of each other, and let the expectation of `OPT(V)`, the largest total value of an independent set, be finite. There is one online rule, which does not know the laws `D_e`, with the following property. It gets all the samples `S_e` at the start. Then the elements arrive one by one
with their values `V_e`, and it must accept or refuse each at once and keep the accepted set independent. The order of arrival may be chosen by an adversary who knows the laws, all `S_e` and `V_e`, and all random choices of the rule. The expected total value of the accepted elements is at least `2^{-310}` times the expectation of `OPT(V)`.

**A secretary version.** Corollary 7.1 of the paper: let the weights be fixed and unknown and the order random. A rule that refuses a random first part gets at least `2^{-293}` of the best weight in expectation, even if an adversary who sees everything rearranges the rest. For the ordinary matroid secretary problem, where the whole order stays random, the paper itself points to three other preprints with much larger constants: H. Abdi, K. Banihashem, M. Hajiaghayi and D. Mittal, *On the strong matroid secretary conjecture and beyond* ([arXiv:2609.19118](https://arxiv.org/abs/2609.19118)), with 1/64 for known matroids; S. Singla, *The matroid secretary conjecture is true* ([arXiv:2609.14555](https://arxiv.org/abs/2609.14555)), with 1/4; and Z. Huang, *Settling the matroid secretary problem* ([arXiv:2609.30421](https://arxiv.org/abs/2609.30421)), with 1/e. We have not read them.

**The question it answers.** Whether one sample from each distribution gives a constant fraction for all matroids. For known distributions the fraction 1/2 is due to Kleinberg and Weinberg. With one sample a guarantee was known that loses a doubly logarithmic factor in the rank (Feldman, Svensson and Zenklusen). With a number of samples per element that grows with the matroid, every fraction below 1/4 was known, also against an adversary who sees everything (Fu and coauthors; later with a better number of samples Feldman, Svensson and Zenklusen). In another model, where the order does not depend on the samples, the values or the random choices of the rule, the paper names a one-sample guarantee of 1/2 (Abdi, Banihashem, Hajiaghayi and Mittal).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** A good constant and a fast rule: the paper claims no bound on the running time.
