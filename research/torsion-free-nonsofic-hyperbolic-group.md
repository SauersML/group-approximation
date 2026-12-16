---
rg: 2
id: torsion-free-nonsofic-hyperbolic-group
kind: claim
title: "Sandhu--Thom: a finite locally CAT(-1) triangle complex has a torsion-free word-hyperbolic fundamental group that is not sofic"
distinct_from:
  nonsofic-hyperbolic-group: that asks for any nonsofic hyperbolic group; this is the full statement of the preprint, which adds torsion-freeness and a finite two-dimensional locally CAT(-1) classifying space
  torsion-free-non-residually-finite-hyperbolic-group: that asks only for failure of residual finiteness, which is weaker because residually finite groups are sofic
---

There is a finite connected triangle complex `K` with a locally CAT(-1) metric such that `G = pi_1(K)` is torsion-free,
word-hyperbolic and not sofic.

This is Theorem A of Harjas Sandhu and Andreas Thom, *An example of a non-sofic hyperbolic group*, arXiv:2610.24836v1
(17 October 2026), https://arxiv.org/abs/2610.24836. Preprint, not refereed. No formal proof of this theorem was
found (checked 2026-12-15). Route: `nonsofic-hyperbolic-via-sandhu-thom`.

**Credit.** The paper says that the construction is AI-generated, obtained by Sandhu, and built on OpenAI's torsion-free
hyperbolic group that is not residually finite (23 September 2026). Douglas and Mghirbi, *Non-soficity of OpenAI's torsion-free hyperbolic
group*, https://github.com/Apsiape/hyperbolic-group-not-sofic, gave an independent AI-assisted proof of nonsoficity for a different
group, OpenAI's own. They report a Lean 4 proof that some torsion-free word-hyperbolic group is not sofic; it does not cover this
complex `K`.

**What else the source gives.** `K` is a finite two-dimensional classifying space for `G`. The presentation is explicit,
with fewer than `4 * 10^132` generators and `6 * 10^149` relations. `G` has no proper cocompact action on a CAT(0) cube
complex, by Agol and Haglund--Wise. Corollary B: some nontrivial torsion-free word-hyperbolic group has no nontrivial
sofic quotient.

**What it does not give.** Nothing is said about hyperlinearity of `G`. The rank argument uses that the assigned matrices are
permutation matrices, so it does not pass to unitary matrices as it stands.
