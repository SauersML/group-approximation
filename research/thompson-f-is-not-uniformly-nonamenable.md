---
rg: 2
id: thompson-f-is-not-uniformly-nonamenable
kind: claim
title: Thompson's group F is not amenable, but it is not uniformly nonamenable either
distinct_from:
  thompson-f-is-not-amenable: that says that every finite generating set has a positive Cheeger constant; this says that these constants have no common positive lower bound.
---

**ESTABLISHED (2026-12-15)** by `thompson-f-not-uniformly-nonamenable-proof`. The nonamenability of `F` is OpenAI's theorem, a preprint with a Lean proof.

For every `k >= 2` there are generating sets `Z_n` of Thompson's group `F` with `k` elements whose Cheeger constants (inner vertex boundary) tend to 0. Equally, the norms of the simple random walks on
`F` with steps in `Z_n` and inverses tend to 1. So the uniform Folner constant of Arzhantseva, Burillo, Lustig, Reeves, Short and Ventura
(*Uniform non-amenability*, Adv. Math. 197 (2005)) is 0 for `F`, although `F` is not amenable (`thompson-f-is-not-amenable`).
That a group with an amenable limit is not uniformly nonamenable is a known principle: the same paper, Section 13, and Bartholdi and Erschler, arXiv:1301.4669, Section 7.1.

**Reading.** No argument can prove nonamenability of `F` with a constant that does not depend on the generating set. Numerical work on cogrowth or return probabilities can look as amenable as one
likes, for a badly chosen generating pair. For a well chosen sequence the opposite happens: `thompson-f-is-k-free-like`.
