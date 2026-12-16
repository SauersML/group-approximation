---
rg: 2
id: wreath-hyperlinearity-does-not-depend-on-the-lamp
kind: claim
title: Whether A wr_(H/K) H is hyperlinear depends only on the pair (H, K), not on the nontrivial hyperlinear lamp group A
distinct_from:
  wreath-products-of-hyperlinear-are-hyperlinear: "That gives one direction and the cases where the answer is yes; this is the equivalence for every pair."
  binary-free-and-ordinary-coset-wreaths-share-hyperlinearity: "That is the equivalence for lamps of order two; this replaces them by any nontrivial hyperlinear lamp group."
---
Let `K` be a subgroup of a countable group `H`. The following are equivalent.

1. `A wr_(H/K) H` is hyperlinear for some nontrivial countable group `A`.
2. `A wr_(H/K) H` is hyperlinear for every countable hyperlinear group `A`.
3. `H *_K (K x Z)` is hyperlinear.

So the wreath products over the Kun--Thom pairs are not hyperlinear for any nontrivial lamp group, given
`kun-thom-wreath-family-is-not-hyperlinear`. For the equivalence with the double `H *_K H` and with relative embeddability of `L(K)` in `L(H)` see
`binary-free-and-ordinary-coset-wreaths-share-hyperlinearity`, on which the step from 1 to 3 rests. That node has no file in `research-reviews`; its step from
condition 3 to condition 5, the one used here, is checked in `research-reviews/wreath-lamp-independence-via-gaussian-limit.md`.

**What is new.** For lamps of order two this was on main. For lamps `Z` over one pair of Kun--Thom type, failure is Proposition 3.4 of Zeng
(https://arxiv.org/abs/2610.03424). A web search on 2026-12-15, mostly in abstracts and excerpts, did not find the general statement. For
soficity it would follow from a positive answer to Question 4.4 of Gao, Kunnawalkam Elayavalli and Patchell (https://arxiv.org/abs/2401.04945).
