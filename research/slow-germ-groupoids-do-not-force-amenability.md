---
rg: 2
id: slow-germ-groupoids-do-not-force-amenability
kind: claim
title: "A group that is not amenable can act faithfully on a Cantor set so that its groupoid of germs has polynomial growth and polynomial complexity (a question of Nekrashevych, 2015)"
distinct_from:
  contracting-group-that-is-not-amenable: "That gives the group. This draws a consequence for its groupoid of germs, with a published proposition."
---

**The question.** Let a finitely generated group act on a compact space. The *germ* of a group element at a point is what the element does in a small neighbourhood of the point. The germs form a groupoid. Its *growth* counts how many germs at one point are given by words of length `r`. Its *complexity* counts how many different pictures one can see from a point if one looks `r` steps far. Nekrashevych, *Growth of etale groupoids and simple algebras* ([arXiv:1501.00722v1](https://arxiv.org/abs/1501.00722v1), p. 3):

> "it would be interesting to know if there exists a non-amenable (e.g., free) group acting faithfully on a compact topological space so that the corresponding groupoid of germs has sub-exponential growth and sub-exponential complexity functions."

**Answer.** Yes. For the finitely generated group `G` of `contracting-group-that-is-not-amenable`, acting on the space of infinite words, both functions are at most polynomial.

**What it means.** The groupoid of germs can be small in both ways, and even amenable, while the group is not amenable. What the groupoid does not see are the elements that are trivial near a given point.

**What is not claimed.** The group contains no nonabelian free subgroup, so nothing is said about free groups. Growth alone was known to be no obstacle to exotic behaviour: Elek and Monod ([arXiv:1201.0257](https://arxiv.org/abs/1201.0257)) found a nonabelian free group inside the topological full group of a free minimal action of `Z^2` on a Cantor set, and there the growth is at most quadratic. We did not compute the complexity of their example.

**Status.** Proved in `slow-germ-groupoids-do-not-force-amenability-proof`: a proposition of the paper that asks the question, together with `contracting-group-that-is-not-amenable`. One AI agent of the project who had not seen it before found it correct; a remark on a misprint was added after that. No human expert has read it. One web search on 16 December 2026 found no earlier answer.
