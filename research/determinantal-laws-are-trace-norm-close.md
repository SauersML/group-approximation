---
rg: 2
id: determinantal-laws-are-trace-norm-close
kind: claim
title: "Two determinantal measures can be coupled so that they differ at each point with probability at most |Q - Q'|(x,x), also invariantly under any group"
---

**ESTABLISHED** by `determinantal-laws-are-trace-norm-close-proof`.

**In plain words.** A determinantal measure is a random set described by a matrix. If two matrices are close, are the two random sets close, in the sense that one can draw both together and they rarely differ? Yes, with the best constant that one can hope for: the expected number of points where they differ is at most the sum of the absolute values of the eigenvalues of the difference of the matrices.

**Theorem.** Let `Q, Q'` be operators on `l^2(W)`, `W` countable, with `0 <= Q, Q' <= 1`. There is a coupling `(A, B)` of `P^Q` and `P^(Q')` such that for every point `x` of `W`

    P(x is in exactly one of A, B) <= |Q - Q'|(x,x),       |T| = (T* T)^(1/2).

If `G` acts on `W`, possibly with signs, as in `ordered-determinantal-laws-couple-invariantly`, and `Q, Q'` commute with `G`, then the coupling can be chosen `G`-invariant.

In particular:

1. *Finite sets.* The Wasserstein distance of `P^Q` and `P^(Q')` for the Hamming distance is at most the trace norm `||Q - Q'||_1`. There is equality if `Q <= Q'`.
2. *Countable groups.* For `W = G` a countable group and `||T||_1 = tau(|T|)` with the canonical trace, `dbar(P^Q, P^(Q')) <= ||Q - Q'||_1`, where `dbar` is the least probability, over invariant couplings, that the two sets differ at the unit element.

**The question.** R. Lyons and A. Thom (arXiv:1402.0969) prove `dbar(P^Q, P^(Q')) <= 6 * 3^(2/3) ||Q - Q'||_1^(1/3)` for sofic groups. For commuting `Q` and `Q'` they state the bound above for all groups; for abelian groups it is due to Lyons and Steif. They write: "Numerical calculation suggests that the inequality `dbar(P^Q, P^(Q')) <= ||Q - Q'||_1` always holds, even for finite matrices without any invariance." R. Lyons repeats in *Determinantal probability: basic properties and conjectures* (arXiv:1406.2707):
"We do not know whether this inequality always holds." It does, and the group need not be sofic.

**What was known.** For finite sets the proof is a few lines once one goes along the segment from `Q` to `Q'`; it needs only that `Q <= Q'` implies stochastic domination, also when `Q` and `Q'` do not commute (Lyons; Borcea, Branden and Liggett). Bounds of this kind for the *number* of points are in the literature (quoted as Lemma 3.1 in arXiv:2508.21274). Other bounds between determinantal laws in Wasserstein distance are in arXiv:2504.08971 and, for nested projections and for kernels with the same eigenvectors, in arXiv:2011.00822. We found no earlier statement of the theorem.
