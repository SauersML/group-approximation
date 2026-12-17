---
rg: 2
id: gem-bounded-rank-finite-list-generates-proof
kind: route
title: In the limit the relation values generate a dense subgroup after finitely many steps, and one more step is normalized by everything
target: gem-bounded-rank-finite-list-generates
requires: []
---

The complete proof of the Theorem is written on the page of the claim, under "Proof, step 1" and "Proof, step 2". In short:

1. **One simple group.** If no finite list works, take the limit of the counterexamples. It lies in one simple algebraic group `H`. A finitely generated
   linear group is residually finite, so the relation values are not all trivial there. Their list grows until it generates a dense subgroup of `H`.
   By a theorem of Larsen and Pink, one step later the finite group generated is, up to its derived group, the fixed group of a Frobenius map `F`. This `F`
   also fixes the generators themselves, because it fixes elements and their conjugates by the generators. So the list generates everything.
2. **Many factors.** One more step separates any two factors, by the same trick with conjugates.

Quoted from the literature: Malcev; Jordan and Schur; Breuillard--Green--Guralnick--Tao, arXiv:1309.1975, Proposition 5.4; Larsen--Pink, J. Amer. Math.
Soc. 24 (2011), Theorem 0.6. The corollary on width on the claim page is not part of this route.
