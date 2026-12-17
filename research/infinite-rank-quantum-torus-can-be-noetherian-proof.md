---
rg: 2
id: infinite-rank-quantum-torus-can-be-noetherian-proof
kind: route
title: Proof that the generic twisted group algebra of a free abelian group of infinite rank is Noetherian, by simple modules that stay simple when a variable is added
target: infinite-rank-quantum-torus-can-be-noetherian
requires: []
---
The complete proof is on the page of the claim, `infinite-rank-quantum-torus-can-be-noetherian`, under "Proof of the theorem". In short:

1. An element `a ≠ 0` uses finitely many variables and finitely many parameters. Over the field that these generate, the other parameters are still independent.
2. In finite rank the ring is hereditary and Noetherian (McConnell and Pettit). So the quotient by the right ideal of `a` has a finite length `l`.
3. When a variable is added, each simple factor stays simple: the new module is a sum of twisted copies of the old one, and no two of them are isomorphic. This is seen by comparing leading terms in a field of Hahn series.
4. So the length is `l` for every finite number of variables, and at most `l` for infinitely many.
