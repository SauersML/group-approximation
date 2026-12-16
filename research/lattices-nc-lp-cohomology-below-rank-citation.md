---
rg: 2
id: lattices-nc-lp-cohomology-below-rank-citation
kind: route
title: Import Theorem 1.9 of Bader's ICM 2026 article
target: lattices-nc-lp-cohomology-below-rank
requires: []
---
Citation import, at statement level. The web version of the article was read in full on 2026-12-15, and Sections 1, 2.2 to 2.4, 3 and 5 of
arXiv:2609.24951v2 on the same day. In arXiv:2511.20192v4 only the passages on this theorem and on stability were read.

Verbatim (Theorem 1.9 of the article): "Let Γ be a lattice in a simple Lie group G of rank r, and M a von Neumann algebra. Then for j ≤ r−1 and
1 ≤ p < ∞, for every linear isometric action of Γ on L^p(M) the inclusion L^p(M)^Γ ↪ L^p(M) induces isomorphisms
H^j(Γ, L^p(M)^Γ) ≅ H^j(Γ, L^p(M))."

The sketch for `1 < p < ∞` has two parts.
1. Theorem 3.4 there, verbatim: "If a superreflexive Banach space V satisfies Conjecture 3.2, then it also satisfies Conjecture 1.3." Conjecture 3.2:
   for an isometric representation of `G` on a superreflexive `V` with `V^G = 0`, every standard rank 1 subgroup of `G` acts without almost invariant
   vectors. Conjecture 1.3: `H^j(Γ, V) = 0` for `j < r` and every isometric representation of `Γ` on `V` with `V^Γ = 0`. The proof is by induction on the rank over the Levi subgroups, using the opposition complex of the Tits building.
2. Proposition 3.3 there: noncommutative `L^p` spaces satisfy that hypothesis, by comparison with the unitary case.
   The article cites Olivier (Proc. AMS 140, 2012) and Bader-Furman-Gelander-Monod (Acta Math. 198, 2007).
