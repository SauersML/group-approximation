---
rg: 2
id: triangular-lattice-with-rare-holes-has-cardys-formula
kind: claim
title: "The triangular lattice with rare periodic holes has Cardy's formula at its own critical density"
---

**Status (17 December 2026).** AI proof, written out in `triangular-lattice-with-rare-holes-proof`.

- *Which models.* The triangular lattice without a periodic pattern of holes that is symmetric under a turn by 120 degrees, with one and the same probability, the critical one, for all remaining points, if the holes are far enough apart.
- *How far* is not explicit. The proof shows that a distance exists and gives no number, so no lattice named in advance is settled. Sites of the square lattice stay open.
- *Who has read it.* One AI agent has read all of it, found gaps, and accepts the repaired proof. No human expert has read it.
- *Inputs from other pages here:* the method and several lemmas of `critical-percolation-near-a-solved-lattice-is-universal`, and through it the list of decay rates in `stretching-is-the-only-marginal-mode-of-the-four-arm-chain`. Both are AI proofs.
- *Is it new?* A search on 17 December 2026 (arXiv, Zenodo, zbMATH, GitHub, OpenAI's list, web) found no earlier result for periodic holes. MathOverflow and OpenAlex were not searched.

**In plain words.** Take the triangular lattice and remove points far apart from each other in a regular pattern, one in each large cell. This is a new lattice. Its critical density is a little larger than 1/2, and nobody has a formula for it. Colour each remaining point black with exactly this density, all points alike. The claim: if the holes are far enough apart, the picture from far away is the same as for the full triangular lattice.

**Setting.** `T` is the triangular lattice with spacing 1. `D_0` is a finite set of vertices, not empty, symmetric under the rotation by 120 degrees around the vertex 0. For a whole number `L` let `Lambda_L = L T` and `D = D_0 + Lambda_L`. The graph `T_L` is `T` without the vertices in `D`. `p_c(L)` is the critical density of site percolation on `T_L`, every vertex black with the same probability.

**Statement.** There is `L_0`, depending on `D_0`, such that for every `L >= L_0` critical site percolation on `T_L`, with density `p_c(L)`, has Cardy's formula for every Jordan domain with four marked points, without any change of coordinates. Also `c L^(-2) <= p_c(L) - 1/2 <= C L^(-2)` with constants `c, C > 0` that depend on `D_0` only.

**Why it matters.** This is the statement of Langlands, Pouliot and Saint-Aubin for lattices in the usual sense: one graph, one density for all vertices, the critical one. For these graphs neither the critical density nor any exact identity is known to us. As for all models with Cardy's formula and box crossing, SLE(6), CLE(6) and the arm exponents follow.

**What it does not say.** `L_0` is not explicit, so no single `L` is named.

**Related work.** Van den Berg and Nolin, [arXiv:1810.08181](https://arxiv.org/abs/1810.08181): random holes near criticality leave connection probabilities at the same order of magnitude; no limit is claimed. More neighbours are listed in `critical-percolation-near-a-solved-lattice-is-universal`.

**The idea.** One hole changes the crossing probability of a domain of size `R` by about `R^(-5/4)`, and there are `(R/L)^2` holes. The shift of the density, of order `L^(-2)`, cancels the main part. Of the rest, a stretching of the plane would come next, and the symmetry forbids it. What remains adds up to at most `(L^(-5/4+k) + L^(-c)) (L/R)^(z')`, the second part from holes near the boundary. This is small on all scales if `L` is large, and tends to 0 as `R` grows.
