---
rg: 2
id: sft-steinberg-stability-by-elementary-homology
kind: route
title: "Identify both kernels as Schur multipliers before applying homology stability"
target: sft-crossed-product-unstable-k2-injects-stably
requires: ["free-lattice-clean-stable-range"]
artifacts:
  - research/artifacts/total-collapse/stability70.md
  - research/artifacts/total-collapse/k2source70.md
  - research/artifacts/total-collapse/rww70-audit.md
---

By [[free-lattice-clean-stable-range]] the algebra has Bass stable rank one, and even the nonminimal bound of two would suffice. See stability70 for the checked literature inputs. Voronetsky Theorem 2 applied over the coefficient field gives centrality, and the paragraph after its proof gives universality for n≥5. Van der Kallen, Homology stability for linear groups, Convention 2.2 and Theorem 4.11, applies to unital associative rings and to elementary homology, with sdim=1. In degree two this gives isomorphisms for n≥5. Naturality of the universal lift identifies these with stabilization on the kernels. No step requires commutativity or a finite algebra over the center. The other reports record independent approaches and their limits. The remaining issue in [[sft-crossed-product-stable-k2-is-finitely-generated]] is independent.
