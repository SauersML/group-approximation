---
rg: 2
id: some-pd4-group-is-not-a-4-manifold-group
kind: claim
title: "Some finitely presented Poincaré duality group of dimension 4 with a finite classifying space is not the fundamental group of a closed aspherical 4-manifold (OpenAI)"
distinct_from:
  every-pd3-group-is-a-3-manifold-group: "that is the same question in dimension three, which this example does not touch."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A PD4 group without an aspherical manifold model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-PD4-group-without-an-aspherical-manifold-model-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** There is a finitely presented group `G` with a finite aspherical oriented Poincaré complex of dimension four as classifying space, so that `H^i(G; ZG) = 0` for `i ≠ 4` and
`H^4(G; ZG) = Z` with trivial action, and no closed aspherical topological 4-manifold has fundamental group `G`. The word aspherical
matters: every finitely presented group is the fundamental group of some closed 4-manifold.

**The question it answers.** Wall asked whether every integral Poincaré duality group is the fundamental group of a closed aspherical manifold. Davis gave examples that are not finitely
presented, in every dimension from four on. The question remained for finitely presented groups, and the paper says that no counterexample was known. The answer is no in dimension four.

**What it gives us.** In dimension four, algebraic duality does not make a manifold. So the positive answer that `every-pd3-group-is-a-3-manifold-group` asks for in dimension three cannot come from a principle that works in all dimensions; it has to use something that fails in dimension four.

**What it leaves open.** Dimension three, and dimensions five and higher. The paper does not claim a counterexample in every dimension.
