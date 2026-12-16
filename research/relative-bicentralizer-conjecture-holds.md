---
rg: 2
id: relative-bicentralizer-conjecture-holds
kind: claim
title: "For an expected inclusion N in M of von Neumann algebras with separable preduals, N has an expected amenable subalgebra with the same commutant in the continuous core of M (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Expected amenable subalgebras preserving core commutants*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Expected-amenable-subalgebras-preserving-core-commutants-September-23-2026/Expected-amenable-subalgebras-preserving-core-commutants-September-23-2026.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `N ⊂ M` be a unital inclusion of von Neumann algebras with separable preduals and with a faithful normal conditional expectation from `M` onto `N`. Then `N` has a unital amenable (that is,
injective) von Neumann subalgebra `P`, also the image of a faithful normal conditional expectation from `N`, such that `P' ∩ c(M) = N' ∩ c(M)`. Here `c(M)` is the continuous core of `M`.

**The question it answers.** Marrakchi's relative bicentralizer conjecture, which is equivalent to this statement for separable preduals (a theorem of Marrakchi that the paper cites). The absolute case for factors of type III_1 had been announced by Houdayer and Marrakchi; it is entered as `connes-bicentralizer-problem-has-a-positive-answer`. Independently and by a different method Shuoxing Zhou ([arXiv 2611.24787](https://arxiv.org/abs/2611.24787), version 1 of 18 November 2026, Corollary C) proved the relative conjecture for countably decomposable von Neumann algebras, without assuming separable preduals (a preprint).

**What it gives us.** A tool for algebras without a trace, for instance those of non-singular actions of our groups: `N` contains an amenable algebra `P` such that an
element of the core of `M` commutes with `P` exactly when it commutes with `N`. For commutants inside `M` instead of the core, Popa proved this for irreducible expected
inclusions with `N` a factor of type II, and Marrakchi for general expected inclusions (both cited in the paper). We have no page yet that needs the general form.
