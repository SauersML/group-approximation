---
rg: 2
id: nontrivial-markov-type-is-superreflexivity
kind: claim
title: "A real Banach space has Markov type p for some p > 1 if and only if it has an equivalent uniformly convex norm (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Nontrivial Markov Type Forces Superreflexivity*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Nontrivial-Markov-Type-Forces-Superreflexivity-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** A Banach space `X` has *Markov type* `p` if there is a constant `K` such that for every stationary reversible Markov chain `Z_0, Z_1, ...` on a finite set, every map `f` from this set to `X` and every `t >= 1`
`E ||f(Z_t) - f(Z_0)||^p <= K^p t E ||f(Z_1) - f(Z_0)||^p`. A real Banach space has Markov type `p` for some `p > 1` if and only if it is superreflexive, that is, has an equivalent uniformly convex norm.

**The question it answers.** A question of Naor. That superreflexive spaces have nontrivial Markov type was known (Naor, Peres, Schramm and Sheffield with Pisier's renorming theorem). The new direction is that nontrivial Markov type implies superreflexivity.

**What it gives us.** Markov type is a known tool that turns the speed of random walks on an amenable group into an upper bound for the compression of its embeddings in a Banach space. The theorem draws the border of this tool: among Banach spaces, with an exponent `p > 1` it reaches exactly
the superreflexive ones. For embeddings of groups into other Banach spaces, for instance into the nonreflexive spaces of Rademacher type 2 that James constructed, a bound of this kind needs another argument. (Markov type is also defined for metric spaces that are not Banach spaces; the theorem does not speak about them.)
