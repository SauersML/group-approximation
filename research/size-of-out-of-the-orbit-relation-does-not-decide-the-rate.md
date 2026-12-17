---
rg: 2
id: size-of-out-of-the-orbit-relation-does-not-decide-the-rate
kind: claim
title: "How symmetric the orbits are does not decide what orbit equivalence costs: the outer automorphism group of the orbit relation can be trivial without any rate, and huge at no cost"
distinct_from:
  no-quantitative-orbit-equivalence-for-free-products: "That gives groups without a rate. This uses one of its examples, and one of Kida's, to rule out a natural principle for all groups."
---

**Status, 2026-12-16.** Proved in `size-of-out-does-not-decide-the-rate-proof`. Statement and proof were written by an AI agent. A second AI agent has read both line by line, compared the quoted theorems with the papers, and found them correct; its remarks are worked in. No human expert has checked it.

## The principle that was tested

For a free ergodic probability measure preserving action of a finitely generated group `G` let `R` be its orbit relation, `Aut(R)` the Polish group of its automorphisms, `[R]` the group of inner ones, and `Out(R) = Aut(R)/[R]`. While looking for a principle for all groups we guessed this rule, which has no source in the literature: orbit equivalence costs nothing, has one rate, or has no rate, according to whether `Out(R)` is compact, locally compact, or neither.

All actions here are free, ergodic and preserve a probability measure `μ`. A cocycle `α` is *`φ`-integrable* if for every `g` there is a `C` with `∫ φ(|α(g,x)|/C) dμ(x) < ∞`.

**Theorem.** *The rule fails in both directions.*

1. *For every finitely generated group `G = A * B` with `A`, `B` infinite there is an action of `G` with `Out(R) = {1}` such that for every nondecreasing unbounded `φ` another action of `G` has the same orbits, and no orbit equivalence between the two has a `φ`-integrable cocycle.*
2. *Let `G` be the extended mapping class group of a closed orientable surface of genus at least 3. Any two orbit equivalent actions of `G` have an orbit equivalence with bounded cocycles. But for the Bernoulli action of `G` on `[0,1]^G` there is no locally compact group topology on `Out(R)` for which `Aut(R) -> Out(R)` is continuous.*

The second half of 2 holds for the Bernoulli action of every infinite countable group. So a rule that asks for one action with a large `Out(R)` would not separate any two infinite groups.

That `Out(R)` is large for Bernoulli actions is known. A. Furman's survey ([arXiv:0901.0678](https://arxiv.org/abs/0901.0678), Section 4.2.6, with a reference to Gefter) says for groups with infinite conjugacy classes that the centralizer of the action embeds in `Out(R)`, and that for Bernoulli actions it contains `Aut([0,1])`. What is added here is the argument for every infinite group, and the step to "no locally compact topology".

## What it teaches

`Out(R)` measures the symmetry of the relation `R`. The cost is about something else: how many essentially different actions *of the given group `G`* have the orbit relation `R`. In 1 the relation has no symmetry, but very many `G`-actions generate it. In 2 it has a huge symmetry, but up to this symmetry and up to automorphisms of `G` only one `G`-action generates it. So a principle for all groups should speak about the self-couplings of `G`, not about `Out(R)`.
