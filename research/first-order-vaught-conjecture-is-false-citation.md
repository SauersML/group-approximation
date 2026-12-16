---
rg: 2
id: first-order-vaught-conjecture-is-false-citation
kind: route
title: "Import the Lean proof of Ackerman, Freer and Knight that the first-order Vaught conjecture is false (not run by us)"
target: first-order-vaught-conjecture-is-false
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `GraphChallenge.independent_challenge : Statement` in [`comparator/GraphSolution.lean`](https://github.com/cameronfreer/vc-simpler/blob/5e67e88fe71fd8832ba5c23deeff1758cb90b9d5/comparator/GraphSolution.lean), with the statement in [`comparator/GraphChallenge.lean`](https://github.com/cameronfreer/vc-simpler/blob/5e67e88fe71fd8832ba5c23deeff1758cb90b9d5/comparator/GraphChallenge.lean) and the theorem `decidableFirstOrderCounterexample` in [`VCSimpler/FO/DecidableFirstOrderCounterexample.lean`](https://github.com/cameronfreer/vc-simpler/blob/5e67e88fe71fd8832ba5c23deeff1758cb90b9d5/VCSimpler/FO/DecidableFirstOrderCounterexample.lean), at commit `5e67e88fe71fd8832ba5c23deeff1758cb90b9d5`.

**From the Lean statement to the claim.** `Statement` says that there is a theory `T` in a language with one binary relation `adj` and no functions, with the following properties, in the order of the claim.

- *Point 1.* `NatModel T` is the type of all simple graphs on `ℕ` that satisfy `T`, and `iso T` is isomorphism of graphs. `#(Quotient (iso T)) = ℵ₁` counts the classes. By point 3 every model of `T` is infinite, so every countable model is isomorphic to one on `ℕ`.
- *Point 2.* The topology on `NatModel T` is the one induced by the truth values of all `adj i j`. The last clause says that every nonempty perfect set `P` in it contains `G ≠ H` that are isomorphic. `Perfect` means closed and without isolated points in `NatModel T`.
- *Point 3.* Every structure `V` with `V ⊨ T` is infinite and comes from a simple graph with `G.ediam = 3`.
- *Point 4.* `T.IsComplete`; `ComputablePred (consequences T)` is decidability of the set of codes of all sentences that follow from `T`; there is a set `A` of sentences with a computable set of codes, each of the form "for all, there exist", with the same models as `T`; and `T.CompleteType α` is countable for every finite `α`.
- *Point 5.* Every homomorphism `f` between nonempty models is the map of some elementary embedding.

**Vaught's conjecture.** `T` is complete, its language is countable, and it has uncountably many countable models up to isomorphism. By point 2 there is no nonempty perfect set of pairwise nonisomorphic ones.
