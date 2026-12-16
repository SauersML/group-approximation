---
rg: 2
id: quadratic-dehn-markov-undecidability-proof
kind: route
title: "Search over the unknown sizes: a collapsed group is trivial for every size, so a wrong size can never lie"
target: no-markov-property-is-decidable-at-quadratic-dehn-function
requires:
  - quadratic-dehn-function-collapse-family
  - killing-one-word-collapses-a-rel-hyperbolic-overgroup
---

Fix `d ≥ 2`. Take the presentations `P(e, p)` of groups `H(e, p)` with the generator `a` from
`quadratic-dehn-function-collapse-family`, and the construction `D(Γ, c)` from
`killing-one-word-collapses-a-rel-hyperbolic-overgroup`. Let `c = a`.

**Part 3.** Suppose that an algorithm decides `P` on `𝒬_d`, and let `A_+` and `A_-` be as in the definition. Put

    E(e, p) = D(H(e, p) * A_-, c) * A_+ .

A finite presentation of it is computable from `e` and `p`.

- *`φ_e(0)` halts.* Then `c = 1` in `H(e, p)` for every `p`. So `E(e, p)` is isomorphic to `A_+` for every `p`. It lies in
  `𝒬_d` and has `P`. The algorithm says "yes" for every `p`.
- *`φ_e(0)` does not halt.* Then for some `p` the group `H(e, p)` has Dehn function at most `K n^2`, and `c ≠ 1` in it. The
  class `𝒬_d` is closed under free products and under relative hyperbolicity, as shown in
  `killing-one-word-collapses-a-rel-hyperbolic-overgroup`. So `E(e, p)` lies in `𝒬_d`. It contains `A_-`, so it does not have
  `P`. The algorithm says "no" for this `p`.

Run the algorithm on `E(e, 1), E(e, 2), …` in parallel. For groups outside `𝒬_d` it may give any answer or none. But if it
says "no" for some `p`, then `φ_e(0)` does not halt, because in the halting case all these groups are in `𝒬_d` and have `P`.
And if `φ_e(0)` does not halt, then "no" does appear. So the set of machines that do not halt would be recursively
enumerable, which is false.

**Parts 1 and 2.** Being trivial is a Markov property of `𝒬_d`, with `A_+ = 1` and `A_- = Z`. An algorithm for the word
problem on `𝒬_d` would decide whether all generators are trivial.

**The constant.** Suppose an algorithm finds `K` for each presentation of a group in `𝒬_d`. A generator `y` is trivial if and
only if it is a product of at most `K` conjugates of relators. Such a product can be found with conjugating words of length
at most `1 + ρK`, where `ρ` is the maximal length of a relator, from a van Kampen diagram with at most `K` faces. So Part 1
would be decidable.

**No host.** Let `Q` be a finitely generated group with solvable word problem that contains a copy of every group in `𝒬_d`.
For all `e`, search for a number `p` and a map from the generators of `D(H(e, p), c)` to `Q` that respects the relators and
is not trivial. This search is possible, since the word problem of `Q` is solvable. If `φ_e(0)` halts, all these groups are
trivial and nothing is found. If it does not halt, then for some `p` the group is nontrivial and lies in `𝒬_d`, and an
embedding in `Q` is found. Again the machines that do not halt would be recursively enumerable. A finitely presented simple
group has solvable word problem (Kuznetsov).

**Fixing the constant.** Let a presentation have Dehn function at most `C n^2`, and let `d > 2`. Choose `L` with
`L^(d-2) ≥ C`. Add as relators all words of length at most `L` that are trivial in the group. This changes the presentation,
not the group. A trivial word of length `n ≤ L` now has area at most `1`. For `n > L` the area is at most `C n^2 ≤ n^d`. With
"No host" this proves the consequence.

**The case `d < 2`.** A finitely presented group with Dehn function at most `K n^d`, `d < 2`, is hyperbolic (Gromov; proofs
by Olshanskii, Bowditch and Papasoglu). A hyperbolic group has a finite presentation for which Dehn's algorithm works, and
this can be found and checked by a search from any finite presentation (Papasoglu, *An algorithm detecting hyperbolicity*).
It solves the word problem.

**The examples.** `F_2` embeds in no group that is finite, abelian, nilpotent, solvable or amenable. `Z/2` embeds in no free
or torsion-free group, `Z^2` in no hyperbolic group, and `T` in no residually finite group, since it is infinite, simple and
finitely presented. Finitely generated linear groups are residually finite (Malcev). The trivial group has all these
properties. All four groups have Dehn function at most `K n^2`.
