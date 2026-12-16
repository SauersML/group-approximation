---
rg: 2
id: no-markov-property-is-decidable-at-quadratic-dehn-function
kind: claim
title: "Given Wagner's construction (arXiv:2509.17841): no Markov property, not even being trivial, is decidable for finitely presented groups with quadratic Dehn function, while below exponent two these are the hyperbolic groups"
distinct_from:
  polynomial-dehn-fp-groups-have-nonuniform-word-problem: that is the uniform word problem for Dehn exponent 18; this reaches exponent 2, which is optimal, and covers all Markov properties.
  adian-rabin-exponent-ten: that is the same statement for exponents at least 10, from published theorems only.
---

**ESTABLISHED (2026-12-16), given hypothesis W of `quadratic-dehn-function-collapse-family`.** Hypothesis W consists of three
places in F. Wagner's preprint [arXiv:2509.17841](https://arxiv.org/abs/2509.17841): Theorem 1.2 (the embedding with small
Dehn function), Lemma 12.3 (which map is the embedding), and Lemma 12.1 (words that the machine accepts are trivial in the
group), for the presentation that is written down in his Sections 5 to 7. The statement of Theorem 1.2 alone would not be
enough. The proof is `quadratic-dehn-markov-undecidability-proof`. For exponents `d ≥ 10` the statement needs no preprint
(`adian-rabin-exponent-ten`).

For a real number `d` let `𝒬_d` be the class of finitely presented groups with Dehn function at most `K n^d` for some `K`.
The input of a decision problem on `𝒬_d` is a finite presentation of a group in `𝒬_d`. The exponent is promised, the constant
`K` is not given.

**Theorem.** Let `d ≥ 2`. No algorithm decides, for finite presentations of groups in `𝒬_d`,

1. whether the group is trivial;
2. whether a given word is trivial in it;
3. whether it has `P`, for any Markov property `P` of `𝒬_d`: some group in `𝒬_d` has `P`, and some group in `𝒬_d` embeds in
   no group in `𝒬_d` that has `P`.

**The other side.** For `d < 2` the class `𝒬_d` consists of hyperbolic groups (Gromov). There all of 1 and 2 is decidable:
one searches for a presentation with Dehn's algorithm. So the border is exactly the exponent two.

**Examples for 3.** Finite, abelian, nilpotent, solvable, amenable, free, torsion-free, hyperbolic, residually finite,
linear. As the group that is excluded one can take `F_2`, `Z/2`, `Z^2`, or Thompson's group `T`. This is a simple infinite
group with quadratic Dehn function (`thompson-t-has-quadratic-dehn-function`).

**Consequences**, for every `d ≥ 2`.

- *The constant is hidden.* No algorithm finds, from a finite presentation of a group in `𝒬_d`, a number `K` such that its
  Dehn function is at most `K n^d`.
- *No host.* No finitely generated group with solvable word problem contains a copy of every group in `𝒬_d`. In particular no
  finitely presented simple group does. All hyperbolic groups together do lie in one finitely presented simple group
  (`all-hyperbolic-groups-lie-in-one-fp-simple-group`).
- *Fixing the constant does not help.* Let `d > 2`. Every group in `𝒬_2` has a finite presentation with Dehn function at most
  `n^d`. So no finitely generated group with solvable word problem contains all groups that have a presentation with Dehn
  function at most `n^d`. For such presentations the word problem has one algorithm. What cannot be listed is the
  presentations.
- *Isomorphism.* The isomorphism problem on `𝒬_d` is unsolvable, already for the comparison with the trivial group. That it
  is unsolvable for quadratic Dehn functions was shown before by Olshanskii and Sapir,
  [arXiv:2012.10417](https://arxiv.org/abs/2012.10417), without any preprint.

**How far is this from the sources?** Wagner's paper contains no statement about families of presentations, uniform
algorithms, or undecidability. We searched its text and that of [arXiv:2010.05381](https://arxiv.org/abs/2010.05381) for
them. But a reader who knows the paper and is asked the question could write down the uniform word problem at exponent `2` in
about ten lines: add a second door to the machine. The step from there to all Markov properties is Rabin's idea with small
cancellation, in the form of Coulon and Gruber ([arXiv:1705.09651](https://arxiv.org/abs/1705.09651)), and is also short. So
the content lies in Wagner's construction. What we add is the question, the answer, and the principle that connects the two
problems.

**What we searched.** On 2026-12-16 we searched the graph, the web, arXiv and Zenodo for the uniform word problem, the
triviality problem, and an Adian--Rabin theorem, for groups with quadratic or polynomial Dehn function. We found no earlier
answer. We claim no priority.

## Attempts

Three approaches to exponent two that did not work, before Wagner's theorem was used.

- **The groups of Olshanskii and Sapir.** Their groups with quadratic Dehn function
  ([arXiv:1809.00280](https://arxiv.org/abs/1809.00280), [arXiv:2012.10417](https://arxiv.org/abs/2012.10417)) code a machine
  in the conjugacy of two elements. This cannot be turned into a uniform word problem by finitely many equations and
  inequations over the group. Two elements of the same order become conjugate in an HNN extension, so such a system cannot
  certify that they are not conjugate. One has to make a word trivial. To revive this, one needs a version of their group in
  which the accepting word is trivial only if the machine accepts.
- **A smaller exponent for the accepting word.** In the same groups, let the machine accept nothing, and replace the relation
  `W = 1` for the accepting word by `W^ℓ = 1`. Then a word could die or survive with `ℓ`. We did not carry this out. One
  would have to redo their proof of the quadratic bound, which uses the relation `W = 1` as it stands.
- **Amalgams of Thompson's groups.** An amalgam of `4V` and `V` with a clock coordinate gives finitely presented groups with
  word problem in polynomial space and no common host. But we have no good bound for their Dehn functions.
