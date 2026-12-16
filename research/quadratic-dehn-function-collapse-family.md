---
rg: 2
id: quadratic-dehn-function-collapse-family
kind: claim
title: "Given Wagner's construction (arXiv:2509.17841): finite presentations P(e,p) in which a generator dies if the e-th Turing machine halts, and which otherwise include a group with quadratic Dehn function where it survives"
distinct_from:
  polynomial-dehn-fp-groups-have-nonuniform-word-problem: that family has Dehn function n^18 and rests on published theorems; this one reaches n^2 and rests on a preprint.
  bors-embedding-is-effective-in-the-machine: that is the effective form of the older embedding with larger exponent.
---

**ESTABLISHED (2026-12-16), given hypothesis W below.** The proof is `quadratic-dehn-function-collapse-family-proof`.

**Statement.** Let `φ_e` be the `e`-th Turing machine. There are finite presentations `P(e, p)` for all natural numbers `e`
and `p`, computable from `e` and `p`, and a generator `a` of them, such that for the group `H(e, p)` of `P(e, p)`:

1. if `φ_e(0)` halts, then `a = 1` in `H(e, p)` for every `p`;
2. if `φ_e(0)` does not halt, then for some `p` the group `H(e, p)` has Dehn function at most `K n^2` for some `K`, and
   `a ≠ 1` in it.

The number `p` lists the sizes that the construction leaves open ("sufficiently large"). We do not need to know how large
they have to be.

## Hypothesis W

It is taken from F. Wagner, *Quasi-isometric Higman embeddings and the Dehn function*,
[arXiv:2509.17841v1](https://arxiv.org/abs/2509.17841), a preprint. We read the places that are named here, not all 127
pages.

An S-machine rewrites group words that stand in several sectors between state letters. It *accepts* a word `w` if some
computation leads from `w` in the input sector, with all other sectors empty, to the end letters with all sectors empty. A
*Move machine* is an S-machine that carries a word from the input sector to another sector. The paper constructs one,
`Move_{1,X}`, for every finite alphabet `X`. It carries every word of `F(X)`.

**W.** There is an algorithm that takes an S-machine `S` with input alphabet `X` and a finite tuple `p` of positive integers,
and writes down a finite presentation of a group `W(S, p)` whose generators include a copy of `X`, such that:

- **W1.** If `S` accepts `w`, then `w = 1` in `W(S, p)`, for every `p`.
- **W2.** Let `S` accept exactly the words of a set `R_1`, and suppose that `G = ⟨X | R_1⟩`, `S` and `Move_{1,X}` satisfy the
  hypotheses of Theorem 1.2 for functions `f_1`, `f_2`. Then for some `p` the map from `X` to its copy extends to an
  embedding of `G` in `W(S, p)`, and the Dehn function of `W(S, p)` is `≼ n^2 f_2(n)`.

W2 is Theorem 1.2 together with the information which embedding is meant (Lemma 12.3 and Section 12.3). W1 is Lemma 12.1. The
algorithm is the explicit construction in Sections 5 to 7.

**Why the statement of Theorem 1.2 alone is not enough.** It says that a group `G` embeds in *some* finitely presented group
with small Dehn function. The groups `G` that we feed in are hyperbolic, and all hyperbolic groups have a common host. The
hidden information sits only in how the finite presentation depends on the machine. So one needs that the presentation is
computed from the machine, and that accepted words die in it even when nothing else is known.
