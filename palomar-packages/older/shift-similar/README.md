# An infinite shift-similar group that is not strongly shift-similar

This package answers a question of B. Mallery and M. C. B. Zaremsky about groups of permutations of the
natural numbers, with a proof checked by Lean 4.

Take a permutation g of ℕ and a number j. Delete j from the domain and g(j) from the range, then number
what is left by ℕ again. This gives a new permutation ψ_j(g). A group G of permutations of ℕ is
*shift-similar* if it contains ψ_j(g) for all g in G and all j. If G is also infinite, ψ_j induces a map
ψ_∞ on the group of germs at infinity, that is, on G modulo the permutations that move only finitely many
points. This map is always injective. G is *strongly shift-similar* if it is also surjective.

## The question

B. Mallery and M. C. B. Zaremsky, *Houghton-like groups from "shift-similar" groups*,
[arXiv:2202.00822v2](https://arxiv.org/abs/2202.00822v2), Question 3.18, p. 16:

> Does there exist an infinite shift-similar group that is not strongly shift-similar?

Just before Definition 3.17 the authors write that they "do not know of an example where it is not" surjective.

**The answer** is yes.

## The statement

[`ShiftSimilar/Challenge.lean`](ShiftSimilar/Challenge.lean) states the result using only Mathlib and the
definitions in that file. The theorem `ShiftSimilar.mallery_zaremsky_question_3_18` says that some subgroup
G of the group of permutations of ℕ is infinite and shift-similar but not strongly shift-similar.
[`ShiftSimilar/ModelTests.lean`](ShiftSimilar/ModelTests.lean) tries the definitions on small examples,
among them Figure 1 of the paper, and checks that the germ of ψ_j(g) does not depend on j.

## The proof

Let c_m = 4 · 2^m, and let G be the group of all permutations g of ℕ such that, for every k ≥ 0, g fixes
c_m + k for all large m. How large m must be may depend on g and k.

- G is a group, and it contains the transpositions (0 n), so it is infinite.
- If i and g(i + 1) are large, then ψ_j(g)(i) = g(i + 1) − 1. So if g fixes c_m + (k + 1), then ψ_j(g)
  fixes c_m + k. Hence G is shift-similar.
- For h in G, the permutation ψ_j(h) fixes c_m − 1 for all large m, because h fixes c_m.
- The permutation t that exchanges c_m − 2 and c_m − 1 for every m lies in G: for a fixed k, the number
  c_m + k is not of the form c_n − 2 or c_n − 1 once m is large.
- So the germ of t is not in the image of ψ_∞.

## What is not claimed

- The group G is not finitely generated; it is not even countable. The question does not ask for finite
  generation. For finitely generated groups we do not know the answer, and that is the case that matters
  for Observation 5.12 of the paper.
- The question is read for subgroups of Sym(ℕ), as in Definition 3.17. Remark 3.2 of the paper also calls
  an abstract group shift-similar if it has some shift-similar embedding into Sym(ℕ). In that sense G is
  no counterexample: after a suitable renumbering of ℕ, the same abstract group becomes strongly
  shift-similar. This last fact is not formalized.
- An answer, with a countable group, was first committed to the repository
  [SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 18 September 2026. The
  simpler group used here was found on 15 December 2026.
- The distance from the paper is short. By its Lemma 3.15 and Definition 3.16, the question asks for a group
  of germs that ψ_∞ maps to a proper part of itself, and our group is one.
- Searches of arXiv, Zenodo, papers citing the source, the web and the Palomar registry, repeated on 15 and
  16 December 2026, found no earlier answer. MathSciNet and zbMATH were not searched. A search can miss
  things.
- E. Bashwinger and P. DeBonis, *Property Gamma and McDuff factors from shift-similar and Houghton-like
  groups*, [arXiv:2611.09227](https://arxiv.org/abs/2611.09227) (November 2026), Theorem 7.3, say for which
  metrics d on ℕ the wobbling group W(ℕ, d) is shift-similar. They do not discuss the question. With a
  suitable metric their theorem seems to give other examples; we have not proved this.

## Checking it

`comparator-shift-similar.json` names the compared theorem. The workflow `Palomar package` builds the
package, prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed)
and, when the commit message asks for it, runs the complete Palomar preflight.

## How it was made

Claude (Anthropic) found both examples, wrote the Lean proof and wrote all text, under the author's
direction. Another AI agent compared the statement with the paper. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
