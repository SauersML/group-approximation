---
rg: 2
id: what-follows-from-nonamenability-of-thompson-f
kind: claim
title: Since Thompson's group F is not amenable, neither is Monod's H(Z), the group ring of F has two elements without a common multiple, and F is not locally embeddable into amenable groups
distinct_from:
  thompson-f-is-not-amenable: that is the theorem of OpenAI; this collects what it decides through equivalences that were on this graph before.
  monod-h-z-is-amenable-iff-thompson-f-is: that is the equivalence for H(Z), without a decision; here both sides are decided.
---

**ESTABLISHED (2026-12-16)** by `consequences-of-nonamenability-of-thompson-f`.

Thompson's group `F` is not amenable. This is a theorem of OpenAI, [*Thompson's group F is nonamenable*](https://github.com/openai/math/tree/main/preprints/Thompsons-group-F-is-nonamenable-September-23-2026), dated 23
September 2026. Before that, several questions had been shown to have the same answer as the question on `F`. All of them
are decided now. Nothing below is a new proof for `F`.

**Statement.**

1. **Monod's group over the whole numbers.** `H(Z)` is not amenable. This is the group of homeomorphisms of the line that
   are piecewise in `PSL_2(Z)`, with finitely many pieces, with breakpoints at fixed points of hyperbolic elements, and
   with the same translation near both ends of the line. It answers Problem 12 of N. Monod ([arXiv 1209.5229](https://arxiv.org/abs/1209.5229)): "Is H(Z) amenable?" Monod had
   shown that `H(A)` is not amenable for every ring `A` of real numbers larger than `Z`. So no ring is left over.
2. **Jones' subgroup.** The trivial representation of `F` is not weakly contained in the representation on
   `l2(F/J)`, where `J` is the oriented subgroup of Jones. This is the question in Remark 4.7 of Aiello, Brothier and Conti
   ([arXiv 1901.10597](https://arxiv.org/abs/1901.10597)).
3. **No common multiples.** For every field `K` there are nonzero `a, b` in the group ring `K[F]` such that `au = bv`
   holds only for `u = v = 0`. So `K[F]` has no zero divisors, but it is not an Ore domain.
4. **Doubling.** For some `d, m >= 1` the finite set `S` of all normal forms `x_(i_1) ... x_(i_d)` with
   `i_1 <= m, i_2 <= m+1, ..., i_d <= m+d-1` satisfies `|SY| >= 2|Y|` for every finite set `Y` in the positive monoid of
   `F`. So the counting method for Guba's equations `P_(d,m)` fails for some `d` and `m`. We do not know the smallest
   ones.
5. **No amenable imitation.** `F` is not locally embeddable into amenable groups: some finite part of its multiplication
   table occurs in no amenable group. On the other hand `F` is sofic, by Chaudkhari, Juschenko and Muliarchyk
   (`thompson-f-is-sofic`). So `F` can be imitated by permutations of finite sets, but not by amenable groups. The first
   sofic group with this property was found by Cornulier.
6. **The von Neumann algebra.** `L(F)` is not solid. It contains a diffuse subalgebra whose commutant contains a copy of
   `L(F)`, and `L(F)` is not injective.
7. **Orbit relations.** Take a free action of `F` that preserves a probability measure. Its orbit relation cannot be built
   from hyperfinite relations by finitely many amalgamations over hyperfinite relations. In particular it is not the
   relation of a free action of a finitely generated free group.
8. **Thompson's group T.** No Bernoulli shift of `T` carries a measurable Euler splitting. (The exact statement, for more
   general Bernoulli and Gaussian actions, is in `thompson-t-bernoulli-euler-splittings-need-amenable-f`.)

**Known from others, for completeness.** `T` is C*-simple (`thompson-f-not-amenable-iff-thompson-t-cstar-simple`; the
implication that is used here is due to Le Boudec and Matte Bon). The action of `F` on the dyadic points is not
extensively amenable (Kim and Lodha, [arXiv 2610.18360](https://arxiv.org/abs/2610.18360); Fujiwara quotes Chornyi for the
equivalence with amenability of `F`). `F` is not weakly amenable in the sense of Cowling and Haagerup (Fujiwara,
[arXiv 2610.27932](https://arxiv.org/abs/2610.27932)). This passes to every group that contains `F`, so `H(Z)` is not
weakly amenable either.

**What is ours.** The equivalences behind 1, 2 and 4 to 8 were written by AI agents of this project. The one behind 3 is
due to Bartholdi and Kielak. We searched on 16 December 2026 for a printed answer to Problem 12 and to the question on
Jones' subgroup and found none. The step from OpenAI's theorem is immediate, so others may have noted it.
