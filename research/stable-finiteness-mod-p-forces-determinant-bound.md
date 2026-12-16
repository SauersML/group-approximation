---
rg: 2
id: stable-finiteness-mod-p-forces-determinant-bound
kind: claim
root: true
title: If F_p[G] is stably finite for every prime p, then integral matrices over G have determinant at least one, and determinant one with a bounded inverse forces an integral inverse
distinct_from:
  wreath-determinant-bound-forces-stable-finiteness: that goes from determinants to stable finiteness; this is the converse.
  determinant-one-does-not-force-integral-inverse: that proves that the second half fails when stable finiteness fails; this asks whether it can fail otherwise.
  determinant-conjecture: that is the bound for all groups, which is false; this asks for it only where the known obstruction is absent.
  kernel-dimensions-pass-to-limits-of-groups: that is about limits of dimensions; this is about one group and its determinants.
artifacts:
  - notes/new-branches/what-finite-models-were-for.md
---
**Status: not continued.** Work on this question in this project stopped on 2026-12-16. The text stands as it was written; the sketch under Attempts has no review.

**OPEN.** Let `G` be a group such that `F_p[G]` is stably finite for every prime `p`: a square matrix over `F_p[G]` with a one-sided inverse has a two-sided inverse. Are the following two statements true for `G`?

- **(D)** Every matrix over `Z[G]` has Fuglede--Kadison determinant at least `1` (Lück's bound).
- **(E)** Every square matrix over `Z[G]` that is invertible over `l^1(G)` and has determinant `1` is invertible over `Z[G]` (the property in Deninger's question).

**In plain words.** We know one way in which the arithmetic of infinite groups goes wrong: when one counts modulo a prime, something is as large as a proper part of itself, like a full hotel that still has a free room. Is this the only way?

**Why this question.** Finite models give both (D) and (E): Elek and Szabó for (D), Hayes (https://arxiv.org/abs/1502.03858) for (E). Every failure that we know enters through the full hotel.

- (E) for `G` implies that `F_p[G]` is stably finite for every `p` (`determinant-one-does-not-force-integral-inverse`).
- (D) for `C_l wr G`, for two primes `l`, implies the same (`wreath-determinant-bound-forces-stable-finiteness`, after OpenAI).

If the answer is **yes**, then for this part of the theory finite models were needed for one algebraic fact only, and soficity can be replaced by it. If the answer is **no**, then a group exists in which nothing goes wrong modulo any single prime and still the primes and the real numbers do not fit together. Then finite models supply something that no group algebra over a finite field sees: the rule that the size of a whole number is the product of its prime parts.

**Where to test it.** The Kun--Thom wreath products and doubles are not sofic, but by proofs in this repository all their group algebras in characteristic `p` are stably finite (`kun-thom-wreath-stably-finite`, `nonsofic-witness-finiteness-over-modular-division-rings`; the second page says that it has no independent review, and I found no review file for the first). Whether (D) or (E) holds for them is not known to us. For Brin's group 2V neither stable finiteness nor (D) is known, and (D) would imply stable finiteness (`brin-2v-determinant-bound-forces-finiteness`).

**A way to a negative answer that uses no prime.** If some invertible matrix over `Z[G]` has a determinant different from `1`, then (D) fails for it or for its inverse. No such matrix is known over any group. The Farrell--Jones conjecture for `Z[G]` excludes it (Lück, https://arxiv.org/abs/1901.00827, Remark 4.3).

**Where we looked.** On 2026-12-16: this graph, the web and arXiv for an implication between stable finiteness modulo `p` and the determinant bound, and Zenodo. We found the question nowhere. Closest: A. Manzoor (https://arxiv.org/abs/2508.15154), Theorem 1.3, separates the determinant bound from co-hyperlinearity for invariant random subgroups of free groups.

## Attempts

**Matrices whose inverse has denominator `p`: the answer is yes for many torsion-free groups.** (Sketch by ga-audit, not reviewed.) Suppose that `F_p[G]` has finite global dimension, that every finitely generated projective module over it is stably free, and that invertible matrices over `Z[G]` have determinant `1`. Let `A` be an integral `n x n` matrix such that `pA^(-1)` is integral, and let `N` be the quotient of `Z[G]^n` by the image of `A`.
- `p` kills `N`, and `N` has projective dimension at most one over `Z[G]`. By the change of rings theorem `N` is projective over `F = F_p[G]`. So `N + F^a` is isomorphic to `F^(a+b)` for some `a >= 0` and an integer `b` with `a + b >= 0`.
- By Schanuel's lemma, two square integral matrices with isomorphic quotients differ, after adding identity blocks, by invertible matrices over `Z[G]`. So `det A = p^b`.
- If `b < 0`, then `F^(a+b)` is isomorphic to itself plus `F^(-b) + N`, against stable finiteness. If `b = 0`, stable finiteness gives `N = 0`.

So (D) and (E) hold for these matrices exactly when `F_p[G]` is stably finite. **Where it stops:** if the inverse has denominator `p^2`, then `N` is not a module over `F_p[G]`, its layers `p^i N / p^(i+1) N` need not be projective, and stable finiteness says nothing about them directly. That is the first open case.
