---
rg: 2
id: derived-length-of-abelian-times-class-two-groups
kind: claim
title: "For every n >= 1 there is a finite 2-group G = AB of derived length floor(log_2 n) + 1 with A elementary abelian, B of class at most 2 and A ∩ B = 1: the answer to Kourovka 14.43 is no (Li, Nasybullov, Gong)"
---
**Source.** Baojun Li, Timur Nasybullov and Lü Gong, *Exact factorization by nilpotent subgroups, and a skew brace with nilpotent multiplicative group and non-solvable additive group*, [arXiv:2612.14315v1](https://arxiv.org/abs/2612.14315v1), 9 December 2026, Theorem 1. The authors say that AI was used for proofreading only.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problems 14.43 and 19.90(b) as solved by it. The proof is short; the route below writes it out in our words.

**A small correction.** The paper gives the derived length as `⌊log_2 n⌋`. Its own proof gives `⌊log_2 n⌋ + 1`: for `n = 1` the group is abelian and not trivial. This changes nothing in the answers.

## Statement

**Theorem.** For every `n ≥ 1` there is a finite group `G` of order `2^(5(2^n - 1))` with subgroups `A` and `B` such that `G = AB` and `A ∩ B = 1`, where `A` is elementary abelian, `B` is nilpotent of class at most 2 (exactly 2 for `n ≥ 2`), and `G` has derived length `⌊log_2 n⌋ + 1`.

**Corollary (skew braces).** There is a set with two group structures `⊕` and `⊙` such that `a ⊙ (b ⊕ c) = (a ⊙ b) ⊕ (-a) ⊕ (a ⊙ c)` for all `a, b, c`, for which `⊙` is nilpotent of class 2 and `⊕` is not soluble.

## What it answers

- Problem 14.43 (L. S. Kazarin): if a finite group is the product of nilpotent subgroups of classes `α` and `β`, is its derived length bounded by a function of `α` and `β`? No, not even for `α = 1` and `β = 2`.
- By the source P.-E. Caprace and T. De Medts asked the same (2013, Conjecture 6.4).
- Problem 19.90(b) (A. Smoktunowicz, L. Vendramin): is there a skew brace with a non-soluble additive and a nilpotent multiplicative group? Yes, by the corollary.
- Compare: by a theorem of N. Ito the product of two abelian groups is metabelian, and by O. Kegel and H. Wielandt a finite product of two nilpotent groups is soluble.
