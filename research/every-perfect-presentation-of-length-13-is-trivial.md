---
rg: 2
id: every-perfect-presentation-of-length-13-is-trivial
kind: claim
title: "Every presentation of a perfect group whose number of generators plus total relator length is at most 13 gives the trivial group, and at 14 the binary icosahedral group appears"
---

**In plain words.** A group can be described by a few letters and a few rules about words in these letters. If the rules are short and the group has no commutative shadow at all (it is *perfect*), then nothing is left of it: up to total length 13 only the trivial group is possible. The shortest description of something nontrivial of this kind has length 14, and it is the rotation group of the icosahedron, doubled.

## Convention
Length of a finite presentation = number of generators + sum of the lengths of
the relators as words (x and its inverse count 1, x^k counts |k|).
Capital letters are inverses: A = a^-1.

## Theorem
If a presentation of length at most 13 gives a perfect group, the group is
trivial. The presentation < a, b | a^2 = bab, b^4 = aba > has length
2 + 5 + 7 = 14 and gives a nontrivial perfect group.

The proof is in `every-perfect-presentation-of-length-13-is-trivial-proof`.

## Why this bounds the ZFC question from below
A presentation is *settled* if ZFC proves that the group is trivial or proves
that it is not. If the group is trivial, a finite computation shows it, so ZFC
proves it. So an unsettled presentation gives a nontrivial group, and it is
perfect, because a nontrivial abelianization is a proof of nontriviality.
By the theorem an unsettled presentation has length at least 14.
This direction needs no assumption about ZFC. This is used in `short-presentations-that-zfc-cannot-settle`.

## What this does not say
From length 14 on there are nontrivial perfect groups,
and an unsettled one also has no nontrivial finite quotient. For comparison,
Higman's group with 4 generators and 4 relators of length 5, infinite and
without finite quotients, has length 24 in this convention.

## Is it new?

Probably not for two generators and two relators: G. Havas and C. Ramsay, *Short balanced presentations of perfect groups*, Groups St Andrews 2001 in Oxford, LMS Lecture Note Series 304 (2003), 238-243, treat exactly these presentations by computer. We have not read the text. A. D. Miasnikov and A. G. Myasnikov, https://arxiv.org/abs/math/0304305, treat the balanced presentations of the trivial group with total relator length at most 12.

**Status (2026-12-16).** Proved by hand by an AI agent and read line by line by a second one, who found it correct. No human expert has looked at it.
