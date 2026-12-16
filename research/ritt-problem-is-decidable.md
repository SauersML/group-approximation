---
rg: 2
id: ritt-problem-is-decidable
kind: claim
title: "Over a computable differential field of characteristic zero with one derivation and a splitting algorithm, containment of prime differential ideals given by characteristic sets is decidable (Fang, Freitag and Harrison-Trainor)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jason Fang, James Freitag and Matthew Harrison-Trainor, [*The Ritt problem is decidable*](https://arxiv.org/abs/2611.27008), arXiv 2611.27008v1, 20 November 2026, Theorem 1.1 and Section 1.7.

**Statement.** Let `K` be a computable field of characteristic zero with one derivation, and suppose that an algorithm decides which polynomials over `K` are irreducible. Then the following problems about differential polynomials over `K` in finitely many variables are decidable.
1. Is the radical differential ideal with a given finite set of generators prime?
2. Find its decomposition into prime differential ideals without superfluous ones.
3. Given a characteristic set of a prime differential ideal, find finitely many generators of it as a radical differential ideal.
4. Given characteristic sets of two prime differential ideals `P` and `Q`, is `P` contained in `Q`?

**The question it answers.** The Ritt problem. Golubitsky, Kondratieva and Ovchinnikov had shown that the four problems are equivalent; the paper decides the fourth.

**What it gives us.** It is decidability without a bound: the algorithm runs two searches side by side, one for an element of `P` outside `Q` and one for a certificate of containment, and the authors give no bound on their length and call the algorithm impractical in its current form. Several commuting derivations are not covered.
