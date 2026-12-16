---
rg: 2
id: laws-of-finiteness-cannot-be-listed
kind: claim
root: true
title: "For each of the three kinds of imitation, sofic, hyperlinear and MF, no algorithm lists exactly the laws of finiteness of that kind"
distinct_from:
  nonimitable-groups-break-a-finite-law: "That proves that every group without finite models breaks a law, and that no algorithm decides whether a statement is a law. This says that no algorithm even lists the laws."
  fixed-mf-radical-membership-is-sigma2-complete: "That is about the words that are invisible in one fixed group, for the kind MF only. It is open as well, and it would settle the kind MF here."
artifacts:
  - notes/new-branches/laws-of-finiteness.md
---

**OPEN.** Main question of the programme "laws of finiteness". The statement is a prediction: we expect it, and we have no proof.

**In plain words.** Is there a computer program that lists all the rules that hold in every finite system but can fail in an infinite one?

**What an answer makes possible.** If there is no such program, then every list of tests that a computer can produce misses some group without finite models, so new tests will always be needed. If there is one, a single program would find a reason for every group that has none.

**Definition.** Fix a kind of imitation: sofic, hyperlinear or MF. A *law* of this kind is a pair `(R, w)`, where `R` is a finite set of group words in finitely many letters and `w` is a word, such that in every group of this kind all solutions of `R = 1` satisfy `w = 1`. A group *breaks* the law if it has a solution of `R = 1` with `w` different from 1. Otherwise it *obeys* the law.

**Exact statement.** For each of the three kinds, the set of laws is not computably enumerable.

**An equivalent form.** For every computable list of laws of the kind there is a countable group that obeys every law in the list and is not of this kind.

*Why.* If the laws can be listed, take the whole list: a countable group that obeys all of them is of the kind, by `nonimitable-groups-break-a-finite-law`. Conversely, let a computable list be given. The laws that follow from it can be listed too, by searching through all formal derivations. If the set of all laws cannot be listed, some law does not follow, so some countable group obeys the list and breaks this law. Such a group is not of the kind.

**Known.**
- No algorithm decides whether a given pair is a law, for all three kinds. For exact imitation by finite groups no algorithm lists the laws (`nonimitable-groups-break-a-finite-law`; the second statement comes from Slobodskoi's theorem).
- For von Neumann algebras with a trace the analogous statement is known: Goldbring and Hart, https://arxiv.org/abs/2006.05629, from MIP* = RE.

**A way in for the kind MF.** A pair `(R, w)` is a law of kind MF exactly when `w` lies in the MF radical of the group with relations `R`. So `fixed-mf-radical-membership-is-sigma2-complete` would settle this kind. That claim is open: what is missing is stated in `fin-hard-mf-kernel-in-one-finite-presentation`.

**Sub-questions.** `nonhyperlinear-group-without-one-way-machine`, `calming-machines-normalize-tracial-commutants`, `thompson-v-is-not-mf`.

**Related.** `approximation-classes-have-only-known-inclusions` compares the kinds with each other. `integral-matrices-can-have-eigenvalue-one-over-p` is a principle that groups with finite models obey and some other groups break.

**Who can use it.** Group theorists who look for certificates that a group has no finite models, and people in quantum information: a hyperlinear law is a statement about matrices of every size that an infinite system can violate.
