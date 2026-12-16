---
rg: 2
id: simple-pro-orderable-group-exists
kind: claim
title: "There is a simple group on which every two-sided invariant partial order extends to a two-sided invariant linear order (Kourovka 1.35(c)): follows from a theorem of Bagayoko; also by Lupini; Lean proof by Bearzi"
distinct_from:
  nilradical-kourovka-2-28: that embeds every bi-ordered group in a pro-orderable one; this is about a pro-orderable group that is simple.
---
**In plain words.** A group is *pro-orderable* (also: an O*-group) if every partial order on it that is kept by multiplication from both sides extends to a linear order with the same property. A. I. Mal'cev and L. Fuchs asked whether a simple group can be like this (Kourovka Notebook, Problem 1.35(c), arXiv:1401.0300). **Answer: yes.**

**Whose result.**

- V. Bagayoko, *Ordered groups of formal series, and a conjugacy problem*, arXiv:2509.09186v1, September 2025: a nontrivial linearly ordered group in which all positive elements are conjugate (Corollary 4.22; Remark 4.23 gives one that is a set and not a proper class). The answer follows in a few lines, see below. We did not find the Kourovka question 1.35(c) mentioned there; the paper answers Problem 3.31 of the 2009 survey named below.
- M. Lupini, *Thompson's group F′ is an O\*-group: Positive conjugacy semigroups in Thompson's group F′*, preprint of 16 October 2026, <https://doi.org/10.5281/zenodo.23419996>: points this out, and shows that the commutator subgroup of Thompson's group `F`, which is countable, is an example. We read its abstract in the public [DataCite record](https://api.datacite.org/dois/10.5281/zenodo.23419996), not the preprint. The abstract says that every two-sided invariant partial order on this group extends to a two-sided invariant linear order, and that this gives an explicit countable simple example for the question of Mal'cev and Fuchs. That it also points to Bagayoko's group we know only from Bearzi's README.
- Y. Bearzi, *A simple pro-orderable group*, registered on 29 November 2026 as [PALOMAR-2026-11-29-000108](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000108&version=1): a Lean proof with a third group, found before its author knew of the other two papers. The README says: "No novelty is claimed for the existence result." Lean: [`Challenge.lean`](https://github.com/yohann-bearzi/kourovka-1-35c-lean/blob/5f0a040e54e9768ba8f5fde6950f47b085667dc4/Challenge.lean); the statement comes from the collection `google-deepmind/formal-conjectures`.

**Status.** Reported, with a Lean proof. We do not know whether one of the papers has been refereed. By Bearzi's README the Lean proof was found and written by an AI agent, Claude Opus 5.5, under Bearzi's direction, and "No mathematician has reviewed the proof." The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the Lean statement with its definitions, the file that connects it to the proof, the README, the registry entry, and Corollary 4.22 and Remark 4.23 of Bagayoko's paper. We checked the short deduction below. We did not run Lean and did not check the other proofs.

## Statement

There is a group `G` such that

1. `G` is simple, and
2. for every partial order `≤` on `G` with `ga ≤ gb` and `ag ≤ bg` whenever `a ≤ b`, there is a linear order on `G` with the same property that contains it.

Bearzi's group is the commutator subgroup of the group of all piecewise linear homeomorphisms of the line that are the identity outside a bounded interval and have finitely many breakpoints and slopes that are powers of 2.

**Why Bagayoko's group is an example.** The argument is also in Bearzi's README. Let `G` be a nontrivial linearly ordered group, with an order kept by multiplication from both sides, in which all positive elements are conjugate, and let `N` be a normal subgroup with an element other than 1. Then `N` contains a positive element, so all positive elements, so all of `G`. Now let `P` be the set of elements above 1 in an invariant partial order. It is closed under products and conjugation and does not contain 1. If `P` contains a positive `x` and a negative `y`, then it contains `y^(-1)`, a conjugate of `x`, and therefore `y y^(-1) = 1`, which is impossible. So `P` lies on one side, and the linear order of `G` or its reverse extends the partial order.

The survey *Unsolved problems in ordered and orderable groups* by Bludov, Glass, Kopytov and Medvedev ([arXiv:0906.2621](https://arxiv.org/abs/0906.2621), 2009) asks for such a group as Problem 3.31, from A. M. W. Glass. Its comment there says that a positive answer would also settle Problem 3.16, which is the question of this page, and Problem 3.30: is there a pro-orderable group with only two linear orders, one the reverse of the other?

## What it gives us

- Being simple does not stop a group from being pro-orderable. With `nilradical-kourovka-2-28`: every bi-ordered group embeds in a pro-orderable group, but we know of no statement here that the larger group can be made simple.
- By Lupini's preprint there is a countable example that is well known, the commutator subgroup of `F`.
