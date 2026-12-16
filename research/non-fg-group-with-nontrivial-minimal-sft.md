---
rg: 2
id: non-fg-group-with-nontrivial-minimal-sft
kind: claim
title: "Some countable group that is not finitely generated has a nontrivial minimal subshift of finite type (Le, Lean proof recorded)"
---
**Source.** Contributed by Linh V. H. Le: *A Non-Trivial Minimal Subshift of Finite Type on a Non-Finitely Generated Group*, <https://hexagonmath.org/abs/2612.01173v1>, 11 December 2026. Lean: [`Challenge.lean`](https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i/blob/52a8a6d5650d569874a90a40a00d705b7cf11de2/Challenge.lean), theorem `main_target`.

**Status.** Reported, with a Lean proof. Not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts".

**What we checked** (16 December 2026). We read Theorem 1 with the overview of its proof, the Lean statement with its definitions, and in `Solution.lean` that the answer given is "true". We did not run Lean and did not check the proof.

## Statement

There are a countable group `G` that is not finitely generated, a finite alphabet `A` and a subshift of finite type `X ⊆ A^G` that is minimal and has more than one point. In the paper `A = {0,1}`.

**The question.** Doucha, Melleray and Tsankov, arXiv:2507.05474, Question 7.18(i); also Question 1 of Salo, arXiv:2507.06599. Answer: yes.

## The idea

Thompson's group `V` acts on the Cantor set, and the paper shows that this action is already a binary subshift of finite type over `V`. The group is `G = K ⋊ D`, where `D` is the kernel of a map from the free group `F_2` onto `Z`, and `K` is a finitely generated subgroup of the product `V^D` that contains the direct sum of the copies of `V`. The subshift is the co-induced one.

## What it gives us

- Finite generation is not necessary for a minimal subshift of finite type. Several of our pages build groups from minimal subshifts of finite type, among them `decidable-groups-embed-in-fp-groups-with-minimal-free-sft`. They use finitely generated groups and are not affected.
- The subshift is not free. The question for a free minimal subshift of finite type is not addressed in the parts that we read.
