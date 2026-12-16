---
rg: 2
id: dini-spaces-are-open-images-of-polish-spaces
kind: claim
title: "Every second countable, locally quasi-compact, sober T0 space is the image of a locally compact Polish space under a continuous open map (Peng)"
---
**Source.** Contributed by Xuyang Peng: *Dini spaces and the range of primitive ideal spaces*, <https://hexagonmath.org/abs/2612.02764v1>, 16 December 2026, Theorem A, the part (i) ⇒ (ii). By the source, GPT-6.3 Astra developed the proofs and wrote the manuscript.

**How far it is checked.** Two AI agents read the proof line by line and found it correct; one of them first looked for a counterexample. No human expert has checked it here, there is no Lean proof, and the paper is not refereed. The reviews are with the route `dini-spaces-are-open-images-of-polish-spaces-citation`.

## Statement

*Locally quasi-compact* means that every point has a base of neighbourhoods with the finite-subcover property; nothing is assumed about Hausdorff. *Sober* means that every nonempty closed set that is not a union of two smaller closed sets is the closure of exactly one point. A space with all four properties is called a *Dini space*.

**Theorem.** For every Dini space `X` there are a locally compact Polish space `P` and a continuous open map from `P` onto `X`.

The paper also gives `P` covering dimension at most one. This rests on a quoted theorem on the dimension of products and is not used below.

**What was known, by the source.** Every nonempty Dini space is the image of a Polish space under a continuous open map. The usual source, the Baire space, is nowhere locally compact.

## Idea of the proof

Use functions `f` from `X` to `[0,1]` for which every set `{f ≥ t}` with `t > 0` is compact. Below each such `f` put finitely many smaller ones whose maximum is almost `f`. Do this so that every finite cover of a level `{f ≥ q}` by basic open sets is tested again and again: after the test each smaller level lies in one set of the cover. This gives a forest. A point of `P` is a branch together with a height `r > 0` that stays below the maxima of all functions on the branch. The levels along the branch then decide on exactly one point of `X`. Two unrelated compact sets are never intersected, so it does no harm that the intersection of two compact sets need not be compact.

## Use

With the theorem of Harnisch and Kirchberg it answers Problem LXXI of Schafhauser, Tikuisis and White, see `stw99-problem-lxxi-dini-primitive-spectra`.
