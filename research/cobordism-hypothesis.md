---
rg: 2
id: cobordism-hypothesis
kind: claim
root: true
title: "The cobordism hypothesis: for every n, framed fully extended n-dimensional topological field theories with values in C are the same as fully dualizable objects of C"
---

**No complete proof that is generally accepted, as far as we could find.** J. Baez and J. Dolan proposed it in 1995. J. Lurie gave the precise form and a detailed outline of a proof in 2009 (https://arxiv.org/abs/0905.0465). This page records the question and the state of the literature on 16 December 2026. It contains no mathematics of ours.

## In plain words

A topological field theory gives a value to every shape, so that values fit together when shapes are glued. All shapes can be cut into smaller and smaller pieces, in the end into points. The hypothesis says that such a theory is known completely as soon as one knows its value at a point, and it says which values are possible.

## Precise statement

Let `n >= 0`, and let `C` be a symmetric monoidal (∞,n)-category. Let `Bord_n` be the symmetric monoidal (∞,n)-category of framed bordisms: points, bordisms between points, bordisms between those, up to dimension `n`. **Hypothesis.** *The space of symmetric monoidal functors from `Bord_n` to `C` is equivalent to the space of fully dualizable objects of `C`, by sending a functor to its value at the point.*

## What is known

- **Dimension 1:** a complete proof by Y. Harpaz, https://arxiv.org/abs/1210.0229.
- **Dimension 2:** C. Schommer-Pries classified theories with values in bicategories, https://arxiv.org/abs/1112.1000; for framed surfaces see also https://arxiv.org/abs/1411.6691.
- **All dimensions, under a condition:** D. Ayala and J. Francis, https://arxiv.org/abs/1705.02240, give a proof that rests on a statement about factorization homology that is not proved there.
- **All dimensions, preprint:** D. Grady and D. Pavlov, *The geometric cobordism hypothesis*, https://arxiv.org/abs/2111.01095, state a more general theorem that contains this one. Their *Higher categories of bordisms with geometric structures*, https://arxiv.org/abs/2605.03453 (May 2026), constructs bordism categories from axioms. We found no published version of the former and no independent check of it. That does not mean that there is an error.

*How this was checked:* three web searches on 16 December 2026, read in excerpts, and one abstract. None of the papers was read in full.

## What would change

Many papers begin with "assuming the cobordism hypothesis": the classification of extended field theories, invertible theories, the action of the orthogonal group on dualizable objects.

## Attempts

- **A proof on paper.** 16 December 2026: stopped unfinished after the literature check. No road was tried.
- **The statement in Lean.** A plan in words, with the choice of definitions and an honest estimate of the size, is in `incoming/cobordism/PLAN.md`. Nothing is built. By this plan the exact statement for all `n` needs about a thousand lines; a whole proof is far away.
