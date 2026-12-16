---
rg: 2
id: borel-ruziewicz-problem-has-a-positive-answer
kind: claim
title: "Reported: surface measure is the only finitely additive rotation-invariant probability on the Borel sets of the sphere S^n for n at least 2 (Slutsky)"
---
**Source.** Konstantin Slutsky, *Borel Ruziewicz problem*, <https://hexagonmath.org/abs/2611.00309v1>, 12 November 2026. Also on the arXiv: [*The Borel Ruziewicz problem*](https://arxiv.org/abs/2611.24066), arXiv 2611.24066v1, 18 November 2026; this version names the AI models that found the proofs and wrote the text (GPT-6-Astra, GPT-6.1-Sol, Claude Fable 5.2, Claude Opus 5.5).

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source says that the results were obtained by AI agents, that Slutsky organized them and claims no mathematical contribution.

**What we checked** (16 December 2026). We read Theorems A and B and the introduction, and Theorem C in the arXiv version. We did not check the proof.

## Statement

Let `n ≥ 2`. Every finitely additive probability on the Borel subsets of the sphere `S^n` that is invariant under all rotations is the normalized surface measure. Instead of all rotations a finite symmetric set of rotations with a spectral gap on the functions of mean zero is enough (Theorem A).

Let `d ≥ 3`. Every finitely additive measure on the bounded Borel subsets of `R^d` that is invariant under rotations and translations and gives the unit cube the value 1 is Lebesgue measure (Theorem B).

Let `S` be a finite nonempty symmetric set of homeomorphisms of a σ-compact metrizable space with a Borel measure `m` that is finite on compact sets and whose null sets are preserved by `S`. Every `S`-invariant finitely additive probability on the Borel sets vanishes on the null sets of `m` if and only if there is `δ > 0` such that every countably additive Borel probability supported on a null Borel set is moved by some element of `S` by at least `δ` in total variation (Theorem C of the arXiv version).

For Lebesgue measurable sets these are known theorems (Margulis, Sullivan and Drinfeld for the spheres, Margulis for `R^d`). The difficulty for Borel sets is to show that every Borel set of measure zero gets the value 0. The question for Borel sets is stated by Conley, Jackson, Marks, Seward and Tucker-Drob, as cited in the Hexagon version; the arXiv version refers to Question 13.15 in the book of Tomkowicz and Wagon, *The Banach–Tarski paradox*, second edition, 2016.

## What it gives us

- A spectral gap decides about finitely additive measures on Borel sets too, where sets of measure zero cannot be ignored in advance.
