---
rg: 2
id: free-ising-on-trees-factor-of-iid-threshold
kind: claim
title: The free Ising state on the d-regular tree is a factor of IID exactly when tanh(beta) is at most 1/sqrt(d-1) (OpenAI)
---

**ESTABLISHED (literature import)** by `free-ising-on-trees-factor-of-iid-threshold-citation`. The result is OpenAI's, not ours.

Let `T_d` be the infinite `d`-regular tree, `d >= 3`, and `beta >= 0`. The free Ising law gives a fair spin to one vertex and lets each further
vertex agree with its parent with probability `(1 + tanh beta)/2`. This law is the image of independent uniform labels on the vertices
under a measurable map that commutes with all automorphisms of `T_d` if and only if

    tanh(beta) <= 1/sqrt(d-1).

At equality it is one, too, and in the whole range the map can be chosen to commute with every automorphism at every input.

**What it gives us.**

- A complete answer for a natural family of invariant processes on a non-amenable graph, with the critical point included.
- The free group of rank `r >= 2` acts simply transitively on the vertices of `T_2r`. So for `tanh(beta) <= 1/sqrt(2r-1)` the Ising process over the free group is a
  factor of a Bernoulli shift.
- The threshold is the one at which far away spins stop carrying information about the root (reconstruction). For
  this model there is now a method up to the threshold and an obstruction above it. Both are worth trying when one of our pages asks whether an
  invariant process is a factor of IID (`fpbs-` pages), but for other processes the reconstruction threshold need not be the border.

**What it does not say.** No bound on how far the rule has to look, and no claim that it looks only finitely far. Nothing for negative `beta` or for a magnetic field.

Source: OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees*, 26 September 2026, https://github.com/openai/math/tree/main/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026
