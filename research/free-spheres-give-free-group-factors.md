---
rg: 2
id: free-spheres-give-free-group-factors
kind: claim
title: "Reported: the von Neumann algebra of the free complex sphere is the free group factor for N at least 32, and those of the free real sphere and the free projective space are for N at least 64 (Banica)"
---
**Source.** Contributed by Teo Banica: *Von Neumann algebras of large free spheres*, <https://hexagonmath.org/abs/2612.02492v1>, 15 December 2026, Theorems A and B.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, and we know of no Lean proof. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". By the source the text was written by ChatGPT with help from Teo Banica.

**What we checked** (16 December 2026). We read the introduction. We did not check the proof.

## Statement

Let `O_N^+` and `U_N^+` be the free orthogonal and the free unitary quantum group with fundamental matrices `u` and `v`, in the representation of the Haar state. The entries of the first row of `u` generate the von Neumann algebra of the *free real sphere*, and those of the first row of `v` that of the *free complex sphere*. The products of two entries of the first row of `u` generate the von Neumann algebra of the *free projective space*. Let `F` be the free group factor; by the isomorphism of the free group factors, which the source takes from OpenAI, the number of generators does not matter.

**Theorem A.** For `N ≥ 32` the von Neumann algebra of the free complex sphere is isomorphic to `F`. For `N ≥ 64` the same holds for the free real sphere and for the free projective space. The isomorphisms preserve the traces.

**Theorem B, first part.** For `N ≥ 3` the von Neumann algebras of both spheres embed in `F`. The microstates free entropy dimension of the first row is `N - 1` in the real case and `2N - 2` in the complex case, where a complex entry counts as its real and its imaginary part.

## The whole matrix and other sets of entries, by the two texts

- For `N ≥ 3` the von Neumann algebra of all of `O_N^+` is strongly 1-bounded (M. Brannan and R. Vergnioux 2018), so it is not isomorphic to `F` (K. Jung 2007).
- If Theorem A holds, then for `N ≥ 64` the first row of `u` generates `F`, and the whole matrix does not.
- A second text contributed by Banica, <https://hexagonmath.org/abs/2612.02735v1>, reports `F` for other sets of entries, for example for the whole diagonal when `N` is large.
