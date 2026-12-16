---
rg: 2
id: gorenstein-symmetry-conjecture-is-false
kind: claim
title: "Reported: over every field there is a finite-dimensional algebra with finite injective dimension as a left module over itself and infinite as a right module, so the Gorenstein symmetry conjecture is false (Enomoto)"
---
**Source.** Contributed by Haruhisa Enomoto: *A counterexample to the Gorenstein symmetry conjecture*, <https://hexagonmath.org/abs/2612.01488v1>, 13 December 2026, Theorem A and Corollary B.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. The contributor writes that a Lean proof is being tried; we know of no finished one. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". By the source GPT-6.3 Astra found the counterexample and the proof, and Gemini 4 Neon wrote the first manuscript. The contributor writes: "I make no claim to priority for the counterexample", and would be very happy to see other mathematicians write their own papers on it.

**What we checked** (16 December 2026). We read the introduction. We did not check the proof.

## Statement

**Theorem A.** For every field `k` there is a finite-dimensional `k`-algebra `R` whose left regular module has finite injective dimension and whose right regular module has infinite injective dimension.

**Corollary B.** For this `R` the finite projective dimensions of finitely generated left modules are bounded, and those of finitely generated right modules are not.

The *Gorenstein symmetry conjecture* says that for an Artin algebra one of the two injective dimensions is finite if and only if the other is.

## What was known, by the source

- M. Auslander and I. Reiten raised the question in 1991. It is Conjecture (13) in the list of homological conjectures in the book of Auslander, Reiten and Smalø (1995).
- If both dimensions are finite, they are equal (A. Zaks 1969). If the square of the radical is zero, the conjecture holds (Zaks 1969).
- The finitistic dimension conjecture implies the Gorenstein symmetry conjecture. Finite-dimensional algebras with infinite little finitistic dimension were found by OpenAI (preprint, 23 September 2026) over the complex numbers and by Q. Tang (<https://hexagonmath.org/abs/2610.00140v5>) over arbitrary fields.
- L. Shaul (2026) has a noetherian ring, not an Artin algebra, with the two dimensions 1 and infinity: `noetherian-ring-gorenstein-on-one-side-only`.
