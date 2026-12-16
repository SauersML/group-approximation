---
rg: 2
id: singer-conjecture-fails-in-dimension-seven
kind: claim
title: "Reported: some closed aspherical 7-manifold has positive L2-Betti numbers in degrees three and four, against the Singer conjecture (Peng)"
---
**Source.** Contributed by Xuyang Peng: *A seven-dimensional counterexample to the Singer conjecture*, <https://hexagonmath.org/abs/2612.02336v1>, 15 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems A to C and the introduction. We did not check the proof.

## Statement

For every `C > 0` there is a closed connected orientable aspherical PL manifold of dimension seven whose L2-Betti numbers in degrees three and four are equal and larger than `C`, and whose other L2-Betti numbers are zero (Theorem A). The Singer conjecture predicts that for a closed aspherical manifold only the middle dimension can carry a nonzero L2-Betti number, so in odd dimension all of them should vanish. By products with itself and with surfaces the paper also gets counterexamples in every odd dimension from seven on and in every even dimension from fourteen on.

A step on the way is a statement on groups (Theorem B): for every `k ≥ 3` and `C > 0` there is a group with a finite classifying space of dimension `k`, with cohomological dimension at most `k - 1` over the field with two elements, and with `k`-th L2-Betti number larger than `C`. The paper shows that no residually finite group can do this.

**Input.** The construction starts from OpenAI's group algebra over `F_2` with a one-sided inverse that is not two-sided (4 October 2026), see `direct-finiteness-fails-in-every-positive-char`.

## What it gives us

- An example of what failure of direct finiteness does outside algebra: here it becomes a topological fact about closed manifolds.
- Rational and mod 2 homology of a group can differ for L2-reasons in a way that residually finite groups exclude.
- OpenAI proved the conjecture in dimension four (25 September 2026). This report does not touch that case.
