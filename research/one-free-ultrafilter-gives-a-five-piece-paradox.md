---
rg: 2
id: one-free-ultrafilter-gives-a-five-piece-paradox
kind: claim
title: "Reported: in ZF, from a single free ultrafilter on the natural numbers one can write down a partition of the ball into five pieces that rebuild two balls; five is the least possible number (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[A five-piece Banach–Tarski decomposition from one free ultrafilter](https://github.com/elliotglazer/astra-6-3-math/tree/bt-v1.0.0/banach-tarski)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `bt-v1.0.0`, 12 December 2026.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the whole short paper except the end of the proof that five is least, and the question on MathOverflow. We did not check the proof.

**The question.** Does one free ultrafilter on `ω` give the Banach–Tarski paradox in `ZF`? Elliot Glazer and Paul Larson raised it in their answers to Mikhail Katz, *Is ultrafilter lemma over N sufficient for Banach–Tarski?*, [MathOverflow 506055](https://mathoverflow.net/questions/506055), December 2025. Known before: the Hahn–Banach theorem is enough (Pawlikowski, *Fund. Math.* 138, 1991), and with full choice five pieces are enough and fewer are not (Robinson, *Fund. Math.* 34, 1947).

## Statement

The theory is `ZF`, without any form of choice. Let `B` be the open or the closed unit ball in `ℝ^3`, let `p = (0, 0, 1/2)`, and let `U` be a free ultrafilter on the natural numbers.

There are rotations `R_1`, `R_2` about the origin and a partition of `B` into five nonempty sets `A_1`, `A_2`, `B_1`, `B_2`, `{p}`, all definable from `U`, such that

- `B` is the disjoint union of `A_1` and `R_1 A_2`;
- `B` is the disjoint union of `B_1`, `R_2 B_2` and the origin, which is `{p}` moved by `-p`.

No partition into fewer than five pieces does this, even if reflections are allowed.

**The idea.** The usual proof chooses a point in every orbit of a free group of rotations. Here nothing is chosen. The limits along `U` of the fractional parts of `n·t` turn the two rotations, by the conjugation `√3 ↦ -√3`, into two hyperbolic motions of the disk. These have attracting and repelling caps, and the caps pull back to the pieces. So a ping-pong picture of the free group is carried over to the sphere, where the rotations themselves have none.

## Compare

`lebesgue-measurable-reals-with-an-integer-charge`, from the same repository: a finitely additive probability on `ω` that vanishes at points does not give the paradox in `ZF`. A free ultrafilter is such a probability with the values 0 and 1 only, and by this page it does.
