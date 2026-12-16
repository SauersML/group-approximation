---
rg: 2
id: no-coexistence-in-two-type-richardson-model
kind: claim
title: "Two species that spread on the square lattice with different infection rates almost surely do not both spread forever (Amir, Elboim and Kozma, by a theorem of OpenAI)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Gideon Amir, Dor Elboim and Gady Kozma, [*No coexistence in the two-type Richardson model when one side is stronger than the other*](https://arxiv.org/abs/2611.30382), arXiv 2611.30382v1, 23 November 2026, Theorem 1.

**Statement.** At time 0 one point of the square lattice `Z^2` is infected by species 1 and another by species 2; all other points are healthy. A healthy point becomes infected by species `i` at the rate `λ_i` times the number of its neighbours of species `i`, and then stays so. If `λ_1 ≠ λ_2`, then the probability that both species infect infinitely many points is 0.

**The question it answers.** Häggström and Pemantle conjectured in 1997 that both can grow forever with positive probability if and only if the rates are equal, and proved it for equal rates. They also proved that for all but countably many ratios of the rates it has probability 0, in every dimension. For general laws of the passage times, in place of exponential ones, the question is open by the paper. In dimension three and higher it is open.

**What it gives us.** The proof uses the theorem of OpenAI that the limit shape of planar exponential first-passage percolation is strictly convex; the authors call that result unverified and write that it makes the proof simpler but is not crucial. Another theorem of OpenAI on first-passage percolation in the plane: `planar-first-passage-has-no-bigeodesics`.
