---
rg: 2
id: nilradical-kourovka-20-47
kind: claim
title: A free group of rank seven has a faithful, minimal, strongly proximal action on the Cantor space that is not topologically free (Kourovka 20.47, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-20-47/),
[Lean theorem `K2047.kourovka_20_47`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem2047/K2047/Theorem.lean#L15),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/20.47.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. One AI agent of our project has read the written proof line by line and found no gap (16 December 2026). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

The free group `F_7` acts by homeomorphisms on the Cantor space `Y` such that

1. the action is faithful;
2. every orbit is dense;
3. for every probability measure `μ` on `Y` and every point `y`, the point mass at `y` is a limit of translates `gμ`;
4. the points with trivial stabilizer are not dense.

Points 2 and 3 say that the action is minimal and strongly proximal. In the construction, not in the final statement: three of the seven generators fix the same nonempty open set pointwise.

## The question

Kourovka Notebook 20.47, A. Le Boudec and N. Matte Bon, 2022: let a finitely generated free group act faithfully, minimally and strongly proximally on a compact space. Is the action topologically free? **Answer: no.** The question is answered as printed, by an example of rank seven.

## The idea

The space has two parts. In the first, points are two-sided infinite lines of letters, and a generator moves along the line if the next letter allows it. Every reduced word is written on some line, so the action is faithful. The second part is the space of binary sequences; four generators only write digits in front there and so push everything into any small set. Three more generators carry mass from the lines to the sequences, and they fix every sequence that starts with 1. Each step moves at least a third of the remaining mass, so in the end almost all mass is where the first four can concentrate it. Strong proximality moves only the mass, not a whole closed set, and this is why a fixed open set is allowed.

## What it means for us

- **More than asked.** An explicit rank, and the Cantor space as the space.
- **Our pages.** `kourovka-20-47-extreme-proximality-forces-topological-freeness` shows that the answer is yes under the stronger assumption of extreme proximality. The two results fit together: the example cannot be extremely proximal. Their record cites our partial result.
- **Next question.** Is there such an action of the free group of rank two? And does the answer stay no for every torsion-free hyperbolic group?
