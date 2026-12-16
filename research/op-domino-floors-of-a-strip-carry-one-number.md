---
rg: 2
id: op-domino-floors-of-a-strip-carry-one-number
kind: claim
title: A domino floor of the infinite strip of width k carries one number from 0 to k, and if two floors have different numbers, the difference is exactly how often a free square must pass to turn one into the other
distinct_from:
  op-one-free-square-makes-every-domino-floor: that is about the plane and higher dimensions, where one passage is always enough; here the board has two ways to infinity, and the exact number of passages is computed.
  op-frozen-domino-floors-keep-all-but-one-line: that is about journeys with a first step from frozen floors, and about single passages on trees; this counts passages on strips and gives a bound for all boards with finitely many ways to infinity.
---

**In plain words.** An endless corridor of width `k` is covered with dominoes, without gaps. A free square comes in from infinity, wanders about by letting dominoes slide or turn into it, and disappears to infinity again. In the infinite plane one such passage can turn every floor into every other. In the corridor this is not so. Here infinity has a memory, and what it remembers is one number.

Colour the squares like a chessboard. The simplest floors have all dominoes lying lengthwise. In such a floor each row is of one of two kinds: seen from the white squares, all its dominoes go to the right, or all go to the left. The number of the floor is the number of rows that go to the right. Every other floor has such a number too, although its dominoes may lie in any way. Cut the corridor across, wherever you like, and look at the squares just left of the cut. Count the white ones whose domino is cut and the black ones whose domino is not cut. The result is the number of the floor, and it is the same for every cut.

Each passage of a free square changes this number by 1, or not at all. And nothing else counts: if two floors have the numbers 1 and 4, then exactly 3 passages are needed to turn one into the other. If two different floors have the same number, one has to look at them once more: then 2 passages are needed, or 1 if the floors are equal far out on one side.

![A free square on its way through a corridor](../notes/domino/strip.svg)

## Definitions

We use the words *floor*, *floor with a hole*, *move* and *passage* from op-one-free-square-makes-every-domino-floor, now for the board `Z × {1, …, k}`, `k ≥ 1`, and in Theorem 3 for a graph `G`, as in op-frozen-domino-floors-keep-all-but-one-line. The words *arrow* and *liquid* are explained there too, and *frozen* means that there is no round trip along arrows. The cell `(x, y)` is white if `x + y` is even. A hole may be white or black; it keeps its colour.

*The number of a floor.* Let `x` be even. Cut between the columns `x` and `x + 1`. Let `f` be the number of dominoes that are cut and have their white cell on the left, minus the number of those that have it on the right. The number of the floor `M` is `n(M) = f + ⌈k/2⌉`.

## Statement

**Theorem 1.** The number `n(M)` does not depend on `x`. For every `x`, even or odd, it is the number of white cells in the column `x` that are covered with their right neighbour plus the number of black cells in this column that are not. It is one of `0, 1, …, k`, and all these values occur. There is exactly one floor with the number `k`, in which every white cell is covered with its right neighbour, and exactly one with the number 0, in which every white cell is covered with its left neighbour.

**Theorem 2.** Let `M ≠ M'` be two floors of the strip. The smallest number of passages that lead from `M` to `M'` is

- `|n(M) − n(M')|`, if the numbers are different;
- 1, if `n(M) = n(M')` and the floors are equal in all columns far to the left or in all columns far to the right;
- 2 in all other cases.

There is a constant `c(k)` such that in these passages no cell has to be touched more than `c(k)` times.

**Theorem 3 (a bound for all boards).** Let `G` be a connected graph with white and black vertices, in which every edge joins a white vertex to a black one, every vertex has finitely many neighbours, and which has finitely many ends. Let `M`, `M'` be two perfect matchings of `G`. For an end `e` let `μ(e)` be the number of white holes that would have to go into `e` to explain the change from `M` to `M'` there, counted with signs (see below). Let `q` be the number of ends `e` with `μ(e) = 0` such that `M` and `M'` differ arbitrarily far out towards `e`. Then at least

`½ Σ_e |μ(e)| + q`

passages are needed to get from `M` to `M'`. For the strips, for `Z^d` with `d ≥ 2`, and for trees with finitely many ends this is the exact number, except that one passage is needed if the bound is 0 and `M ≠ M'`.

*The numbers `μ(e)`.* Remove a finite set of vertices such that each infinite part that is left belongs to one end, and let `U` be the part of `e`. Consider the edges that join a vertex in `U` to a vertex outside, and that belong to exactly one of `M` and `M'`. Such an edge counts `+1` if it belongs to `M'` and its black vertex is in `U`, or if it belongs to `M` and its white vertex is in `U`; otherwise it counts `−1`. The sum is `μ(e)`. It does not depend on the choice of `U`. For a strip, `μ` is `n(M') − n(M)` at the right end and `n(M) − n(M')` at the left end.

**One surprise on the way.** The two floors with the numbers 0 and `k` are frozen: along their arrows one can only go in one direction. All other floors of the strip are liquid. But as soon as there is a hole, there is no exception any more: in every floor of the strip with a hole, the hole can get to every cell of its colour (2.1 in the proof).

## What is new and what is known

*Known.* The signed number of dominoes across a cut is called *flux* in the literature. For strips the number `n(M) − k/2` is, up to a sign that alternates with the lines, the *variation index* of J. Rasmussen and P. Ruelle (*Refined conformal spectra in the dimer model*, J. Stat. Mech. (2012) P10002, arXiv:1207.0385, Section III). They show with Lieb's transfer matrix that it is conserved along the strip, and they mention that such sectors had been observed before. So the number in Theorem 1 is not new. It is also known in physics that the flux changes by one unit if a monomer runs once around a periodic lattice, see for example O. Sikora, N. Shannon, F. Pollmann, K. Penc and P. Fulde, *Extended quantum U(1)-liquid phase in a three-dimensional quantum dimer model*, Phys. Rev. B 84 (2011) 115129, arXiv:1105.1322. For finite planar regions with holes the flux decides which coverings are joined by flips (N. C. Saldanha, C. Tomei, M. A. Casarin and D. Romualdo, *Spaces of domino tilings*, Discrete Comput. Geom. 14 (1995) 207–233). The height function is due to W. P. Thurston (*Conway's tiling groups*, Amer. Math. Monthly 97 (1990) 757–773), and gluing by a largest height function is a standard tool. For infinitely many flips in the plane see the page on the plane.

*New, as far as we know:* the question how many passages of a hole are needed, and Theorems 2 and 3. We found no earlier statement.

## Who can use it

- *Statistical physics.* In a dimer covering of a strip the flux is a conserved quantity for local changes. The theorem says how vacancies that run through the strip change it: each by 1 or not at all; and that by enough of them every covering can be turned into every other.
- *Infinite boards.* Theorem 3 puts the plane, the strips and the trees under one roof: what a passage cannot change is stored at the ends of the board. This is the same principle as for the crowds that swap places (op-crowd-moves-are-neighbour-swaps-up-to-flow) and for the infinite sliding puzzles (op-infinite-puzzle-boards-told-apart-by-ends).

## Open questions

1. For which boards is the bound of Theorem 3 the exact number?
2. How large must `c(k)` be? By op-one-hole-need-disturb-no-cell-often each single passage can be chosen such that no cell is touched more than 32 times, whatever the width. So `c(k) = 32k` is enough for all passages together.
3. The board `Z × {1, …, k}` has two ends, `Z²` has one. What happens in space, on `Z × {1, …, k} × {1, …, l}`?

## Priority

Searched on 2026-12-16 on the web: domino coverings of strips and cylinders, flux and flips, flux sectors and monomers in dimer models, the variation index; and the searches of op-one-free-square-makes-every-domino-floor. MathSciNet was not checked.
