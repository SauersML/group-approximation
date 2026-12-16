---
rg: 2
id: op-frozen-domino-floors-keep-all-but-one-line
kind: claim
title: A periodic domino floor of the plane is frozen exactly when no two dominoes form a square, and then a free square that starts there changes at most one line; on trees this is always so
distinct_from:
  op-one-free-square-makes-every-domino-floor: that shows that everything is possible if the journey has no first step or starts from a liquid floor; this finds the periodic frozen floors of the plane and shows exactly what is possible from them, and on trees.
---

**In plain words.** A periodic floor of dominoes covers the infinite chessboard. A free square has just come in from infinity. What can it do before it leaves again? Look for two dominoes that lie side by side and form a square. If there are such dominoes somewhere, the free square can turn the floor into every other floor. If there are none, it can change only one line of dominoes, from infinity to infinity, or nothing.

The periodic floors without such squares are easy to describe. They are staircases: along each diagonal all dominoes lie in the same way, and for each diagonal there are two possibilities.

![A frozen floor before and after the journey](../notes/domino/frozen.svg)

On a board that looks like a tree there are no round trips at all. There even a free square that comes from infinity without a first step changes at most one line.

## Definitions

We use the words of op-one-free-square-makes-every-domino-floor: floor, hole, move, journey, passage, arrow, liquid, periodic, start. Except for *periodic*, they make sense for every connected graph `G` with white and black vertices in which every edge joins a white vertex to a black one and every vertex has finitely many neighbours. A floor is then a perfect matching of `G`.

A floor is *frozen* if there is no round trip `s_1 → s_2 → … → s_k → s_1` along arrows. A *line* for two floors `M`, `M'` is a double ray in `G` in which dominoes of `M` and of `M'` alternate, while `M` and `M'` are equal outside of it.

## Statement

**Theorem 1 (the plane).** Let `M` be a periodic floor of `Z²`. The following are equivalent.

1. `M` is liquid.
2. `M` is not frozen.
3. Somewhere two dominoes of `M` form a 2×2 square.

If `M` is frozen, then after a rotation of the board by a multiple of 90° every white cell is covered together with its right or its lower neighbour, and this choice is the same for all white cells on a diagonal in the direction `(1, 1)`. Every such choice for the diagonals, periodic or not, gives a frozen floor.

**Theorem 2 (frozen floors).** Let `M` be a frozen floor of a graph `G`, and let the hole have come in along a ray `… → w_2 → w_1 → w_0`. The floors that can be reached by journeys from this start are `M` and all floors that differ from `M` by exactly one line whose one half is the ray, up to a finite piece: for some `j` the line contains the edges `{w_{i+1}, M(w_i)}` and `{M(w_i), w_i}` for all `i ≥ j`. There are no others.

**Theorem 3 (trees).** Let `G` be a tree and `M ≠ M'` two floors of `G`. There is a passage from `M` to `M'` if and only if `M` and `M'` differ by exactly one line.

So in the plane one passage can do everything, and on a tree only one line. The difference is that the plane has only one way to infinity and many round trips.

## What is new and what is known

*Known.* The four families of staircase floors are the extreme cases in the theory of dimers: their mean slope lies on the boundary of the set of all slopes (see H. Cohn, R. Kenyon and J. Propp, *A variational principle for domino tilings*, J. Amer. Math. Soc. 14 (2001) 297–346, and R. Kenyon, A. Okounkov and S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006) 1019–1056). The description of these floors is known too: F. Impellizieri (*Domino tilings of the torus*, master's thesis, PUC-Rio 2015, arXiv:1601.06354, Theorem 2 and Corollary 6.2.1) shows that a floor of the plane in which no two dominoes form a square consists of parallel staircases or is one of the so-called windmill tilings, and that windmill tilings are not periodic. By his Proposition 6.2.2 a periodic floor has no such square exactly when its slope lies on the boundary. That a round trip in the plane surrounds two dominoes that form a square is a form of Thurston's theorem on flips (*Conway's tiling groups*, Amer. Math. Monthly 97 (1990) 757–773). We write out the proofs, because they are short.

*New, as far as we know:* Theorems 2 and 3, and the meaning of the squares for journeys of a hole. For the search see op-one-free-square-makes-every-domino-floor.

## Open questions

1. Is there a simple sign, like the squares in the plane, that shows whether a periodic floor of `Z³` is liquid? There are periodic floors of `Z³` that are neither liquid nor frozen. For example, cover the white cell `x` with `x + e_1`, `x + e_2` or `x + e_3` if `x_1 − x_2` is 0, 1 or 2 modulo 3. Then a white hole can never get to a cell with a larger sum of coordinates, but `x → x + e_2 − e_3 → x + e_1 − e_3 → x` is a round trip if `x_1 − x_2` is divisible by 3.
2. Which passages are possible on a board with exactly two ways to infinity? For strips of finite width see op-domino-floors-of-a-strip-carry-one-number.
