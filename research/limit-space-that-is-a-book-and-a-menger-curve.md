---
rg: 2
id: limit-space-that-is-a-book-and-a-menger-curve
kind: claim
title: "What some contracting groups that are not amenable look like: their limit spaces are books whose pages are copies of the whole book, and as a topological space each of them is the Menger curve"
distinct_from:
  expanding-covering-with-nonamenable-monodromy-group: "That constructs the covering f : M -> M and proves that its monodromy group is not amenable. This says what the space M is."
  contracting-group-that-is-not-amenable: "That finds the family of groups. This describes and draws their limit spaces."
  dimension-two-decides-amenability-for-marked-groups: "That computes the conformal dimension of these spaces, which decides about amenability. This is about the topology, which does not."
artifacts:
  - research/artifacts/ga-limit-space/levels.svg
  - research/artifacts/ga-limit-space/level-two.svg
  - research/artifacts/ga-limit-space/level-three.svg
  - research/artifacts/ga-limit-space/level-five.svg
  - research/artifacts/ga-limit-space/open-book.svg
  - research/artifacts/ga-limit-space/draw1.py
  - research/artifacts/ga-limit-space/draw4.py
  - research/artifacts/ga-limit-space/check.py
---

A *contracting group* acts on the tree of all finite words in a finite alphabet, and far down in the tree each of its elements does only one of finitely many things. Every such group has a *limit space*: a compact space with a map to itself that folds or wraps it over itself. For the group of the polynomial `z^2 - 1` this is the Basilica, for the towers of Hanoi it is the Sierpinski gasket. In December 2026 `contracting-group-that-is-not-amenable` gave such groups that are not amenable; no earlier ones were found. What do *their* limit spaces look like?

![Level five of the smallest one](artifacts/ga-limit-space/level-five.svg)

*Level five of the smallest one: 3125 edges, five colours for the five pages. Every edge is a small copy of the whole picture.*

## The group with five letters

The alphabet `X` has five letters: two *yes-letters* `Y = {1, 2}` and three *fresh letters* `F = {3, 4, 5}`. The group has two kinds of generators, one of each kind for every even permutation `q` of the five letters:

- `q` changes the first letter of a word and nothing else.
- `m(q)`, the *marked copy*, runs along the word as long as it reads yes-letters. At the first fresh letter it stops and lets `q` change the next letter: `m(q)(1 2 2 1 4 x w) = 1 2 2 1 4 q(x) w`.

More generally, let `G(d; a, b)` be the group with `d >= 5` letters, `a >= 1` yes-letters and `b >= 1` fresh letters, `a + b <= d`. (The other letters are blank: if `m(q)` meets one before a fresh letter, it does nothing.) The group is contracting, and the generators are its nucleus. `G(5; 2, 3)` is not amenable (`dimension-two-decides-amenability-for-marked-groups`). The groups in `contracting-group-that-is-not-amenable` are the `G(d; N, N)`.

## Theorem 1: the book

Let `J` be the limit space of `G(d; a, b)`. Its points are the left-infinite words `... x_3 x_2 x_1`, and two different words are the same point exactly if they are

    ... y y' y'' f x w     and     ... y y' y'' f x' w

with yes-letters to the left of one fresh letter `f`, and any letters `x`, `x'` behind it.

1. **`J` is a book with `d` pages. Every page is a copy of `J`, and all pages are glued together along one and the same set, the spine.** The spine is a Cantor set if `a >= 2`. In each page it is the set `A` of the words that end in "yes, yes, ..., yes, fresh". The map of `J` to itself closes the book: it lays all pages on top of each other.
2. **The Schreier graphs are pictures of it.** Let `Delta_0` be one edge, with a left end E and a right end A. To get `Delta_(n+1)`, take `d` copies of `Delta_n` and glue them along their free A-ends. In the `a` yes-pages the E-ends become the new free E-ends, in the `b` fresh pages they become the new free A-ends. Then the edges of `Delta_n` are the words of length `n`, and two words are neighbours in the Schreier graph of the group exactly if their edges have a common end. `J` is the inverse limit of the `Delta_n`.
3. **`J` is connected, locally connected and has dimension 1. If `a, b >= 2`, then it is homeomorphic to the Menger curve.** If `a = 1` or `b = 1`, it is not.

![The first levels](artifacts/ga-limit-space/levels.svg)

*From one edge to level three. In level two the five centres of the pages and the three points of the spine already form the graph `K_(5,3)`: no such book fits into the plane.*

![The open book](artifacts/ga-limit-space/open-book.svg)

*The book opened: five pages, each with the picture of level three on it, sewn together at the twelve points of the spine. Together this is level four.*

The first picture is an honest shadow: it is the image of `J` under one continuous map to the plane (up to the size of the smallest edges), and different pages cross in it although they meet only at the spine. In space the pages can be bent apart.

## Theorem 2: the covering

`expanding-covering-with-nonamenable-monodromy-group` constructs a locally expanding covering map `f : M -> M` of degree 1500 of a compact space whose iterated monodromy group is not amenable. Nekrashevych, Pilgrim and Thurston had written that no such example is known. The page says: "we do not have a nice picture" of `M`. Here is one.

**`M` is the Menger curve.** So:

> **The Menger curve has a locally expanding covering map onto itself, of degree 1500, whose iterated monodromy group is not amenable.**

## The surprise

The Menger curve is the space that one gets from a cube if one drills square holes through it in all three directions, again and again, and keeps the edges. Karl Menger found it in 1926 because every curve, however wild, fits into it. The strangest expanding covering that we know lives on the most universal of all curves. And the topology does not see the difference between the groups: `G(5; 2, 2)`, for which we do not know whether it is amenable, `G(5; 2, 3)`, which is not, and `G(246; 82, 82)` all have the *same* limit space, up to homeomorphism. What differs is the geometry: how large the pages must be drawn so that they fit at the spine. The exact measure for this is the conformal dimension, and there the border is exactly 2 (`dimension-two-decides-amenability-for-marked-groups`).

## Why it is the Menger curve

By a theorem of R. D. Anderson (1958) the Menger curve is the only compact connected locally connected space of dimension 1 that has no local cut points and no open piece that fits into the plane. The last point is easy to see: take three points of the spine and three pages. In each page the three points can be joined by a tripod that does not touch the spine elsewhere. The three tripods together are the graph `K_(3,3)`, the three houses with water, gas and electricity, and it is not planar. As every small piece of `J` contains a whole copy of `J`, no small piece is planar. There are no local cut points because a page is held at a whole Cantor set of points: if one of them is taken away, the others still hold it. This is where one needs two yes-letters. With one yes-letter the pages hang together at finitely many points, and there the space can be cut.

## Compared with the classical pictures

| Group | Limit space | Two pieces of the same size meet in | Planar? | Dimension: topological, conformal |
|---|---|---|---|---|
| `z^2 - 1` | Basilica | at most a few points | yes | 1, 1 |
| towers of Hanoi, three pegs | Sierpinski gasket | at most one point | yes | 1, 1 |
| Nekrashevych's group with 8 letters | Sierpinski carpet | a side, or a point | yes | 1, less than 2 |
| `G(5; 2, 3)` | Menger curve | a Cantor set (or nothing) | nowhere | 1, 2.269... |

The first two are *finitely ramified*: one can cut out a piece with finitely many cuts. Their groups are generated by automata of bounded activity. Every contracting group generated by an automaton of polynomial activity has a limit space of conformal dimension 1 and is amenable ([arXiv:2305.14545v4](https://arxiv.org/abs/2305.14545v4)). The groups with gasket and carpet are in Section 5 of [arXiv:2304.11232](https://arxiv.org/abs/2304.11232) (Nekrashevych). Hyperbolic groups know the same spaces: if the boundary is connected and has dimension 1, and the group does not split over a finite or virtually cyclic subgroup, then the boundary is the circle, the Sierpinski carpet or the Menger curve (Kapovich and Kleiner, 2000; see `kapovich-kleiner-one-dimensional-boundary-classification`).

## What is known in general

Part of Theorem 1, item 3 follows from general theorems. The limit space of a finitely generated self-replicating contracting group is connected and locally connected (Nekrashevych, *Self-similar groups*, 2005, Section 3.5). It has dimension 1 exactly if the group is the faithful quotient of a contracting group that is virtually free (arXiv:2304.11232, Theorem 4.4); here this is the free product of the two finite groups of generators. The proof on the page is independent of them for `J`. We found no earlier contracting group whose limit space is shown to be the Menger curve, and no earlier locally expanding self-covering of the Menger curve (searches on 16 December 2026: this repository, five web searches, the texts of arXiv:2304.11232, 2305.14545v4 and 2610.19260v1 searched for the word; excerpts only for other papers). Expanding *branched* maps on Menger-like spaces are known (Haissinsky and Pilgrim, [arXiv:1011.0085](https://arxiv.org/abs/1011.0085)).

**Status.** Proved in `limit-space-that-is-a-book-and-a-menger-curve-proof`. One AI agent of the project who had not seen it before (ga-limit-space-ref-1) read this page and the proof line by line and found the theorems correct (one missing case in Section 9 was added); it also read the repairs. Read by AI agents, by no human expert.

**What stays open.**

- Is there a smaller covering of this kind? The degree 1500 comes from the proof that the group is not amenable, not from the space.
- Which spaces are limit spaces of contracting groups that are not amenable? Is there one that fits into the plane?
- Is `G(5; 2, 2)` amenable? Its limit space has conformal dimension exactly 2.

## Attempts

- *A local argument for the covering.* The first plan for Theorem 2 was to find one `K_(3,3)` in `M` and to lift small copies of it through `f^n`. This needs loops of the graph that act trivially on the words, and a letter whose stabiliser in `K` is trivial; there is none. What works is to build the graph inside a given tile, from three letters that differ only in the first coordinate.
- *A forgotten class.* In the first draft the list (7.1) of the proof had three types. The fourth (a letter of kind 4, which stops `m(q)` but is still moved by it) was missing. With it, the three letters in Section 9 must not have kind 4.
