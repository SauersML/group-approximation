---
rg: 2
id: menger-curve-expanding-double-covering-of-itself
kind: claim
title: "The Menger curve covers itself twice by a locally expanding map, and two is the least possible number: the map forgets the last digit of a binary word, and the group behind it has four generators of order two"
distinct_from:
  expanding-covering-with-nonamenable-monodromy-group: "That covering has 1500 sheets and a monodromy group that is not amenable. Here the number of sheets is the question, and nothing is said about amenability."
  limit-space-that-is-a-book-and-a-menger-curve: "Those Menger curves are books with at least five pages, so the coverings there have at least five sheets. This one has two."
artifacts:
  - research/artifacts/ga-limit-space/double-covering-check.py
  - research/artifacts/ga-limit-space/double-covering.svg
---

The *Menger curve* is what is left of a cube if one drills square holes through it in all three directions, again and again in the smaller cubes. It is a curve, and every other curve fits into it. A map of a space onto itself is a *covering with `d` sheets* if over every small piece of the space there lie `d` exact copies of the piece. It is *locally expanding* if it makes all small distances larger, at least by a fixed factor. The circle has such a map with two sheets: double the angle.

**Theorem.** *There is a metric on the Menger curve and a locally expanding covering of the Menger curve onto itself with two sheets. There is none with one sheet.*

## The map

Write points as words of 0 and 1 that go on forever to the left. The map forgets the last letter. All that remains is to say which words are the same point. This is done by four small rules, which read a word from the left:

- `a`: change the first letter and stop.
- `t`: change the first letter, then do `b` to the rest.
- `b`: leave the first letter. If it is 0, do `c` to the rest; if it is 1, do `a`.
- `c`: leave the first letter. If it is 0, do `a` to the rest; if it is 1, do `t`.

Two words are the same point if, however long the end pieces that one compares, these are equal or one of the four rules turns the one into the other. In plain words: two different words are the same point exactly if, from the left, both run through blocks `01*` without end, with different third letters in all blocks, and then either stop somewhere in the pattern, or leave it by reading 1 or 00 in place of the next `01`; after that they either stop there, or differ in one more letter and agree from there on.

![A graph in the tiles](artifacts/ga-limit-space/double-covering.svg)

*Why this curve does not fit into the plane. Each dot is a piece of the curve: all points whose word ends in the four letters written next to it (inside any one piece one finds the same picture again, smaller). A line joins two pieces that touch (two more pairs touch, `0101 - 0111` and `0011 - 1010`; they are not needed and not drawn). Every orange dot is linked to every blue dot, seven times directly and twice through black dots. In the plane this cannot be drawn without a crossing. The crossing in the middle of the picture is not a point of the curve.*

## Why it works

- No point has more than two words. So the pieces of the space ("all words with the same last `n` letters") overlap at most two at a time, and the space has dimension 1.
- Each piece consists of two halves, which touch in infinitely many points, and each half of a half touches the neighbour again in infinitely many points. So no single point cuts a piece.
- Take away from a piece all points where it touches other pieces. What is left is still connected, and from inside one can walk to each of the points taken away. So a graph of touching pieces can be drawn inside the curve. The graph in the picture is the old puzzle of three houses and three wells. So no piece fits into the plane.
- By a theorem of R. D. Anderson (1958) a connected and locally connected compact space with these properties is the Menger curve.
- However the rules are combined, after enough letters only one of the four rules is still at work, or none. So the group is *contracting*. Each rule changes one of the first three letters of every word. So the group is *regular*. By a theorem of Nekrashevych the map that forgets the last letter is a locally expanding covering.
- With one sheet the inverse map would make all small distances smaller, and this is possible only on a finite set.

## What was known

Two web searches on 16 December 2026 (excerpts only) gave expanding maps of Menger spaces that are branched, so not coverings ([arXiv:1011.0085](https://arxiv.org/abs/1011.0085)), and coverings of the Sierpinski carpet by itself ([arXiv:2511.00897](https://arxiv.org/abs/2511.00897)). We found no earlier statement about the least number of sheets for the Menger curve. The dictionary between contracting groups and expanding coverings is due to Nekrashevych ([arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1), Theorem 2.19).

## Attempts

- Two random searches among pairs of small graphs with a two-sheeted covering between them found nothing. It is not known whether they could have found anything.
- The example was then found by testing a few groups of binary words generated by involutions: is the group regular, and is a graph of touching pieces on a small level not planar?
- A first plan for the proof used a stronger graph (every edge of `K_(3,3)` divided, and no other edges between the same pieces). A small search on levels 6 to 8 found none. With the statement about the border, `K_(3,3)` on level 4 is enough.

**Status.** Proved in `menger-curve-expanding-double-covering-of-itself-proof`. One fresh AI reader regards the proof as correct; small repairs in wording that the reader asked for were made afterwards and not read again. The theorems of Anderson and Nekrashevych are quoted, not checked. No human expert has read this, and there is no formal proof.
