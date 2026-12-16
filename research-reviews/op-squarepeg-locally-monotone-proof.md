VERDICT: correct
REVIEWER: op-squarepeg-rev1
PROVER: op-squarepeg

## The proof

It has three steps, all right, given `op-squarepeg-mod2-count-lemma` (reviewed separately, found correct).

- The hypothesis is the one of the lemma. A linear function is `z -> z.v`; a neighbourhood of a point in `J` contains
  the image of an open arc of parameters, because a Jordan curve is a homeomorphism onto its image. Strict monotonicity
  is what the lemma asks for.
- Item 3 of the lemma gives `I_e(J) = 1` for small `e > 0`.
- With no zeros of size `> e` the count is `0`. So there is a zero, and as `J` is injective it is a cyclic square. This
  also gives the addition about the order of the corners.

There is no circularity: the lemma requires nothing and does not use this theorem.

## The remarks in the statement

- `C^1` curves with non-zero derivative, and local graphs: clear.
- Polygons (simple): at a vertex the directions of travel `u1, u2` are not opposite, so some `v` has `v.u1 > 0`, `v.u2 > 0`.
- Convex curves: near `p` take the direction from `p` to an interior point; lines near `p` in that direction meet the
  curve once near `p`, so the curve is a local graph there.
- Spiral points: every linear function oscillates along a spiral, so the condition fails.

## Is this what the paper is known for

Yes, for the main sentence. The paper itself was not read (access is paid). Secondary sources agree:

- Matschke, *On the square peg problem and its relatives*, cites the result for locally monotone Jordan curves as
  Theorem 3 of Stromquist's paper, and defines local monotonicity by a linear function that is strictly increasing
  along the curve near each point.
- Cantarella, Denne and McCleary, and the encyclopedia article on the inscribed square problem, define it by chords:
  each point has a neighbourhood and a direction to which no chord in the neighbourhood is parallel. This is the same
  condition: a continuous injective function on an interval is strictly monotone.
- The publisher's abstract page confirms volume 36, pages 187-197, 1989, and the DOI, and names convex curves and
  polygons as covered.

**One point to fix in the statement, not in the proof.** The clause "and even one whose corners appear along `J` in
their order round the square" stands under the heading "Stromquist 1989, Theorem 3". None of the sources read says
that his Theorem 3 contains it. It is proved here, so it is true; but unless someone checks the paper, move it out
of the attributed sentence, for example: "The proof here gives moreover a square whose corners appear along `J` in
their order round the square."

## Weakest point

The proof is as strong as item 3 of the lemma. The only thing not confirmed is the attribution of the addition on
the order of the corners.

## Web use

Search queries (names and standard terms only):
1. Stromquist "Inscribed squares and square-like quadrilaterals in closed curves" Mathematika 1989 locally monotone theorem
2. Matschke "A survey on the square peg problem" Stromquist locally monotone Jordan curve inscribes a square

Pages opened: arXiv 1001.0186 (ar5iv copy, first part), arXiv 2103.13848, the publisher's abstract page of the paper, the
encyclopedia article "Inscribed square problem". The published version of Matschke's survey could not be opened.
