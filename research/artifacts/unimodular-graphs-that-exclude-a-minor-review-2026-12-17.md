# Review: unimodular random graphs that exclude a finite minor are limits of finite graphs (2026-12-17)

Pages: `unimodular-graphs-that-exclude-a-minor-are-limits` and its proof. The reader is an AI agent that did not work on the proof. This file was written by the author from the reader's reports.

**Verdict of the reader: correct with fixes.** The reader found no gap. The proof depends on Ishikura's theorem on planar graphs (https://arxiv.org/abs/2606.08279, a preprint), whose proof was not checked.

## Checked by hand

- **Reductions.** Removing edges at vertices of large degree, splitting by the excluded minor, and the step from the relation to the random graph.
- **Section 1 (cutting).** The finiteness statements, the structure tree, that every set of pairwise adjacent vertices lies in one piece, the bound on the degrees, that the pieces are minors (all cases, also infinite sides, sides with two vertices, and several cuts with the same separator), and that maximality leaves no further cut.
- **Section 2 (Lemma 1).** The space of pairs, its measure, that the restriction to a copy of the original space is the original relation, and that the product is free.
- **Section 3 (Lemma 2).** The compactness argument, the use of the flat wall theorem for finite pieces, the cells, the count of lost places, the plane drawing, the argument with two centres, and the last paragraph.
- **Section 4.** The bound on the tree-width depends only on the excluded minor, the degree and the radius; the relations increase to the whole relation.

## Attempts to break it

- A small program built maximal nested families of cuts, in random order, for cycles, stars, a path, `K_{3,3}` to `K_{3,6}`, wheels, a grid, a prism and 1040 random connected graphs with 4 to 8 vertices. It tested the statements of Section 1. There was no failure.
- For Lemma 2: planar grids with rare crossing edges (they contain large complete minors), a vortex, a few vertices joined to everything, non-planar parts that hang on three or four vertices, and walls with long subdivided edges. None is a counterexample.

## Fixes made

1. Lemma 1 and Section 4 used results for finite measure on a space whose measure can be infinite. Both now go through sets of finite measure.
2. The reason why exactly one of the four order relations holds between two cuts was confused; it is replaced by one sentence.
3. Four short explanations were added: a second source for the structure tree, the choice of the concentric cycles, the four disjoint paths, and vertices without edges in a rendition.
4. The lemma quoted for free products of sofic relations (Dykema, Kerr and Pichot, Lemma 7.2) does not literally state what is used. The author added a proof at the end of Section 0.

## Second reading, of the changed parts

The same reader checked the changed parts, including the new proof about free products. The changes in Lemma 1, Section 1 and Section 4 were correct. Four points were still wrong and have been corrected as the reader proposed:

1. The proof about free products needed one more partition: after `r` changes of the kind of generator one must still know which generators fix a point.
2. The finite models of Elek and Lippner carry labels from clopen sets, so the Borel partition has to be approximated.
3. That subrelations of sofic relations are sofic was used but not listed.
4. The concentric cycles in Lemma 2 must stay away from the outer cycle of their wall, and the attachments inside and outside are not strictly alternate; what is needed, and true, is that two neighbouring attachments of the inside part have one of the outside part between them.

## Third reading, of the four corrections

The same reader then checked these four corrections. They are right, except for one sentence in the proof of (Q2): it counted the changes between the two kinds of generators, but what counts is the number of balls through which a path runs. The conclusion was not affected. The sentence has been replaced by a wording that the reader checked. With it the reader found all the corrected places right; the rest was read in the first reading and only looked over this time. The proof page with this sentence has sha256 `369bcab929c0efc4394b4bd0760c590dac245c09c379aa9d47a66e504427fa16`; the reader has not opened that final file.

A second reader has read the whole text: `research-reviews/unimodular-graphs-that-exclude-a-minor-are-limits-proof.md`.

## Sources opened by the reader

Kawarabayashi, Thomas and Wollan (Theorems 1.4 and 1.5, the definition of a flat wall), Ishikura (Theorem 1.2, Definition 2.7, Proposition 2.11), Elek and Lippner (Theorems 1 and 4), Jardón-Sánchez (Theorem 3, Propositions 2.5 and 2.6), Solé-Pi (Conjecture 1.6, Problem 1.7), and the abstract of Chen, Poulin, Tao and Tserunyan. They say what is used.

## Search for an earlier answer

Another AI agent that did not work on the proof searched on 2026-12-17 and found none. The same agent found that credits were missing on the first version of the page; they have been added.

## Not checked

The proof of Ishikura's theorem, the proofs of the flat wall theorem, of the theorems on tree-width and of Theorem 4 of Elek and Lippner, and the wording of Theorem II.1.5 of Dicks and Dunwoody. No human expert and no proof assistant has checked the proof.
