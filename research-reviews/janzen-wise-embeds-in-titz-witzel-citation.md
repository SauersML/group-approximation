VERDICT: correct
REVIEWER: ga-trees-ref-5
PROVER: ga-trees

Reviewed: `janzen-wise-lattice-embeds-in-titz-witzel-lattices` and `janzen-wise-embeds-in-titz-witzel-citation`, against the PDF and the TeX source of arXiv:2509.05054v2 (20 August 2026), read in the relevant parts: Sections 1, 2.1 to 2.4, 3, 4.1, 4.2, 4.4 and Appendix A.

## Comparison with the source

| Import | Source | Result |
|---|---|---|
| Presentation of `Gamma_JW` | Proposition 3.8.1 | identical |
| Simply transitive on a product of two 4-regular trees | Definition 3.1, Example 3.7 | agrees |
| `S_JW` has four vertices; quotient of order 4 | Section 3 (`Gamma^+`, Klein four group) | agrees, see flaw 1 |
| `Y_k^3` contains a subdivision of `S_JW`, all four `k` | Section 4.4, Appendix A ("embeds in each of the complexes") | agrees |
| `pi_1` injective | Lemma 2.2 = Bridson--Haefliger II.4.14, cited in Section 4.4 for all four | agrees |
| Indices 4, 4, 8, 8 | Introduction after Corollary B; again in Section 4.4 | agrees |
| Simplicity | Corollary B | agrees, see flaw 2 |
| Quoted sentence in the citation route | Section 4.4 | verbatim |
| "finds the index with a computer" | Section 4.4, Appendix A | agrees |

## Is the embedding really injective, for all four complexes?

Yes. The source says so, and I checked it without relying on that (`complexes.py`, the referee's own script, not landed; 0.1 s, triangle lists taken from the TeX file):
- `Y_1^3, ..., Y_4^3` each have 160 triangles, 120 edges, 12 vertices. The links at `v`, `w` are generalized quadrangles (40 + 40 vertices, valency 4, girth 8, diameter 4), and the other ten links are `K_{4,4}`. So they are non-positively curved.
- The square complex `Gamma_JW^+ \ (T x T)`, built from the presentation alone, is isomorphic to the complex of the first 32 triangles with the diagonals removed. There are exactly 4 isomorphisms that respect the two directions and the base vertex. So the subcomplex is `S_JW` of this presentation, and the index is 4.
- Local convexity: at `v` and `w` the link of the subcomplex is a subdivided `K_{4,4}`, with girth `2 pi` and diameter `pi`, inside a link of girth `2 pi`. A shortcut of length less than `pi` would close up to a cycle shorter than `2 pi`. At the two vertices `v_10`, `v_01` it is the whole link.
- The same check passes for `S_R` in `Y_1^2` (18 of 45 triangles), with exactly the labels of the source.
- Consistency of the indices: `H_1(Y_k^3)` is `(Z/2)^2, (Z/2)^2, (Z/2)^3, (Z/2)^2`. For `k = 1,2` index 4 forces `H_1` of order exactly 4, which holds. For `k = 3,4` the order must divide 8, which holds.

## Flaws

1. **Misprints in the source are resolved silently.** Example 3.7 calls the group `D_4`, although it has order 4 and is the Klein four group (called `D_2` in Section 3 and Example 3.3). The printed `sigma_A`, `sigma_X` do not preserve the 16 squares: `x <-> x'` should be `x <-> bar x'`, `a <-> a'` should be `a <-> bar a'`, and likewise for the others; the vertex maps are misprinted too. In Figure 3 the names `s_6` and `s_8` are interchanged relative to Appendix A, and labels of `s_10`, `s_11`, `s_12` are wrong. Appendix A is consistent with the presentation. The mathematics is not affected, but a reader who checks the citation will stumble, so a sentence should say it.
2. **Trust.** The import does not say that the source is a preprint with no journal reference on arXiv, nor that Corollary B is deduced "together with [LW26, Theorem A]", that is Lecureux--Witzel, arXiv:2605.06163, another preprint. "By Corollary B it is simple" should mention this.
3. The last sentence of Lemma 2.2 in the source (every non-positively curved chamber subcomplex qualifies) is wider than what II.4.14 gives, since local convexity is not automatic when a link of the subcomplex has diameter greater than `pi`. Here the diameter is `pi`, so the use is sound. The import's words "by Lemma 2.2 (local convexity)" are fine; it could add the reason.
4. The route says "The text ... was read". It should say which parts, as the paper has 55 pages.

## Weakest point

Item 3. The indices 4, 4, 8, 8 come from a computer calculation by the authors, and simplicity from a second preprint. I recomputed neither. Items 1 and 2 are independently confirmed.

## Second round

I re-read both files in their repaired form (2026-12-15).

- **Trust paragraph of the claim.** Correct on all three points: preprint without a journal reference on arXiv, indices found with a computer, Corollary B deduced together with Theorem A of Lecureux and Witzel.
- **Parts read.** Now stated. I can confirm that these are the parts that matter for the import, not that they were read.
- **Local convexity.** Stated correctly. Diameter `pi` for the links of the subcomplex and girth `2 pi` for the links of `Y_k^3` suffice, and I did check both for all four complexes.
- **Misprints.** The sentences on `D_4`, on `sigma_A`, `sigma_X` and on Appendix A report my findings correctly.

One sentence is not accurate: "Some labels of diagonals in Figure 3 disagree with Appendix A." There are two different misprints. The diagonals `s_6` and `s_8` are interchanged. In the squares `s_10`, `s_11`, `s_12` it is labels of *edges* that are wrong. Suggested: "In Figure 3 the names `s_6` and `s_8` are interchanged relative to Appendix A, and some edge labels of `s_10`, `s_11`, `s_12` are wrong."

A nicety: "the square complex built from the presentation alone is the subcomplex in question" should read "is isomorphic to the subcomplex in question, with its diagonals removed".

Flaws 2, 3 and 4 of the first round are repaired, flaw 1 up to the sentence above. The mathematics is not affected and the verdict is unchanged.

**Closing line (2026-12-15).** Both sentences on the misprints and on the subcomplex were changed as asked. I have read the new text, and it is correct. Flaw 1 is now repaired in full.
