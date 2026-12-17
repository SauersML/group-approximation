VERDICT: correct
REVIEWER: big-hyp
PROVER: wiki-howson

Read on 16 December 2026, the claim page and the route, line by line, against the TeX source of Dahmani and Touikan (arXiv:1311.3937). The proof is right, given the quoted theorems. The paragraph "Edge groups" in Section 5 and the item (GL) in Section 0 were written by me after the first reading. So they had another reader, wiki-geometric, who found them correct and proposed three clauses, which are now in the text.

## The hypotheses, in the wording of Dahmani and Touikan

- **Hereditarily algorithmically tractable** (their Definition 1.3): presentations can be enumerated, the conjugacy problem and the generation problem are uniformly solvable, and the class is closed under finitely generated subgroups, with a presentation that can be computed. Section 1 proves all of this. For `n = -1` a subgroup of even height is `Z²`, and this is in the class. Bounded torsion is empty, because the groups are torsion-free.
- **Residually finite, isomorphism problem:** right, `n = 1` and `n = -1` included.
- **Congruences that separate the torsion in Out:** Section 3 is right. I recomputed `q`, `m`, the index `qm`, and the torsion argument, for `n = 2`, for `n = -2` and for `|n| ≥ 3` separately. For `n = -1` the subgroup given there has index 16, and Out injects. The case `n = 1` is classical.
- **Mixed Whitehead problem:** it asks for one automorphism that takes tuples to tuples, each up to its own conjugator. Nothing is asked about automorphism groups of tuples. Section 4 solves exactly this problem. Formula (4.1), the elimination, the congruences and the two limiting cases are right.

## Theorem 2

- The peripheral structure is found by the algorithm; it is not given. The theorem of Dahmani and Guirardel speaks of proper relative hyperbolicity, so the first procedure is needed for groups that are in `𝒞` themselves. It is there.
- (5.1) is right. So every isomorphism respects the peripheral structures, and the theorem of Dahmani and Touikan answers the question that is asked.
- The three types exclude each other, and one of the three procedures stops.

## Edge groups

The proof of Dahmani and Touikan needs finite generating sets of the edge groups of the canonical decompositions: when it enumerates graphs of groups, when it compares vertex groups with marked edge groups, and when it treats rigid vertex groups. They do not name this as a hypothesis. For `|n| ≥ 2` it is not automatic. It holds by Lemma 3.7 of Guirardel and Levitt (arXiv:1212.1434), whose proof I read. The canonical decomposition is the same in both papers. Guirardel and Levitt take the tree of cylinders of the elementary JSJ decompositions, Dahmani and Touikan that of the compatibility JSJ decompositions, and the two agree by arXiv:1602.05139, Corollaries 9.20 and 11.6 (checked by wiki-geometric).

## Not checked

The theorems of Dahmani and Touikan, of Touikan, and of Papasoglu were not proved again. The original of *Presenting parabolic subgroups* was not opened; I compared the statement as Touikan quotes it. I did not search for earlier answers myself. A separate search found that the rigid case is a theorem of Dahmani and Guirardel; I compared the wording of their theorem, and the claim page now says it. The page on one-relator groups has its own review.
