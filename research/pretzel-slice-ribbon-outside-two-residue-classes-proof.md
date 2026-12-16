---
rg: 2
id: pretzel-slice-ribbon-outside-two-residue-classes-proof
kind: route
title: Import of Kim-Lee-Song, Non-slice 3-stranded pretzel knots, Corollary 1.2
target: pretzel-slice-ribbon-outside-two-residue-classes
requires: []
---

**Source.** M. H. Kim, C. Lee and M. Song, *Non-slice 3-stranded pretzel knots*, arXiv:2101.00865v1,
https://arxiv.org/abs/2101.00865; J. Knot Theory Ramifications 31 (2022), no. 3, 2250018. The arXiv
PDF was read on 2026-12-15. The journal version was not compared.

**Statement used.** Corollary 1.2: "Let K be a 3-stranded pretzel knot which is not of the form
P(a, −a − 2, −(a+1)^2/2) for a ≡ 1, 97 (mod 120). Then K is smoothly slice if and only if K is
ribbon." The paper takes `a >= 3` odd throughout.

**Where it comes from, as the sources state it.**
- All parameters odd: Greene-Jabuka, arXiv:0706.3398, Theorem 1.1 and Corollary 1.2.
- Some parameter `±1`: the knot is two-bridge, and Lisca's theorem applies (P. Lisca, *Lens spaces,
  rational balls and the ribbon conjecture*, Geom. Topol. 11 (2007), 429-472, Corollary 1.3 as cited
  by Lecuona; that paper was not opened).
- One even parameter: Lecuona, arXiv:1309.0550, Corollary 1.4, leaves only the family above with
  `a = 1, 11, 37, 47, 49, 59 (mod 60)`.
- Miller, arXiv:1604.02107, removes `a = 49 (mod 60)`, as quoted by Kim-Lee-Song.
- Kim-Lee-Song, Theorems 3.3 and 4.2, remove `a = 3 (mod 4)` and `a = 5 (mod 8)`. What is left is
  `a = 1, 97 (mod 120)`.

The claim also excludes mirror images. This is needed: the mirror image of `P_a` is not itself of the
form `P(a, -a-2, -(a+1)^2/2)`, and Miller, Theorem 1.6, states the family as `±P_a`.

The Lisca reference, this paragraph and "nonzero parameters" in the claim were added after the
review, at the reviewer's suggestion.
