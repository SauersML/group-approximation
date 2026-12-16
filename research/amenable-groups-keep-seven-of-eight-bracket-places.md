---
rg: 2
id: amenable-groups-keep-seven-of-eight-bracket-places
kind: claim
title: Every finite piece of an amenable group sits in finite Latin squares that obey the bracket rule almost everywhere at seven of the eight places; if the group is not LEF, the eighth place fails for all large enough pieces
distinct_from:
  bracket-rule-costs-only-at-two-neighbouring-letters: that treats all groups and shows what each choice of places forces; this constructs squares for amenable groups and so shows that its part 5 describes a class strictly between LEF and sofic.
  sofic-groups-without-ergodic-centralizer: that gives a sofic group without the symmetries that such squares need.
---
**Setting** (as in `bracket-rule-costs-only-at-two-neighbouring-letters`). A *Latin square with unit* contains the table of a finite subset `F` of a group, `1` in `F`. A *place* says for each of the three letters of `(x*y)*z = x*(y*z)` whether it is a fixed letter of `F` or runs through the whole square (a dot). At each place we count the share of the free letters for which the rule fails. As there, we ask only about neighbouring letters of `F` whose product is in `F`; since `F` is any finite set, this is no loss.

## Statement

1. Let `G` be an amenable group. For every finite `F` with `1` in `F` and every `e > 0` there is a finite Latin square with unit that contains the table of `F` and in which each of the seven places

       F..   .F.   ..F   FF.   .FF   F.F   FFF

   fails at most with share `e`.
2. If `G` is amenable and not LEF, then for some `F` the eighth place `...` fails with a share above `1/25600` in every such square with `e <= 1/100`.
3. Consider the property of a group that for every `F` and `e > 0` some Latin square contains the table of `F` and fails at `FF.` and at `F..` at most with share `e`. All LEF groups and all amenable groups have it. It is strictly weaker than LEF and strictly stronger than sofic.

Part 1 holds, more generally, if every finite piece of `G` is contained in an amenable group (such groups are called initially subamenable), since it only speaks about one piece at a time.

## In plain words

A finite square that carries a piece of an amenable group can respect every bracket in which at least one letter comes from the piece, up to a small share of exceptions. What it cannot do, if the group is not LEF and the piece is large enough, is to respect also nearly all brackets of three arbitrary letters. Then the rows of the square would give a finite group that contains the piece.

| Places demanded | Groups |
|---|---|
| all but `FF.` and `.FF` | all groups |
| `FF.` | exactly the sofic groups |
| all but `...` | among others all amenable and all LEF groups; not all sofic groups; the exact class is not known |
| all eight | exactly the LEF groups |

## What was known

- L. Glebsky and E. Gordon (*On approximation of amenable groups by finite quasigroups*, Zap. Nauchn. Sem. POMI 326 (2005), 48-58; English in J. Math. Sci. 140 (2007)) recognise amenable groups by finite Latin squares. Their Theorem 5 says for a countable group `G`: it is amenable if and only if there is a `q > 0` such that for every finite `K` in `G` there is a Latin square on a finite subset `H` of `G` that contains `K`, has the products of `G` on `K`, and satisfies `k*x = kx` for all `k` in `K` and at least `q|H|` elements `x` of `H`. This compares the square with the product of `G`. It says nothing about brackets, and nothing about products of two letters outside `K`.
- The main known theorems in the proof are: exact tilings of amenable groups (T. Downarowicz, D. Huczek, G. Zhang, arXiv:1502.02413), nearly perfect matchings in hypergraphs (N. Pippenger, after V. Rödl and P. Frankl), and Ryser's theorem on Latin rectangles.
- Checked on 16 December 2026 with web searches on quasigroups and sofic groups; we found no statement of this kind.

## Not decided

Which groups have the property in part 3? The countable ones have a sofic embedding whose centralizer is ergodic. Is this enough?

Route: `amenable-groups-keep-seven-of-eight-bracket-places-proof`.
