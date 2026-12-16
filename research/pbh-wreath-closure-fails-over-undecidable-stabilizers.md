---
rg: 2
id: pbh-wreath-closure-fails-over-undecidable-stabilizers
kind: claim
title: Some lamplighter Z/2 wr_(G/C) G with G = F_2 x F_2 and one lamp orbit has unsolvable word problem, so the permutational Boone--Higman class is not closed under permutational wreath products over arbitrary G-sets
distinct_from:
  pbh-closed-under-permutational-wreaths-with-infinite-stabilizers: that asserted closure over every countable G-set; this is the counterexample to that statement as written.
  bh-embeddability-forces-decidable-edge-membership: that is the same membership obstruction for HNN extensions and doubles; this is the lamp version, where the membership problem of a point stabilizer becomes a word problem.
  permutational-boone-higman-closed-under-wreath-products: that is the established case of finite point stabilizers, which always have decidable membership; nothing here touches it.
---

**ESTABLISHED** by `pbh-wreath-closure-fails-proof` (elementary, reviewed; no priority claimed).

## Statement

Let `G` be a finitely generated group, `C <= G` a subgroup, `X = G/C` with the
left action, and `A != 1` a finitely generated group. Then:

1. `A wr_X G = A^(X) ⋊ G` is finitely generated, by `G` and one copy of `A`
   placed at the point `C`.
2. If `A wr_X G` has solvable word problem, then membership in `C` is decidable
   in `G`.

With Mihailova's subgroup (below), `Z/2 wr_(G/C) G` is not in `B_A` and embeds
in no finitely presented simple group. The groups `Z/2` and
`G = F_2 × F_2` are both in `B_A`. So the statement of
`pbh-closed-under-permutational-wreaths-with-infinite-stabilizers` is false.

## Proof

The proof is on the route page `pbh-wreath-closure-fails-proof`. In short: `δ_(gC) δ_C^(-1) = 1` if and only if `g ∈ C`, so the word problem of the lamplighter decides membership in `C`.

## Scope

- **Finite stabilizers.** Finite subgroups of a group with solvable word problem
  have decidable membership. That case is the theorem
  `permutational-boone-higman-closed-under-wreath-products`, and this does not
  touch it.
- **Corrected question.** The decidability hypothesis is necessary. The corrected
  form is `pbh-closed-under-decidable-permutational-wreaths`. It is now
  ESTABLISHED, by OpenAI's proof of the Boone–Higman conjecture.
- **Zaremsky's Question 5.7.** Zaremsky asks whether wreath products of groups
  with type (A) actions admit type (A) actions. Here `A`, `G` and `C` are all
  finitely generated, and the group has no type (A) overgroup at all. The
  obstruction sits in the *G-set*, through the membership problem of its
  stabilizer, not in the groups. For `A` and finitely generated `G` in `B_A` and finitely
  many orbits with decidable stabilizers (regular wreath products included), the wreath
  product does lie in a group with a type (A) action, by the corrected form. What stays
  open is when such a wreath product has a type (A) action itself.
