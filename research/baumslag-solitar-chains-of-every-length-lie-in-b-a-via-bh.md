---
rg: 2
id: baumslag-solitar-chains-of-every-length-lie-in-b-a-via-bh
kind: route
title: The chains and their centralizing extensions have solvable word problem
target: baumslag-solitar-chains-of-every-length-lie-in-b-a
requires:
  - countable-decidable-groups-lie-in-b-a
---

**Word problem and membership, by induction on `n`.** The claim is that the word problem of `T_n` is solvable and that
membership in `⟨x_n⟩` is decidable. For `n = 2`, `T_2 = BS(1,2)` is a group of explicit rational 2 by 2 matrices, in
which both `⟨x_1⟩` and `⟨x_2⟩` have decidable membership. For `n >= 3`, `T_n = T_(n-1) *_C Y` with `C = ⟨x_(n-1)⟩` and
`Y = ⟨x_(n-1), x_n⟩ ≅ BS(1,2)`. Membership in `C` is decidable in `T_(n-1)` by induction, and in `Y`. So normal forms
in the amalgamated product can be computed. This solves the word problem and decides membership in the factor `Y`, and
then in `⟨x_n⟩ <= Y`.

**(B_n).** So `T_n ∈ B_A` by `countable-decidable-groups-lie-in-b-a`.

**(R_n).** Let `L = ⟨T_n, m | m x_n = x_n m⟩`, an HNN extension with both edge groups `⟨x_n⟩`. It is finitely
generated, and its word problem is solvable by Britton's lemma, since membership in `⟨x_n⟩` is decidable. So `L ∈
B_A`. An element `g ∈ T_n` commutes with `m` iff `g ∈ ⟨x_n⟩`, again by Britton's lemma. So `C_(T_n)(m) = ⟨x_n⟩`, and
`⟨x_n⟩` is realized in `T_n`. ∎
