---
rg: 2
id: free-times-finite-has-strong-permutation-models
kind: claim
title: "F x K for every finite group K, G x| F for G amenable, residually finite and finitely generated, and A wr F for finite abelian A have strongly convergent permutation representations (F free of finite rank)"
distinct_from:
  affine-sl2z-purely-matricial-field: "That is about unitary matrices and the acting group SL_2(Z). This is about permutations, and the acting group is free."
  commuting-conjugates-block-strong-permutation-models: "That excludes permutations for groups with a nonamenable subgroup commuting with a conjugate. This is a positive result for groups without such a subgroup."
---

**Theorem.** Let `F` be a free group of finite rank at least 2. The following groups are purely permutation field (PPermF, PPF): they have homomorphisms to finite permutation groups such that, on the functions with sum 0, all norms of group ring elements converge to the norms in the regular representation.

1. `F x K` for every finite group `K`.
2. `G x| F` for every action of `F` by automorphisms on a finitely generated amenable residually finite group `G`; for example `F x Z` and `Z^2 x| F`.
3. `A wr F` for every finite abelian group `A`.

**Known before.** Free groups (Bordenave and Collins), limit groups (Louder and Magee) and free products of finitely many finite groups (Barbieri and Jezernik, arXiv:2602.11905) are PPermF; `F x Z` is not a limit group. For unitary matrices with finite images, 2 and 3 are Theorems 1.1 and 1.2 of Gao, Kunnawalkam Elayavalli and Mj (arXiv:2607.29571), for any exact group with this property in place of `F`. We found no earlier statement for permutations (two short searches on 16 December 2026). The theorem is a short consequence of Cassidy's theorem on irreducible representations of `S_N` and of their proofs.

**Not covered.** Larger groups of finite index: for example `SL_2(Z)`, or the braid group on 3 strands, which contains `F x Z` with finite index. These two are covered by `amenable-by-modular-has-strong-permutation-models`, which uses this theorem.

**Status.** Proof in `free-times-finite-has-strong-permutation-models-proof`; the same proof in more words, and a table of known and open cases, is in `notes/who-is-heard.md`. The idea for 1 is due to an AI reader of that page. No human expert has checked it.
