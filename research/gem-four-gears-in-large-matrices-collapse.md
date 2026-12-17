---
rg: 2
id: gem-four-gears-in-large-matrices-collapse
kind: claim
title: Four invertible matrices over a finite field that satisfy Higman's four relations up to small rank are all close to the identity in rank
---
**OPEN.** For every `delta > 0` there is `eps > 0` such that for every finite field `F`, every `n` and all `a, b, c, d` in `GL_n(F)`: if the four
matrices

`b^-1 a b - a^2`, `c^-1 b c - b^2`, `d^-1 c d - c^2`, `a^-1 d a - d^2`

have rank at most `eps n`, then `a - 1` has rank at most `delta n`. By the symmetry of the relations the same then holds for `b, c, d`.

**Equivalent form.** Every homomorphism from Higman's group `H4 = < a, b, c, d | b^-1 a b = a^2, c^-1 b c = b^2, d^-1 c d = c^2, a^-1 d a = d^2 >`
to a rank ultraproduct of groups `GL_n(F)`, `F` finite, is trivial. (If the statement fails for some `delta`, matrices for `eps = 1/k`,
`k = 1, 2, ...`, give a homomorphism that does not kill `a`. If it holds, every such homomorphism kills all four generators.)

**What it gives.** `H4` is then not linear sofic over finite fields, and some group is not weakly sofic: route
`gem-four-gears-give-a-non-weakly-sofic-group`.

**What it costs.**
- It implies that `H4` has no nontrivial sofic quotient, since permutation matrices are matrices over every field and the rank of `s - 1` is between
  half the number of moved points and that number. So it answers `higman-group-is-sofic` in the negative, which is open.
- If it fails, `H4` has a nontrivial quotient that is linear sofic over finite fields, hence weakly sofic.

**What is known.**
- With `eps = 0` it is true: `H4` has no nontrivial finite quotient (Higman).
- For each fixed bound on `n` it is true, because a rank below 1 is 0.
- For five letters in place of four the corresponding statement is FALSE, already for permutation matrices, because the group is sofic
  (`higman-groups-on-five-or-more-generators-are-sofic`).

## Attempts
- **The smallest prime.** Higman's argument for `eps = 0` compares the smallest prime divisors of the four orders. One changed vector can change
  every order, so the argument does not survive errors. It also works word for word for five letters, where the statement is false. So a proof
  needs a step that fails for five letters. We have none.
- **Solvable finite groups** are no obstacle for the corresponding statement about all finite groups with bi-invariant distances: every quotient
  of `H4` is perfect, and no nontrivial finitely generated perfect group is approximable by finite solvable groups (Nikolov, Schneider and Thom,
  arXiv:1703.06092, Theorem 1). What is left are matrices of growing size.
- **One solvable law for opposite gears would be enough.** By `gem-opposite-gears-stay-far-from-solvable-laws` the claim is equivalent to this: for
  some `k`, every word of the `k`-th derived subgroup of the free group on `a, c` has `rank(w(a,c) - 1)` small when the four errors are small. We do
  not know how to show it for any `k`. This is a place where four differs from five: for five letters a nontrivial sofic quotient exists in
  which `<a,c>` is metabelian (`long-cyclic-amalgams-are-sofic`), and for four letters no nontrivial quotient has `<a,c>` virtually solvable
  (`higman-virtually-solvable-edge-images-collapse`).
- What would revive it: a quantity that changes little when a matrix changes in small rank, and that sees the difference between a cycle of four
  and a cycle of five.
