---
rg: 2
id: cheap-copies-give-a-calming-machine
kind: claim
title: If N commuting copies of each generator can be done together in fewer than about the square root of N letters, a finite list of equations gives a calming machine; Brin's group 2V and the group of lamps and rooms have one
distinct_from:
  two-tapes-finite-angle: that is an estimate for asymptotic representations in one configuration; this is an inequality in every unitary representation, with a criterion that is a finite list of equations.
  calming-machines-reverse-in-finite-dimension: that says what a machine implies; this says where machines come from.
artifacts:
  - notes/new-branches/laws-of-finiteness.md
---

**Copying table.** Let `S` be a finite set of involutions in a group `G`, `A = ⟨S⟩`, `g ∈ G`, and `N, k, ℓ ≥ 1` integers. A *copying table* of size `N`, price `k` and return length `ℓ` consists of elements `s_j, W_j, r_s` of `A`, for `s ∈ S` and `0 ≤ j < N`, such that for all `s, s' ∈ S`

1. `s_j^2 = 1`, `r_s^2 = 1`, and `s_i` commutes with `s'_j` for `i ≠ j`;
2. `r_s` commutes with all `s'_j`;
3. `W_j s_j W_j^(-1) = s_0`;
4. `s_0 s_1 ... s_(N-1) r_s` is a product of at most `k` elements of `S`;
5. `gsg^(-1)` is a product of at most `ℓ` elements of `{s'_0 : s' ∈ S}`.

**Theorem.** If `√|S| · ℓ · k < √N`, then `(S, g)` is a calming machine.

*From a table to a law.* These are finitely many equations between words. Take a table with `√|S| · ℓ · k < √N`. Add a letter `x`, the equations `s^2 = 1` and `[x, s] = 1` for `s ∈ S`, and, with `y = gxg^(-1)` and a word `h` in `S`, either the equations saying that `z = [h, y]` (or `z = [y, hyh^(-1)]`) commutes with all letters and `z^q = 1`, or, for an odd `q`, the equations `y^q = 1` and `hyh^(-1) = y^(-1)`.
By the corollary of `calming-machines-reverse-in-finite-dimension` these equations imply `z = 1`, or `y = 1`, in every MF group. So every such table gives a law of finiteness of kind MF, and for a group with solvable word problem a program can check whether given elements break it.

**Examples.**

1. *Brin's group `2V`.* There is a copying table with `N = 2^m`, price `O(m)` and `ℓ = 1` for every `m ≥ 2`, and an element of order 3 as in part 2 of the corollary. So every homomorphism from `2V` to an MF group is trivial. (Known: `brin-thompson-2v-is-not-mf`.)
2. *Lamps and rooms.* In the group of `lamp-rooms-group-has-no-matrix-imitation` there are copying tables of every size with one fixed price and one fixed return length. Using three rooms one gets that every homomorphism to an MF group kills the central element `c`. (Known: the same page. The operator norm part needs no fixed point theorem, which the short proof used in version 10, and no game, which an earlier version used. Since version 11 the short proof needs neither for this part, because it counts dimensions.)
