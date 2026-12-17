---
rg: 2
id: cheap-tables-have-virtually-cyclic-centralizers
kind: claim
title: "A subgroup of a finitely presented group whose multiplication table costs a bounded number of relators, even up to commutators of relators, has virtually cyclic centralizers"
distinct_from:
  finite-mark-centralizer-commutator-area-is-proper: that bounds the area of the commutator from below for an element of finite order; this treats elements of every order with one proof, counts relators only up to commutators of relators, and draws the consequence for multiplication tables.
  bounded-area-commuting-conjugator-localization: that is the case of plain area in a torsion-free group, proved with a van Kampen diagram; this needs no assumption on torsion and works with chains, so commutators of relators are free.
  fixed-mark-forbids-uniform-clifford-table-area: that excludes cheap tables for extraspecial groups with a fixed centre; this excludes them for every subgroup in which some centralizer is not virtually cyclic, and also for random words.
---

**ESTABLISHED.** Proof: `cheap-tables-have-virtually-cyclic-centralizers-proof`.

**Setting.** `G = <S | R>` is a finite presentation, `F` the free group on `S`, `N` the kernel of `F → G`, and `M` the length of the longest relator. For `u` in `N` let the *abelianized area* `a(u)` be the least `A` such that `u` is a product of `A` conjugates of relators and their inverses, times some element of `[N,N]`. It is at most the usual area.

**Theorem 1.** Let `h ≠ 1` in `G`, of finite or infinite order, `s_h` a word for `h`, `x` an element that commutes with `h`, and `s_x` any word for `x`. Then some `h^i x` has word length at most `M a([s_x, s_h])/2 + |s_h|`.

**Theorem 2.** Let `H` be a subgroup of `G`. Suppose there are words `s(h)` for the elements `h` of `H`, of any length, and a constant `C` with

    a( s(g) s(h) s(gh)^-1 ) ≤ C      for all g, h in H.

Then for every `h ≠ 1` in `H` the group `<h>` has finite index in the centralizer of `h` in `H`. In particular `H` contains no `Z × Z` and no infinite locally finite group.

**Theorem 3 (random words).** Let each `h` in `H` have a probability law `m_h` on the words for `h`. Suppose there is a constant `C` such that for all `g, h` independent words `X, Y` with laws `m_g, m_h` can be coupled with a word `Z` of law `m_gh` so that the expected value of `a(X Y Z^-1)` is at most `C`. Suppose also that `a ≤ C'` holds with probability at least `p` for the law `m_1`, for some constants `C'` and `p > 1/2`. Then `H` also has fixed words as in Theorem 2, with another constant.

**Why commutators of relators are left out of the count.** For unitary matrices `||[u,v] - 1|| ≤ 2 ||u - 1|| ||v - 1||`. So if every relator is within `e` of 1, a bracket of `k` conjugates of relators is within `2^(k-1) e^k` of 1. A word that is a product of at most `C b^(k-1)` such brackets for each `k`, for all `k` together, is within `2Ce` of 1 as soon as `e ≤ 1/(4b)`, although its area need not be bounded by anything in terms of `C`. Its abelianized area is at most `C`. So Theorem 2 also excludes tables that are cheap only because matrices make commutators small.

**What it is for.** If a subgroup `H` without nontrivial finite-dimensional unitary representations had such a table, every near-representation of `G` by matrices would be nearly multiplicative on all of `H` at once, and for amenable `H` this would force `H` to die. See the dead road `non-mf-via-a-cheap-multiplication-table`.

**What it does not cover.**
- A subgroup in which every centralizer is virtually cyclic. We know no infinite amenable group of this kind without nontrivial finite-dimensional unitary representations, and no proof that there is none.
- In Theorem 3, the case `p ≤ 1/2`.
- Uniform estimates that do not come from rewriting words with relators.

**Status.** Statement and proof are by an AI agent. Two other AI agents read an earlier version of Theorems 1 and 2, and one of them an earlier version of Theorem 3 for plain area; they found no error. One of them has also read the present version, and no human expert has read any of it. For plain area, Theorem 1 was in our graph in two cases (see `distinct_from`), and the proof of the first one also works up to `[N,N]`. The inequality of Brick and Corson between conjugator length and annular filling, as restated by Gillis and Riley (arXiv:2506.19264; seen only in a search result), is close to it. One web search did not find the version up to `[N,N]`; we do not claim that it is new.
