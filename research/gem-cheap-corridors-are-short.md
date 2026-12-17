---
rg: 2
id: gem-cheap-corridors-are-short
kind: claim
title: Among infinitely many words there are always two whose difference does not build a fixed nontrivial word at a fixed price, so no endless row of guests has cheap certificates for all pairs
distinct_from:
  involution-mark-difference-codes-have-uniform-clique-bound: that has an explicit bound, for marks of order 2 and for differences that are one conjugate of the mark; this has no explicit bound, but holds for every word, for any bounded number of factors, and for commutator tables.
  gem-distinguishable-travellers-overlap-themselves: that restricts the shape of a single difference by a diagram argument; this excludes long families altogether, by a cited theorem of Sela.
  gem-recurrence-certificates-cost-linear-area: that gives a linear lower bound for conjugation by powers of one generator; this treats arbitrary words and gives no rate.
  gem-bounded-names-only-for-hyperbolic-groups: that needs a whole multiplication table of bounded area; this needs one certificate for each pair.
  chromatic-codes-kill-marks-in-every-bi-invariant-approximation: that shows what a certificate on a graph of infinite chromatic number would give; this shows that no such certificate lives on graphs with arbitrarily large complete subgraphs.
---

**Status.** The proof below is short and rests on one deep cited theorem (Sela). Its logic, for one formula, was read by a second reader. The use of
Ramsey's theorem and the two corollaries on tables were added later and have been checked only by the author.

## The idea it closes

"Two guests with the same key." Let `F` be a free group of finite rank, `R` a finite set of words, and `w` a word that is not 1 in `G = <S | R>`. Suppose
there are infinitely many words `g_1, g_2, ...` and one number `C` such that for all `i < j`

    (*)   w is, in F, a product in any order of at most C factors, each a conjugate of some r^(+-1), r in R, or of (g_i^-1 g_j)^(+-1).

In a finite group two of the `g_i` have the same image. So if all relators have length at most `e` there, for some bi-invariant distance, then `w`
has length at most `C e`. The group `G` would not be weakly sofic, and by compactness not hyperlinear and not MF either. The corollary below says
that (*) never holds for infinitely many words, in any finitely presented group.

## Statement

A *Diophantine relation* on `F^k` is a set `D = {(x, y) : there is u with E(x, y, u) = 1}`, where `x, y` run through `F^k`, `u` through some `F^l`, and
`E` is a finite system of equations with coefficients in `F`.

**Theorem.** Let `D_1, ..., D_P` be Diophantine relations on `F^k`, such that `(g, g)` is in none of them, for every `g` in `F^k`. Then there is a number `m_0`
such that every sequence `g_1, ..., g_m` in `F^k`, in which for all `i < j` the pair `(g_j, g_i)` lies in some `D_p`, has `m <= m_0`.

**Corollary 1.** For all `R`, `w` as above and all `C` there is an `m_0` such that no `m_0 + 1` words satisfy (*) for all `i < j`.

**Corollary 2 (tables of commutators).** Let `z` be a word that is not 1 in `G`. For every `A` there is an `m_0` such that there are no more than `m_0` triples of words
`(c_i, h_i, a_i)` for which all `[c_i, h_i] (a_i z a_i^-1)^-1`, and all `[c_j, h_i]` with `i < j`, are products of at most `A` conjugates of relators.

**Corollary 3 (conjugates of order three).** The same holds for words `u_i`, each a conjugate of `z` in `F`, for which all `u_i^3`, and all `(u_i u_j)^2` with `i < j`, are products
of at most `A` conjugates of relators.

## The cited theorem

Z. Sela, *Diophantine geometry over groups VIII: Stability*, Ann. of Math. 177 (2013), 787-868, arXiv:math/0609096, Theorem 2.1: over a non-abelian free
group of finite rank every Diophantine set `D(p, q)`, coefficients allowed, is *equational*. In that paper this means (Section 1): there is a number `N` such that for every sequence
`q_1, ..., q_m` for which the intersections `D(., q_1) & ... & D(., q_j)`, `j = 1, ..., m`, are strictly decreasing, `m <= N`.

## Proof of the theorem

*Rank at least 2.* If the rank of `F` is 0 or 1, add letters to get `F'`. The map `F' -> F` that kills the new letters fixes `F`. It carries a solution in `F'` to one in `F`,
so if `(g, g)` were in some `D_p` over `F'`, then its image would be over `F`. So the hypothesis stays true.

*One relation is enough.* Let `N` be the largest of the numbers of Sela's theorem for `D_1, ..., D_P`. By Ramsey's theorem there is an `m_0` such that, whenever the
pairs from a set of `m_0 + 1` elements get `P` colours, some `N + 1` of the elements have all their pairs in one colour. Suppose there is a sequence as in the theorem
with `m_0 + 1` members. Colour the pair `i < j` with some `p` for which `(g_j, g_i)` is in `D_p`. We get one `D = D_p` and a subsequence `h_1, ..., h_n`, `n = N + 1`, with
`(h_j, h_i)` in `D` for all `i < j`.

*The falling chain.* Let `I_j` be the set of all `x` with `(x, h_1), ..., (x, h_j)` in `D`. For `j < n` the element `h_(j+1)` lies in `I_j`. It does not lie in `I_(j+1)`, because
`(h_(j+1), h_(j+1))` is not in `D`. So `I_1, ..., I_n` is strictly decreasing, and `n <= N`. Contradiction. QED

## Proof of the corollaries

In each case the condition on a pair is a finite union of Diophantine relations, one for each choice of the number, order, kind and sign of the factors. The conjugating
words are the unknowns `u`, so they may depend on `i` and `j` in any way. It remains to look at `(g, g)`.

1. Take `x = g_j`, `y = g_i`. For `x = y` the factors `(y^-1 x)^(+-1)` are 1, and (*) would write `w` as a product of conjugates of relators. But `w` is not 1 in `G`.
2. `(x, y)` is in the relation if there are `h, a` such that `[y, h] (a z a^-1)^-1` and `[x, h]` are products of at most `A` conjugates of relators. Take `x = c_j`, `y = c_i`, `h = h_i`,
   `a = a_i`. For `x = y` we would get `a z a^-1 = [x, h] = 1` in `G`, so `z = 1` in `G`.
3. `(x, y)` is in the relation if `x` and `y` are conjugates of `z` and `x^3` and `(y x)^2` are products of at most `A` conjugates of relators. For `x = y` we would get
   `x^3 = x^4 = 1`, so `x = 1` and `z = 1` in `G`. QED

## What follows

- **A positive share of failures.** Join `i < j` by an edge if the certificate for this pair exists at price `C`. This graph has no complete subgraph on `m_0 + 1` vertices. By Turan's
  theorem, among `M` words at most `(1 - 1/m_0) M^2/2` pairs have a certificate. So "for most pairs", with a share that tends to 1, is impossible, too.
- **Complete graphs are out.** For all three kinds of certificates in `chromatic-codes-kill-marks-in-every-bi-invariant-approximation`, with a mark that is not 1, the graphs have complete subgraphs of bounded
  size only. This includes the tables of commutators, which `involution-mark-difference-codes-have-uniform-clique-bound` leaves aside.

## What this does not close

- **Conjugating elements that depend on the finite group.** By Glebsky and Rivera (J. Algebra 320, 2008) a finitely presented group is not weakly sofic exactly if some `w`, not 1 in the group, is
  in every finite quotient of `F` a product of at most `C` conjugates of relators, with one `C` for all quotients. The conjugating elements need not come from any formula in `F`, and the theorem says nothing about them. So this is no evidence that every group is weakly sofic.
- **Graphs without large complete subgraphs.** The pigeonhole also works for a graph of certificates that is not complete, if its chromatic number is infinite. There are such graphs without triangles,
  for instance the shift graphs, whose vertices are the pairs `i < j`, with `(i, j)` joined to `(j, k)`; that their chromatic number is infinite is again Ramsey's theorem.
- **Special rulers.** For permutations or for the average norm of matrices, a relation can be cheap although it needs many relators, because errors can be repaired by averaging. The price here
  is the number of relators, which is the right price only if all bi-invariant distances are allowed.

## Attempts

- **An explicit `m_0`.** None is given. It depends on Sela's `N`, which he obtains from a diagram, and on a Ramsey number.
- **A proof without Sela's theorem.** Known to us only in special cases, see the pages in the list at the top.
- **Infinite chromatic number.** Open here: let `D` be a Diophantine relation on `F^k` that contains no `(g, g)`. Is the chromatic number of the graph with edges `D` finite? A yes would
  close the pigeonhole with one bounded formula completely. If no finite quotient of `F` can be used to colour the graph, then we do not know how to colour it.
