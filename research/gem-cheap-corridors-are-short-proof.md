---
rg: 2
id: gem-cheap-corridors-are-short-proof
kind: route
title: Ramsey's theorem makes all certificates of a long row alike, and then every new guest makes a chain of Diophantine sets fall by one more step, which Sela's theorem allows only boundedly often
target: gem-cheap-corridors-are-short
requires: [gem-diophantine-sets-are-equational]
---
Notation, the statement and the exact reference to Sela's theorem are on the page of the target. The text below was moved from there without a change after it had been reviewed.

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
