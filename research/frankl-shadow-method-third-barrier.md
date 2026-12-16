---
rg: 2
id: frankl-shadow-method-third-barrier
kind: claim
title: At every dyadic density below one third some cube subset has every coordinate biased upward and influence plus total bias less than two
---
Statement. For A in {-1,1}^n let f = 2·1_A - 1, let I(f) be the total influence (twice the number of boundary edges, divided by 2^n) and b_i = E[f x_i]. For every dyadic rational beta in (0, 1/3) and every large enough n there is a set A of density exactly beta with b_i > 0 for every i and I(f) + sum_i b_i < 2.

Meaning. Karpas (https://arxiv.org/abs/1708.01434), Wan (https://yepengwan.com/research/abundant-elements-in-dense-union-closed-families.pdf) and Long (https://hexagonmath.org/2612.01185) prove dense cases of Frankl's conjecture along these lines. For a counterexample, let A be the family of complements; then all b_i > 0, and the bound on the external shadow (frankl-karpas-external-shadow) gives I(f) + sum b_i <= 2. They contradict this by an inequality valid for all subsets of the cube of the given density. The claim says that no such inequality, even restricted to sets with every b_i > 0, holds at any dyadic density below 1/3 in all dimensions. So below 1/3 the method needs some other consequence of union-closure. It does not say that Frankl's conjecture is harder or false there: the sets A built here are not complements of union-closed families in general.

Whether the method reaches 1/3 is the question behind frankl-boundary-bias.
