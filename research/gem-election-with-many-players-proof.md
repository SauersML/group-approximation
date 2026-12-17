---
rg: 2
id: gem-election-with-many-players-proof
kind: route
title: Two players cannot both beat all the others joined together, so the m events hardly overlap
target: gem-election-with-many-players
requires: []
---
Notation as in the statement.

## The lemma

If `a_i > u_i` and `a_j > u_j` both happen, and `u_i >= a_j` and `u_j >= a_i` hold, then `a_i > u_i >= a_j > u_j >= a_i`, which is impossible. So two of the events happen together with probability at most `2e`. The sum of the
probabilities is at most `1` plus the sum over the `m(m-1)/2` pairs of the probability that both happen. QED

## The consequence

Take disjoint `J_1, ..., J_m` that do not fill the set, and let `U_i` be the union of all of them but `J_i`. Use the lemma for `a_i = b_(J_i)` and `u_i = b_(U_i)`. The pair `J_i, U_i` is disjoint and does not fill the set. So `m(q - e) <= 1 + m(m-1) e`,
that is `q <= 1/m + m e`. Without errors let `m` grow: `q = 0` for `(J, H)` and for `(H, J)`. QED
