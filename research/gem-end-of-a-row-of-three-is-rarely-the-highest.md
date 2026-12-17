---
rg: 2
id: gem-end-of-a-row-of-three-is-rarely-the-highest
kind: claim
title: In a row of three members of a full symmetric labelled list of matrices, the last one has a higher label than both others with probability at most 5/12
---
**Setting.** `tau` is the average of the diagonal entries of a `d x d` matrix and `|m|^2 = tau(m* m)`. `Y` is a finite list of `d x d` matrices with integer labels `j(u)`. It is full, `sum u u* = 1 = sum u* u`, and symmetric: with `u` it contains `u*`, equally often and with the same label. A row `a_1, a_2, a_3` of members of `Y` is drawn with probability `|a_1 a_2 a_3|^2`; these numbers add up to `1`, as `Y` is full.

**Statement.** `P( j(a_3) > j(a_1) and j(a_3) > j(a_2) ) <= 5/12`.

**Argument** (written by its author, not yet read by anybody else, hence no route). Let `m` be this probability.

1. The row `a_3*, a_2*, a_1*` has the same probability as `a_1, a_2, a_3`. So `j(a_1) > j(a_2), j(a_3)` has probability `m`, too. These two events and the event `F`: `j(a_2) >= j(a_1)` and `j(a_2) >= j(a_3)` exclude each other. So `2m + P(F) <= 1`. It remains to show `P(F) >= 1/6`.
2. Let `A_j` be the sum of the `b* b` over the members `b` with label at most `j`. As `Y` is symmetric, it is also the sum of the `b b*`. Let `B_j = A_j - A_{j-1}` and `C_j = 1 - A_j`. All are nonnegative, `C_j` goes down from `1` to `0`, and `B_j = C_{j-1} - C_j`. Adding up over `a_1` and `a_3` gives `P(F) = sum_a tau(a* A a A)`, where `a` runs through `Y` and `A = A_{j(a)}`.
3. From `0 <= |Aa + aA - a|^2` we get `tau(a* A a A) >= <a, Aa> + <a, aA> - (|a|^2 + |Aa|^2 + |aA|^2)/2`. Add up over the `a` with label `j`. The right side gives `tau(B_j (2A_j - A_j^2)) - tau(B_j)/2 = tau(B_j)/2 - tau(B_j C_j^2)`.
4. For nonnegative matrices `3 tau(P Q^2) <= tau(P^3) + 2 tau(Q^3)`: written in the eigenbases of `P` and `Q`, this is `3 p q^2 <= p^3 + 2 q^3` for numbers. With `P = C_{j-1}`, `Q = C_j` it says `3 tau(B_j C_j^2) <= tau(C_{j-1}^3) - tau(C_j^3)`.
5. Add up over `j`. As `sum tau(B_j) = 1`, we get `P(F) >= 1/2 - 1/3 = 1/6`.

**What it is for.** In the game proof for the hotel group (`hotel-with-eleven-moves-has-no-matrix-imitation-proof`) rows of four are used, with the bound `3/8`. With rows of three the list with hidden switches needs two members on each side of the switches and three switches: four factors with labels one higher cost `2 x 4 = 8`, and there are `8` patterns. The game then still pays at least `1/6 - 1/500`.

## Attempts
- *Rows of two.* Then the bound is `1/2`, reached whenever no two neighbours have equal labels, and the game pays nothing. So this lemma is where the proof needs more than one neighbour.
