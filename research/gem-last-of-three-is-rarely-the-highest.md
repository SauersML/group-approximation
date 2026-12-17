---
rg: 2
id: gem-last-of-three-is-rarely-the-highest
kind: claim
title: If three members of a full symmetric labelled list of matrices are drawn in a row, the last one has a label higher than both others with probability at most 5/12, and 5/12 is best possible
---
**Setting.** `tau(m)` is the average of the diagonal entries of a `d x d` matrix `m`, and `|m|^2 = tau(m* m)`. `Y` is a finite or infinite list of `d x d` matrices, each member `u` has a label `j(u)`, an integer, and the labels are bounded below. `Y` is *full*: `sum u u* = 1 = sum u* u`. `Y` is *symmetric*: it contains with `u` also `u*`, equally often and with the same label. A row `(a,b,v)` of members of `Y` is drawn with probability `|a b v|^2`; as `Y` is full, these numbers add up to `1`.

**Statement.** The probability `m` that `j(v) > j(a)` and `j(v) > j(b)` is at most `5/12`. The constant cannot be lowered.

**Proof.** On the route `gem-last-of-three-is-rarely-the-highest-pf`: the argument and the section "Best possible", moved there word for word from this page after the review. The same bound was found independently by a longer computation.

**What it is for.** In the proof of `hotel-with-eleven-moves-has-no-matrix-imitation` the players hold labelled lists, and products of six members with a pattern of four hidden switches get the label "one higher than the best of six". With this lemma products `v_1 v_2 x_I v_3 v_4` of four members and three switches are enough. The label "one higher than the best of four" is honest, since `2 * 4 = 8` is the number of patterns. The new list wins with probability at least `7/12`, so it gains at least `1/6`. The rows of four in the older proof give a gain of `1/4` by a shorter computation. A proof that uses this lemma is on the page `gem-hotel-proof-that-cites-no-theorem`.

## Attempts
- *Rows of two, one factor on each side of the switches.* The last of two is higher than the first with probability at most `1/2`, and this can be approached. So the new list may gain almost nothing.
- *Lists that are not symmetric.* The argument reads rows backwards, and needs `u*` with the same label for this. Without symmetry the two sums in step 2 differ, and no bound below `1/2` was found.
