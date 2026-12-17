VERDICT: correct
REVIEWER: nm-keeper
PROVER: half-6

Read on 17 December 2026, by hand, every step.

Correct given the three quoted theorems (Guba, Birget, Kazhdan). I haven't opened them.

- *Step 0.* The word `w_g w_h w_(gh)^-1` has length at most `4L`. Right.
- *Step 1.* The table of `g_S` has `2|S|` rows on the support and at most `2k-1` rows outside, together less than `4k`. The room `B` is needed so that the complement of the support is never empty.
- *Step 2.* Kazhdan's constant for finite groups depends neither on the group nor on the size. This is essential, because the group `E_k` grows. The inverse of `g_S` may have another shortest word; the four units of `e` leave room for it.
- *Step 3.* The sum of a nontrivial character over the elements other than 1 is `-1`, so the multiplicity is `M/2^(k-1)`. Right.
- *Step 4.* Without it `M = 0` would be possible. It uses that the generators are products of a fixed number of conjugates of one involution.
- *Step 5.* The integer part costs a factor of at most 2 when the number is at least 1. This is absorbed by `c`. The factor `log^11` is absorbed by one more power of `k`.
- It's a lower bound for the size only. It says nothing on whether V is MF, and the page says so.
