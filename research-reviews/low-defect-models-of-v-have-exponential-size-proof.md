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

## The version with the lemma written out

Read on 17 December 2026, later. Kazhdan's theorem is now proved on the page for finite groups, and this proof is correct. The averaged map `F` has defect at most `2e^2`, because the two mixed terms cancel. `F(g)^* = F(g^-1)` gives that `F(g)` is within `2e^2` of its unitary part. So the corrected map has defect at most `8e^2 <= e/2` for `e <= 1/16`, and the distances add up to at most `2.25 e < 3e`. No constant depends on the group or on the size. Step 4 now names one fixed involution, and step 5 treats `D = 0` separately; both are right. Quoted are now only Guba and Birget.

## The final version (claim 696857ef716a, proof bef4acbb6d3f)

Read in full on 17 December 2026: correct, given the theorems of Guba and Birget, which I haven't opened. Kazhdan's theorem is no longer quoted, so "three quoted theorems" above belongs to the first version. The theorem now holds for every fixed `eta > 0`; this needs only `C c_1 < eta` in step 4. `D = 0` can't occur, because then `n >= 2^(k-1)` for every `k`. The first claim page said that a search in small sizes can't find such models. That didn't follow, since `c` isn't computed; I had missed it, and it is corrected.

## One paragraph added (claim b666f3b97267)

The claim page now compares with Fournier-Facio and Rangarajan, arXiv:2301.03970. The paragraph is right as an inference from what it quotes: finite-dimensional unitary representations of these groups are trivial on the infinite simple group `N`, so a map that is close to one is nearly trivial there. I haven't opened that paper; the author read the corollaries, but not the theorem they rest on. Nothing else changed.
