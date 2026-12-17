# gem-comet-1: The smallest tooth
1. IDEA: put clocks in a ring, each one making its neighbour run at double speed; the clock with the smallest tooth would need a smaller one.
2. PICTURE: four gears in a circle, each pushing the next; look for the smallest gear tooth, find a smaller one, laugh.
3. GROUP: Higman's ring a,b,c,d with b a b^-1 = a^2, c b c^-1 = b^2, d c d^-1 = c^2, a d a^-1 = d^2. Infinite. It cannot live in any finite
   group at all.
4. WITHOUT ERRORS: in a finite group let a have order m and b have order n. From b^n = 1 we get a = a^(2^n), so m divides 2^n - 1. Take the
   smallest prime p that divides any of the four orders, say p | m. Then p | 2^n - 1, and p | 2^(p-1) - 1 by Fermat, so p | 2^g - 1 with
   g = gcd(n, p-1). Every prime of n is at least p, so g = 1 and p | 1. So all orders are 1 and the group is trivial. Every finite machine at
   once, no ruler needed. (This is the classical fact about Higman's group, nothing new.)
5. ERRORS: they kill it. "Order" is not robust: a clock with a huge period and a clock that never comes back look the same to somebody who
   checks finitely many relations. A pair a,b alone (Baumslag-Solitar) is imitated perfectly by long clocks.
6. WALLS: not yet read when I wrote this. The one I feel: amenable pieces are always imitable, so the contradiction must use the whole ring.
7. MISSING, exactly: a number k such that in EVERY finite group, for ALL x1..x4, the element x1 is a product of at most k conjugates of the
   r_i^(+-1), r_i = x_(i+1) x_i x_(i+1)^-1 x_i^-2. That one sentence would be GOLD (a1 has infinite order in Higman's group, and by
   Glebsky-Rivera the bound k says exactly: not weakly sofic, with this group). If it is false for shuffles alone, the road is closed for gold
   but the ring might still be the right picture for another word.
   CORRECTED (gem-moth): step 4 is word for word the same for FIVE gears, and that group is sofic (on main). So the bound k is false for five, and a
   proof needs a line that counts to four. Continued in gem-comet-5.
8. LENGTH: with the sentence in 7, one page. Without it, nothing.
