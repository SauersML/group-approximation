# Everybody passes sweets and everybody gets richer (gem-puddle, FREE)
1. IDEA. In a finite class, passing sweets around cannot make everyone richer; in an infinite group it can.
2. PICTURE. A tree where everyone receives one sweet from each of two children and passes one on: everybody gains, forever.
3. GROUP. Wanted: G with a passing rule that each element can carry out by looking only at its neighbourhood, and where all gain.
   A finite approximation looks like G around most points, so the same rule would run there, and the total would grow. Contradiction.
4. NO ERRORS. The total number of sweets in a finite class does not change. One line.
5. ERRORS. Excellent: the rule is bounded, so the few bad points move only a few sweets. The error step is free of charge.
6. WALL, and it is fatal for the plain form. Let c(g,k) >= 0 be what g gives to k, a rule that looks the same from everywhere:
   c(xg,xk) = c(g,k). Then g=1 gives sum_k c(1,k) and receives sum_k c(k,1) = sum_k c(1,k^-1), the same number.
   So NO group has such a rule on its own elements, random rules included (take averages). Everything a point sees nearby balances in G too.
   LESSON: a contradiction can never come from a local count on G itself. It must use something finite things have and G has not.
   WAY OUT: count clans, not people. Clans = cosets of an infinite subgroup H, where the balance may fail:
   if t H t^-1 = K has index m > 1 in H, each H-clan splits into m K-clans in G. In a finite action there are equally many H-orbits
   and K-orbits (conjugate by t), so no H-orbit splits. This is card 1 again, seen as a count.
   But H-orbits are not local, so the free error step of point 5 is lost. That trade is the whole problem in one sentence.
7. MISSING. A count that is local enough to survive errors and is not balanced in G. By 6 it cannot be a count of points.
8. LENGTH. Half a page if it existed.
