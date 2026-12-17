# Count the symmetries (gem-snowglobe, 3)
**STATUS: same idea as gem-library-1, weak-fern-1, gem-wren-2; on main as `gem-centralizer-seed-forces-metric-growth`. Dropped.**

**1. One sentence.** A machine and a moved copy of it have equally many symmetries, so in a finite world a machine cannot contain a moved
copy of itself that has more symmetries than it has.

**2. Picture.** A snowflake with a smaller copy of itself inside, and the small one has one mirror more.

**3. Group and finite thing.** G contains H, an element t with tHt^-1 inside H, and an element a that commutes with tHt^-1 but not with H.
Finite thing: ANY finite group K with ANY bi-invariant length; nothing about cards or matrices is used.

**4. Exact contradiction.** C(X) = everything in K that commutes with X. C(H) lies in C(tHt^-1) = t C(H) t^-1, which has the same number of
elements. So the two are equal. But a is in one and not in the other.

**5. Errors.** S generates H. C_d(X) = {u in K : [u,x] has length <= d for all x in X}. Then |C_d(tSt^-1)| = |C_d(S)|, exactly. If [a,s] is
longer than 2d for some s in S, then C_d(S) and a*C_d(S) are disjoint, and both lie in C_{Ld+e}(tSt^-1), where L = the length of the words
that write tSt^-1 in S. So |C_{Ld+e}(S)| >= 2 |C_d(S)|. True in every finite group with every bi-invariant length. No contradiction yet: the
number of symmetries may double every time the tolerance is multiplied by L.

**6. Walls.** Not read yet when this was written.

**7. Missing, exactly.** One H with the scale-free statement "whoever nearly commutes with S is near somebody who commutes with S much better".
Not true for all bi-invariant lengths: K = (Z/m)[Q] semidirect Q with the transport length and u = one grain of sand at 1. There [u,s] moves
the grain by one step, [u,h] by |h| steps, and no better u is near. So for the weakly sofic case K must first be cut down to simple groups.

**8. Length if it worked.** 2 pages.
