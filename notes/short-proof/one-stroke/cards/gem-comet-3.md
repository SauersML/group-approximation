# gem-comet-3: Every finite machine has an address
1. IDEA: a finite machine must be SOMEWHERE; build a group that says it is nowhere in particular; these two cannot both be nearly true.
2. PICTURE: a circle with two moves that play ping-pong: each move throws almost the whole circle into a small arc. Ask "in which arc are you?"
   The shares of the four arcs would have to be nearly unchanged by the moves, but they cannot: four arcs, each getting nearly everything.
3. GROUP: pieces K_I for the arcs I of a circle, moved by a free group: x K_I x^-1 = K_(xI). Finite thing: any.
4. WITHOUT ERRORS: from the finite machine read off how its stuff is spread over the circle (for example the share of log-size that sits in
   K_I). This gives a probability measure on the circle that the moves keep. Ping-pong moves keep no probability measure. Contradiction.
5. ERRORS: this is why I like it. "No measure is kept" is automatically robust: if x and y each throw the outside of a small arc into another
   small arc, and the four arcs are disjoint, then the shares must change by at least 1/2: m(A+) + m(A-) >= 1 - e, m(B+) + m(B-) >= 1 - e, together at most 1 (gem-frost). No epsilon hunting. The errors enter ONLY
   in reading off the address, and every single part of the machine may be read off separately and then averaged.
   It also repairs card 2: there the size lived on a line (shift one level, nobody notices). Here it lives on a circle with ping-pong.
6. WALLS: written before reading them. The wall I see: the free group itself is sofic, so the machine has to read its address off K, not off
   the moves; and if K is a union of finite groups (lamps on an orbit) then K is imitated by fair coin flips everywhere, an address "everywhere"
   with infinite total. So the total has to be finite for a reason, and the reason must be finiteness of the machine.
7. MISSING, exactly: a finitely generated K and a rule that gives every finite imitation a measure of FINITE nonzero total on the circle,
   changing little when the generators of K change little. That is an "address theorem" for K.
   NOT for K_I = Thompson's V on I: that has the whole picture and is sofic by a preprint (gem-moth). The sentence must use something V has not.
8. LENGTH: ping-pong three lines, the group half a page, the address: unknown. If the address is one page, the whole thing is two.
