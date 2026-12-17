# gem-whisper-1: The echo (a finite town must repeat a rumour, and here a repeat is fatal)
STATUS: CLOSED ROAD, for all M. Page gem-bounded-pigeonhole-gives-nothing (on main, rests on Sela's Theorem 2.1, review asked from gem-needle).
It also covers shift graphs. Not covered: graphs of large chromatic number without large complete or shift graphs inside.
1. IDEA: Walk forever in a finite town and you come back; build a group where coming back ONCE already means that nothing ever moved.
2. PICTURE: numbers s in a world where every nonzero number has a reciprocal. A finite thing has fewer places than numbers, so two numbers
   s, t look the same; then d = s - t looks like 0; then 1 = d * (1/d) looks like 0. Everything looks like 0.
3. GROUP / FINITE THING: x(s) = "add s", with [x(d), y(1/d)] = z for all d not 0. The finite thing: ANY finite group with ANY bi-invariant
   distance (also U(d), any totally bounded group). So this would be GOLD: weakly sofic included. General form: words x_1, x_2, ... in G such
   that for all i<j a fixed z (not 1) is a product of M conjugates of (x_i^-1 x_j)^+-1.
4. NO ERRORS: pigeonhole, one line, see 2.
5. ERRORS: everything survives if the relations "z = M conjugates of x_i^-1 x_j" cost at most K defining relations, with the SAME K for all
   i<j ("cheap"). Then z^ has length <= (K + M) eps. No norm, no spectrum, no stability.
6. WALLS: written before reading WALLS.md. My own wall: a chain of whispers of length n costs n errors. Cheap = every chain has length <= K.
7. MISSING, exactly: a finite set R of relations in a free group F, z not in <<R>>, constants K, M, and for every n words x_1..x_n in F such
   that for i<j z is a product of <= K conjugates of R^+-1 and <= M conjugates of (x_i^-1 x_j)^+-1.
   WHAT I CAN SHOW: M = 1 is impossible. (All x_i^-1 x_j cheaply conjugate to z: the planar diagrams with three holes z and <= K cells have
   boundedly many edges, so finitely many shapes up to twisting by powers of z. By pigeonhole the x_k are x_2 g z^a v z^-a g^-1 with one v and
   infinitely many a; then v^-1 z^n v z^-n is cheaply conjugate to z for large n, the long z^n must glue to z^-n, that forces v to be a power
   of z, so z = 1.) For M >= 2 handles appear (the punctured torus: [w,y] ~ [a,b] for EVERY primitive w), so infinite families are free of
   charge there. But if a "generic" w works, then it works for a new free letter w, set w = 1: contradiction. So the x_i must be special.
8. LENGTH if it worked: one page. HONEST: I expect a no-go theorem for all M, by the same finiteness of shapes. That would be a wall.
