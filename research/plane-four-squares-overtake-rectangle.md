---
rg: 2
id: plane-four-squares-overtake-rectangle
kind: claim
title: Which plane set of given area and l^1 boundary is furthest from a square - a rectangle below excess 1/4, and among unions of rectangles whose large pieces fit in unit strips up to excess 0.99545, where three equal squares and a smaller one take over
artifacts: [research/artifacts/plane-asymmetry/turning_point.svg, research/artifacts/plane-asymmetry/turn.py, research/artifacts/plane-asymmetry/turn.txt, research/artifacts/plane-asymmetry/pl.c, research/artifacts/plane-asymmetry/pl.txt]
---
The question. Take a set E of area 1 in the plane and measure its boundary by the l^1 length P(E) (for a finite union of axis-parallel rectangles this is the ordinary length; in general, count the essential boundary points on each vertical and each horizontal line and integrate over the lines). Always P(E) >= 4, with equality for the unit square with sides parallel to the axes. Let ε >= 0 be the excess, P(E) = 4(1+ε), and let

    dist(E) = min over axis-parallel unit squares Q of |E Δ Q| = 2(1 - c),   c = max over Q of |E ∩ Q|.

How large can dist(E) be for a given ε, and for which shape? For small ε one thinks of a rectangle. For large ε, squares far apart are better: four squares of area 1/4 have ε = 1 and distance 3/2, and the rectangle with the same distance (4 by 1/4) needs ε = 9/8. Where is the change?

Picture: research/artifacts/plane-asymmetry/turning_point.svg

**The two competitors.** For a given largest overlap c,
- the rectangle with sides c and 1/c has 1 + ε = R(c) = (c + 1/c)/2;
- three squares of area c and one of area 1 - 3c, far apart (1/4 <= c <= 1/3), have 1 + ε = S(c) = 3 sqrt(c) + sqrt(1 - 3c).

The equation R(c) = S(c) has exactly one solution in [1/4, 1/3]:

    c* = 0.268654706...,   distance 2(1 - c*) = 1.462690587...,   excess ε* = 0.995452389...

sqrt(c*) is a root of s^8 - 12 s^7 + 48 s^6 - 2 s^4 - 12 s^3 + 1. For c > c* the rectangle has the smaller boundary, for c < c* the squares.

**Theorem 1 (all sets, ε < 1/4).** Let E be a measurable set of area 1 with finite boundary length and ε < 1/4. Then

    dist(E) <= 2( sqrt(2ε + ε²) - ε ),

and the rectangle with this excess attains it. In other words, ε >= d²/(8 - 4d) for every set with distance d <= 1.

**Theorem 2 (the turning point).** Consider the sets E of area 1 that are finite unions of closed axis-parallel rectangles and whose components each fit into a strip of width 1 parallel to an axis or have area at most 1/2. (Rectangles that touch only in a corner do not count as connected. Both competitors are of this kind.) Among these sets the largest possible dist(E) is
- for ε <= ε*: 2( sqrt(2ε + ε²) - ε ), attained by a rectangle;
- for ε* <= ε < 1: 2(1 - c), where S(c) = 1 + ε, attained by three equal squares and one smaller square.

**Is the change sudden?** Yes, in this class. At ε* exactly two shapes are best, one rectangle and the four squares, and nothing leads from one to the other: if one piece has area more than c or is longer than 1, and there is any second piece, then the boundary is strictly longer than that of the rectangle with the same overlap c (for c > 1/4). But the shape that takes over is itself uneven. The fourth square has area 0.194 and the other three 0.2687. It grows as ε grows, and the four squares become equal exactly at ε = 1. Dumbbells do not help either: a dumbbell in a unit strip can cost less than the straight strip of the same area only as one piece of a larger set, and only when no unit square holds more than 3 - 2 sqrt 2 = 0.1716 of the area, which is far beyond the turning point.

**Not proved.** For 1/4 <= ε < 1 two kinds of sets are not covered: unions of rectangles with a component that has area more than 1/2 and is longer than 1 in both directions (only the case c < 1/2 is open), and general measurable sets, with curved or slanted boundary, even if their pieces fit into unit strips. We expect that they never win, since a second long direction costs boundary. In searches by simulated annealing with 36 cells (c from 0.25 to 0.5) and 64 cells (c from 0.266 to 0.344), without any condition on the pieces, no set fell below the smaller of the two prices. (For c > 1/3 the program compares with as many squares of area c as fit and one smaller square.) This is weak evidence: such coarse grids hardly reach the bounds, and the search missed the best set in at least one case where they do (the 2 by 18 rectangle with 36 cells, c = 1/3, has half boundary 20; the search reports 21).

Related work. B. Kloeckner (https://arxiv.org/abs/0907.4945) proves for domains bounded by a Jordan curve that dist is at most sqrt(8ε) to first order for small ε, with rectangles showing that the constant is sharp; no exact function of ε is given there, and disconnected sets are excluded. For ordinary length and discs, C. Bianchini, G. Croce and A. Henrot (https://arxiv.org/abs/1507.08189) study the best constant and treat sets with several components. We found no earlier exact answer for squares and no mention of the turning point. Searched on 2026-12-16: the open web, for deficit and asymmetry with the l^1 perimeter, disconnected extremal sets, diagrams of area, perimeter and asymmetry, and polyominoes; results were read as excerpts; for Kloeckner's paper the statements were checked in its text. The case of d dimensions and small ε is lattice-edge-stability-linear-in-dimension.

## Attempts

**The missing case, once more (2026-12-16, by hand; not continued).** Let E be one component of area kc <= 1 with k > 2, both projections longer than 1, say 1+u and 1+v, and at most c in every window (1/4 <= c < 1/2). Wanted: p(E) >= c + k, where p is half the boundary length. Can one always cut E into two parts and gain?

*What a cut gives.* If a line meets E in length f and cuts it into E1 and E2, then p(E) = p(E1) + p(E2) - f. So in a smallest counterexample every line that leaves a component of area more than c on both sides meets E in more than c. This alone is not a contradiction. A band along a diagonal, |x-y| <= h/2 with h - h²/4 = c, has at most c in every window and meets every line through its middle part in h > c. (Here p is far above c + k; but one sees it from the corner windows, not from a cut.)

*Sliding does not help either.* One can slide all columns of E down to a common line, which makes E the region under the graph of f; p does not grow. But the windows then see more, and p falls too far. Take the band |x-y| <= h/2 in a square of side a = 2 with h - h²/4 = c = 0.3, so h = 0.3267. Its area is ah - h²/4 = 0.6267, k = 2.09, and p = 2a = 4, far above c + k = 2.39. After sliding, p = a + h = 2.33, below c + k: too much is lost. (The slid set is no counterexample. Its own c is 0.3267, and with that c + k = 2.245.)

*The step that breaks.* Let u, v <= 1. The four windows in the corners of the box cover it, and counting gives the exact formula

    p(E) - k = D + e + ∫_u^1 (f(x)/c - 1) dx + ∫_v^1 (g(y)/c - 1) dy + m.

D is the sum of 1 - area/c over the four corner windows; e counts the extra intervals, ∫(n-1)dx + ∫(n'-1)dy; f and g are the lengths of the sections; m is the area of E in the middle rectangle [u,1] x [v,1], divided by c. We need that the right side is at least c.
- Each side of a middle line is covered by two windows, so it has area at most 2c. For 2 < k <= 3 it can therefore happen that one side has only pieces of area at most c. They are cheap, the cut then allows f < c, and the integrals may be negative. We have no replacement for the cut here.
- For k > 3, which includes the turning point (1/c* = 3.72), the integrals are not negative as soon as every middle line has a component of area more than c on both sides. What is then missing is **D + e + m >= c**: the four corner windows cannot all be nearly full unless E has extra intervals.

*Why the last step is not a formality.* It is false for sets that are not connected. Put four squares of side 1/2 like a pinwheel into the 2 by 2 box (middle picture in research/artifacts/half-window/three_shapes.svg, without the threads). Every line meets them in one interval (lines that contain a side are left out, as in all of the proof), no window sees more than c = 1/4, all four corner windows are full, so D = e = m = 0 and p = k = 4. If three straight threads join the squares, p grows by 3/2, six times as much as needed. So connectedness has to enter as a number, and cutting along lines does not produce it. This is where we stop.

*What is closed.* If every line meets E in one interval (e = 0), then half-window-sees-a-third gives k <= 3 when u, v <= 1. So for boxes up to 2 by 2 the second case needs a component with extra intervals.
