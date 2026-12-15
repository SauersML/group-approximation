# Finite crossing and tableau audit, 72

Read `research/artifacts/gq-bh-g2-fixedpoint-a-crossing-layout.md` and the ordinary and minimal crossing-wire rigidity claims and proofs at af80e30632cf8b4eb007de125cfccf173d550bbf. This repairs a **finite, prescribed-coordinate gadget**. It is not an existence claim for a hierarchy.

## Literal defects

* As already noted by the referee, offset opposite sides cannot match. Aligning them also requires routing the collinear segments disjointly.
* Even after the END fix, the box table gives BLANK at `(c_q,Y_0)` and `(c_q,r_q−1)` and throughout every intervening non-copy row of the columns. This breaks all vertical inputs independently of the bit values. In the old table add V at **every** `(c_q,y)` not already FAN or CROSS, and continue V up to the input. The private-line gap of three also does not describe the last columns spaced two apart. Below is an alternative with wider gaps everywhere.
* The disjoint alphabet makes `none` incompatible with `∗` at the vertical boundary of the tableau; neither a headed start nor a tape blank matches an exterior BLANK below the tableau, nor is a raw wire bit a cell symbol. Initialization and terminal rows require special rules, not intersections with the ordinary table. The top boundary should explicitly forbid all messages and specify admissible bottoms. Head-free bottoms on their own do not certify acceptance without the one-head invariant.
* The minimal proof A3 lists pure zone and pure wire cases; the windows in B.3 also include **mixed** cases. Even in pure wires, equality to an outer bit may require following a turn or branch, and END itself has no output. A proof on prescribed roles follows below. It does not by itself establish A2's global phase assumption.

## One routing, with explicit inequalities

Use the original coordinate increments. Index cells from 0 to N−1. Set `f=4 floor(N/128)` and `m=2f`. Let `K=4k`; number the four batches B,L,R,T in that order, with `i=1,…,k` within a batch, `q=1,…,K` overall. Write

```
p_i=16f+4i,   l_i=3f+4i,   d_i=29f+4i,
h_q=4f+4q,    c_q=10f+4q,  r_q=10f+4q,   E=10f+4K+4.
```

Choose transition budget D ≥ 1 and padding P with `D+4 ≤ P` and `2P+4K+16 < f`, allowing any fixed polynomial in log N for sufficiently large N. Set `Y=12f`. For each input trace an axis-aligned path through the following vertices in order, followed in every case by `(c_q,h_q)`, `(c_q,Y−1)` and the edge into the tableau:

```
B: (p_i,0),   (p_i,h_q)
L: (0,p_i),   (l_i,p_i), (l_i,h_q)
R: (N−1,p_i), (d_i,p_i), (d_i,h_q)
T: (p_i,N−1), (p_i,h_q)
```

Include the input border edge. At `(c_q,r_q)` branch right along that row through `(E,r_q)`, ending there. Use exactly the path incidences: one bit copied on each two-edge straight or bend, three equal at the branch, one at END, separate opposite-edge equalities for a straight transverse intersection. All unused edges are `∗`. In particular there is V in every gap on the last ascent. Thus `(c_b,r_a)` for `a<b` is CROSS, giving complete co-location whether or not additional crossings occurred earlier.

Check: the common columns `p_i` of B and T have a gap since `h_B<h_T` for the paired indices; the L and R segments on the same `p_i` row are separated by `d_i−l_i`. All other parallel tracks have distinct line coordinates at least four apart. A turn uses two private lines at one point; on a reused line the other segment is far away. No turn, branch or END collides with another strand. Distinct path intersections are straight crossings. The box is below the L and R input rows and left of the T columns. Only perpendicular copies of the corresponding side bit enter each width-m margin; corners have none. The region between `x=9f` and `x=12f` immediately above the tableau up to `y=15f` is free. This leaves room for separated frame sites if desired.

Every interior routing vertex except the last wire-to-zone contact lies on the mesh of multiples of four. If a 2×2 window meets perpendicular segments then it contains the intersection of their supporting lines. Each segment reaches that intersection: it could fail only by ending one unit short, impossible on this mesh. Border and wire-to-zone exceptions are straight approaches far from perpendicular wires. Parallel disjoint segments cannot both occur there. Consequently a window away from the tableau meeting distinct bits contains a CROSS; across block boundaries aligned wires match and are a single shared bit, or the window is blank. Enumerating all actual transverse crossings, **including those outside the box**, costs O(K²) sites by testing pairs of segments. There are O(K) turns, branches and endpoints. Coordinate tests require no scan along a length-N segment.

## Tableau convention

Use zone columns `[c_1−P,c_K+P]`, rows `Y,…,Y+D−1` for D updates, row `Y+D` for a cap. Take a deterministic one-head machine with L/R moves, accepting only in a distinguished absorbing state; no transition for rejection. A stay move can instead be included as a no-message local headed update. Its tape includes any fixed read-only tracks; preserve those in every transition. Use the original (a)–(f) on **logical** bottom symbols. Choose head start `c_1−1`, initially blank work there, input bit symbols at `c_q`, other work blank. Program and any delimiters or rank tracks are prescribed columnwise, and the machine is understood to read this spaced format. P keeps a D-step head away from the ends. The machine's actual predicate and runtime bound are separate hypotheses.

* At row Y the physical bottom is just `0` or `1` at the input columns and `∗` elsewhere. Decode to the logical initial tape and start head as above and apply one ordinary update. Above row Y physical bottoms are tape or headed tape symbols. Check read-only data at every row.
* Use `none` on internal no-message edges. At either outer side require logical `none`, **encoded by** `∗` there alone; no arrival or departure across the boundary. Exterior tiles can remain BLANK.
* The cap allows exactly unheaded tape or accepting-headed tape bottoms, with internal sides `none`, exterior sides and top `∗`. It has no sending or receiving tiles. No ordinary transition is allowed in the cap.

On an internal interface the right-moving predicate for each state is computed from the logical bottom of the left cell, the left-moving one from that of the right cell. The remainder is no message. The upper symbol is then a function of the bottom and sides. Starting with one head, a move forces one matching receiver, no other incoming arrow can arise, acceptance freezes, and rejection or an illegal move admits no continuation. Thus a full prescribed block exists uniquely for a bit word iff this machine accepts by D. For partial rules one need not evaluate through an undefined transition: any nonzero joint input summand would itself give a valid scalar completion by the face identities and partition of unity.

## Fixed-role 2×2 reconstruction, including mixed cases

Assert at most one completion for a given boundary, not extendability. In any window with prescribed ordinary roles:

1. Trace any internal wire edge backwards toward its source, using the appropriate opposite edge at CROSS, the stem at FAN, and the predecessor at a bend. At END trace its sole incident bit upstream. The directed trees have no cycles and begin outside the window or on its border. This determines all wire edges, including those entering the initialization row. Other exterior-to-zone contacts are fixed blanks.
2. Process the zone portion bottom row first. Every bottom is now known from a window boundary, a wire, a prescribed blank, or a preceding top. A shared internal side between zone cells is determined by the two sending predicates and their complement; a side on the zone boundary is fixed, and any other side is on the window boundary. Compute tops. Repeat for the upper row if it meets the zone. This includes windows straddling sides, the cap, the initialization row, and all four corners, without invoking a one-head hypothesis on arbitrary local patches.
3. These are face identities for edge idempotents as well: equality along a prescribed strand, sums of bottom projections for the sending predicates, and within-face products for the top. Thus scalar outer edges force scalar inner edges **given those roles**. No commutation across arbitrary faces is needed.

There are polynomially many sites in log N touching the zone or junctions and, after fixing coordinates and tracks, boundedly many local fillings per site for a fixed supplementary alphabet. Enumerate all locally valid windows, including mixed ones. In a proposed 2×2 replica with its eight outer colors prescribed, every corner sees two outer coordinates. If ordinary tile roles are indexed by their apparent coordinates and a frame tile can fake at most one edge, a frame tile cannot substitute at that corner: at least one genuine coordinate would force a source-site coordinate disjoint from frame sites. This exclusion needs the frame sites disjoint from **all four cells** of each copied window. It is a conditional local check, not phase recovery.

## Limitations

These checks repair finite geometry, acceptance and determinacy only. They do not show that frame locations are known before the coordinate PVM is constructed, that unintended global tilings or operator sectors are excluded, or that a variable-rank verifier closes, its encoded fields satisfy the recurrence hypotheses, or its shifts are nonempty, minimal or rigid. In particular, the sentence in minimal proof A2 about connected non-slot faces is not itself a construction of a common non-slot set in an arbitrary face-local edge family. The finite lemma should not be cited as supplying that missing premise.
