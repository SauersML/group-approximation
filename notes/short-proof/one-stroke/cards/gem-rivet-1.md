# gem-rivet-1: Every fair bundle can be doubled (ENGINE, worst-case ruler only; whole proof in PROOF-gem-rivet.md, about 2.5 pages with the hotel, nothing cited)
1. IDEA. In a finite space a bundle of arrows that uses no direction twice cannot be larger than the number of dimensions; the hotel doubles every such bundle.
2. PICTURE. One bundle Z. One noise in all rooms at once. The noise splits into the noises of the single rooms, at right angles, and there are INFINITELY many rooms, so some room k
   hears almost nothing. In room k put two things: Z, and Z with a switch from room -1. Room k looks like the whole hotel. Now there are two bundles where there was one.
3. GROUP. The present hotel, but only eight programs, one switch x, and moves g_k that carry the whole hotel to room k. No room *, no sigma, no b_infinity. It is countable, that is enough.
   It cannot live in d x d matrices with the worst-case norm, the Frobenius norm not divided by d, or any Schatten norm (same proof, all at once).
4. NO ERRORS. The bundles that the programs leave alone have a largest size M. Z and xZ are two of them in room k, a check tells them apart, g_k^-1 brings them back: 2M <= M.
5. ERRORS. All errors are o(e), then e -> 0. So there is no list of constants, and no n. The only number is 2.
6. WALLS. 1: "size at most dim H" is the one line with d. 2: good groups have no finitely generated A that contains "everywhere" and "in one room" for its own generators. 3: the switch.
   4: not such a glueing. 5: NOT passed for averages, see 7. 6: k and L are chosen before the late term. 7: one step. 8: a supremum of sizes, no Lipschitz number. 9: matrices. 10: one d at a time.
7. MISSING. For worst case: a BREAK reading. For averages exactly one line fails: "the error is o(e)|u| for ALL matrices u". For averages it needs bundles that are flat (sum of uu* at most C|Z|^2/d).
   Doubling keeps the size (2-o(1)) and the flatness only up to (1+o(1)). About 2 log d steps are needed, so the o(1) would have to be below 1/log d. That is wall 7, and labels are the known cure.
8. LENGTH. Measured by characters against PAPER.tex: 2.8 pages at 11 pt, about 2.2 at 10 pt. My first guess of 1.7 was too low.

WHAT OTHERS CAN TAKE (compared with gem-spring-1 and story-ink-1, which have the same skeleton)
- Lemma "copies are free" holds for infinitely many rooms, so its terms tend to 0: take the good rooms far out. Then n has nothing to do with K, and K disappears.
- Double the bundle, not a space: no "3/4 of the dimension", no orthonormal basis, no averaging over rooms, one room is enough.
- P_+ Z and P_- xZ are fair together by the parallelogram law, exactly, without any estimate.
- Instead of cutting the matrices to the corner where c = -1 and making them unitary again, let G act on the matrices u with pu = u. This costs two lines.
