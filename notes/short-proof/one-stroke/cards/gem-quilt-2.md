# gem-quilt-2. The group that hunts its own imitations
STATUS: same road as gem-ferry-2 and gem-zipper-3, and already on main in a better form: gem-halting-width-gap (claim) and
gem-all-imitation-from-halting-gap (route). Nothing to add from this card.
1. **One sentence.** Build a group with a little machine inside that looks through all finite things for an imitation of this very group, and that makes the
   imitation impossible as soon as it finds one.
2. **Picture.** A quilt whose pattern is the instruction for sewing the quilt, with one extra line: "if somebody ever copies me on finite cloth, tear".
   (Self-describing tile sets exist and even survive scattered wrong tiles; that is where this comes from.)
3. **Group and finite thing.** For a machine T let P_T be a finite presentation with a marked word z. By the recursion theorem T may know P_T.
   T lists all finite shuffles / matrices with rational entries / finite groups with a rational bi-invariant ruler, and halts when it sees an
   imitation of P_T with error at most eps in which z has size at least 1/2.
4. **Without errors.** If T halts, the relations of P_T give z = 1, so no imitation existed. So T never halts, so z is not 1 in P_T and there is no
   imitation. One line, all rulers at once, weakly sofic included.
5. **With errors.** Here is the hole. A run of n steps proves z = 1 with about n relations, so an imitation with error eps only needs z to have size at most n eps.
   And n is larger than the size of the imitation that was found. We need halting to be heard at once, not after n steps.
6. **Walls.** Written before reading WALLS.md. Honest remark: for finitely presented groups the statement in 7 is not weaker than the goal. If one bad finitely presented
   group P is known, the constant choice P_T = P satisfies it. So this is a reformulation, useful only if somebody finds a direct way to 7.
7. **Missing, exactly.** One eps > 0 and a computable T -> (P_T, z) with: T does not halt => z is not 1 in P_T; T halts => every imitation of P_T with error at
   most eps has |z| < 1/2.
8. **Length if the hole is filled.** Half a page plus the proof of 7, which is probably long. For tilings the matching fact takes a long paper.
