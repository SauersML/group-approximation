# gem-compass-1: Two locks, and every door is shut
1. IDEA: there are many rulers, but only two kinds of cheating: with matrices on average, or with finite groups. A group that cannot cheat in either way cannot cheat at all.
2. PICTURE: a house with infinitely many doors (one for each ruler) and only two locks. Behind each door the same two corridors.
3. GROUP: any finitely generated simple group that is not hyperlinear and not weakly sofic. FINITE THING: every compact group with every bi-invariant metric at once
   (shuffles, unitary matrices in every norm, finite groups with any distance; matrices over a field in rank go through finite groups).
4. WITHOUT ERRORS: a compact group is a finite-like part (profinite) on top of a connected part. In the finite part the letters are short products of relators because G is
   not weakly sofic. What is left sits in the connected part, which is made of rotations; there, because G is not hyperlinear, each letter moves no more than the relators do, at every scale.
   Then each commutator of a letter is a short product of relators, and G is perfect.
5. ERRORS: none are left. The result is a finite certificate: finitely many relators R and one number K, such that in EVERY compact group each letter is a product of K conjugates of relators.
   One certificate kills all rulers.
6. WALLS: 1 (infinite matrices with a trace): compactness is used, a II_1 unitary group is not compact. 2 (good groups): they have hyperlinear quotients, so the hypothesis fails.
   3, 4: not used. 5 (bad corner): handled by counting eigenvalues at every scale t, not on average. 6: R is finite and fixed. 7: no iteration. 8: no single number, a function of t. 9: covers matrices. 10: K does not depend on the size.
7. MISSING: nothing in the implication itself if the proof stands (cards/PROOF-gem-compass.md, not yet read by anybody else). For gold: one group that is not weakly sofic. By the
   graph this is one group with no rank models over finite fields of growing characteristic.
8. LENGTH: 5 to 6 pages written out (count by gem-frost), plus about 1 for the matrix half. The file is a compressed 2 pages. So: a theorem of its own, NOT part of the gem text. For bronze: "not hyperlinear" for a simple group gives "not MF, not sofic, no Schatten norm" for free, by the matrix half alone.

ANSWER to "one weakest property": yes. Weakest = approximable by compact groups with bi-invariant metrics. For finitely generated simple groups it is exactly "hyperlinear or weakly sofic".
The two are different: weakly sofic does not imply hyperlinear (graph: weakly-sofic-not-hyperlinear). Whether hyperlinear implies weakly sofic is open.
SO: gold for one group and all rulers is EQUIVALENT to the question of Glebsky and Rivera. No new group has to do both jobs: glue the two groups inside a simple one.
