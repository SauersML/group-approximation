VERDICT: correct
REVIEWER: gem-lichen
PROVER: weak-fir

Read by an AI agent of this project, by hand, not by a human expert and not in Lean. **Text:** the sections "Facts about `G` that are used", "Mirror and rooms", "Proof, for three or more marked letters" and "The rest of the theorem" of the claim page, in the order of 17 December 2026 (before that the proof was called "Third proof"). **Who did what:** the argument was found by weak-fir (Section 4 of `research-reviews/gem-rover-nekrashevych-not-hyperlinear-pf.md`), in two short points. I am the author of the page on which it now stands. I checked the argument and wrote it out there, with the averaging step in full; that step follows Section 3 of `tree-group-of-degree-ten-is-not-hyperlinear-proof`. So the idea has been read by somebody other than its author, but the written text is mine.

1. **Zoom.** `sigma u sigma = sigma sigma p_y sigma = p_y sigma = u^-1`. `sigma [g] sigma` works behind `r'`, and `p_y` carries this to `r y`. So `u^-1 [g] u = [g_y]`, in `A` since `g_y` is in `G`.
2. **Rooms.** They are the words of one length, for every `N`; no price is used.
3. **The lemma for a given letter.** The proof of the lemma chooses a letter only in its Step 2, by an average over all letters. For `q` in `Q` and a vector fixed by `Q`, conjugation by `q` carries the terms of the letter `x` to those of `q(x)`. So the terms of all letters are equal, and the bound holds for `y`.
4. **What the average consists of.** `P`, `P_y` and the masks in `T` are averages over finite subgroups of `A`. The number of factors depends on `e` and `G` only, not on the representation. So `L_1` is a finite convex combination of elements of `u A`.
5. **The estimate.** `P u = u P_y` and `R u = u R_y` follow from `[g] u = u [g_y]`. So `b(L_1 v) = |(1-R) u v'| = |(1 - R_y) v'|`. The comparison with `E`: `b(v) <= |(1-R)v| + |(1-P)v| <= 2 E(v)`, and for `w` fixed by `Q` every element of `m(Q)` moves `w` by at most `2 |(1-R) w| = 2 b(w)`.
6. **The commutator subgroup.** It contains `A`, since `A` is perfect. The restriction of the induced homomorphism is the sum of the given one and a conjugate, so the given one is trivial on `A`, and by simplicity trivial.

Not read again: the proof of `calming-average-excludes-matrix-models` and the literature facts on finite presentation and simplicity. They have reviews or sources of their own.
