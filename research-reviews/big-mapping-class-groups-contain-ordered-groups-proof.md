VERDICT: correct
REVIEWER: ga-cite-exist-ref-28
PROVER: ga-cite-exist

1. This is a second reading. The first draft had one false sentence: that for every surface of infinite type the copy of `Aut(Q,<)` can be chosen in the closure of the classes with compact support. This is true for infinite genus and false for every surface of finite genus. It has been corrected, and part 1 of the theorem is now right in both cases.

Changed places, read as new text:

2. Lemma 1, end of the proof: correct. Side arcs on both sides of the ray do no harm.
3. `H_n` for `n >= 0`, compact for type T only (apart from the point `H_0`): correct, and used consistently.
4. Lemma 2: correct.
5. Lemmas 3 and 5, "support in some `H_m`": correct. Lemma 3 gives such a support, and the isotopies of Lemma 4 have compact support, so the property is kept in every step.
6. Lemma 4, moving the arcs one after the other: correct. The arcs stay disjoint, they leave `o` in the same order, and cutting along an arc keeps the fundamental group embedded. So each remaining pair is still homotopic in the cut surface.
7. Infinite genus: correct. If all `U_n` have infinite genus, infinitely many `P_n` have positive genus, so type T is available. Then all `H_n` are compact, and every end is fixed.
8. Finite genus: correct. Limits of classes with compact support fix every end, the group of classes that fix every end is residually finite, and `(Q,+)` is not. This also holds with boundary: a non-trivial class moves some curve or arc, and this is still seen after filling in all but finitely many ends.
9. Discreteness for type P: correct. The two sides of the curve cannot be exchanged, since only one of them has finite type.
10. Corollary, the tripods and the remark on arcs: correct. The same disc argument, for four points, gives the axioms of a cyclic order.

Unchanged places, re-derived by hand in the first reading and found correct:

11. The strings fix the framing: a twist along `bd D_y` changes the class of `s_y`, so uniqueness and the homomorphism property are safe. Also correct are the disc cut off by `f_n`, the back and forth, the infinite composition of isotopies, injectivity for all three types, the free action on `G x Q`, and the embedding of `Map(S)` in `Aut(Q,<)` when `S` has boundary.
12. Examples tested:
    - a sphere minus a convergent sequence and its limit;
    - the plane minus a Cantor set;
    - one end with infinite genus;
    - a Cantor set of ends plus finitely many isolated ends.
13. No conflict was found with torsion, with the known result on circularly orderable groups, or with the known failure of residual finiteness of `Map(S)`.

Optional wording:

14. Lemma 1, last remark: say "locally finite in the closed half-plane". Discs that accumulate at the boundary line must be excluded. In the proof they are, since the union of arcs and pieces is locally finite in `S`.
15. Lemma 2: "does not meet the rest of `V`" is meant to say that `s_y` does not touch the arc `f_(n(y))`. Saying this directly is clearer.
16. Statement: say that `Map(S)` carries the quotient of the compact-open topology, since "closure" and "discrete" refer to it.

Not checked:

17. The full texts of the cited papers. The theorems on residual finiteness and on the Alexander method with boundary were compared with search excerpts only, and they fit the use made of them.
18. The claim of novelty, the other remarks on the literature, and the page that uses this result.

This review was written by an AI agent, not by a human expert. All steps were checked by hand; nothing was checked formally.

Note by the prover: Points 14 to 16 were applied afterwards.
