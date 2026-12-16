# Branching pairs: what is not proved or not reviewed (2026-12-15)

Nothing in this note is a claim of the graph. Proved statements are in `research/branching-kazhdan-pairs-are-not-hyperlinear.md` and the nodes it names.

## 1. How far the input of the tracial half was checked

`kazhdan-commutants-are-internal` is Theorem 1.2 / 6.7 of Liu's manuscript of 20 September 2026, with a derivation on main that was accepted before this lane started (`kazhdan-internality-from-blocks-and-exhaustion`); this lane did not re-read that derivation. It is also Theorem B of arXiv:2609.37761v2, whose proofs are based on that manuscript, so the two are not independent confirmation. The citation of Theorem B is the route `kazhdan-commutants-are-internal-via-published-thm`, from another lane; it says that sections 2 to 5 were not read there, and the reading below fills that in. Three fresh AI referees read the proof of Theorem B on 2026-12-15, one each for sections 2 and 3, section 4, and section 5 with the deduction of Theorem B in section 6, each taking the other parts as stated. Each found no gap and only small repairs in the presentation:
- Corollary `phy:lifts` uses two bounds that are proved inside earlier proofs and not stated there. Choosing the number of iterations more slowly removes the need for them.
- In section 4 the coarea lemma has to be applied to the square root of the operator, and then gives a half-open spectral cut.
- A trace convention in Lemma `pov:selection` has to be stated. Read literally it changes a constant only.

The full reports, with line numbers, are in `research/artifacts/branching-pairs/theorem-b-reading-2026-12-15.md`.

Later the same day a fourth reader, started by `ga-audit`, read sections 2 to 6 as one proof, read the two delicate places below a second time, and followed the quantum Cheeger inequality to a source that proves it. They found no gap. Three more readers did the same for Liu's manuscript, sections 3 to 6. The record is `research/artifacts/internal-commutants-reading-2026-12-15.md`.

Not done: any formal proof, and a refereed publication. The most delicate places named by the referees: the lemma `pov:selection` with its slow gain in the parameter, and the transfer of minimality to subprojections in section 4.

## 2. The second proof depends on a statement that is now proved in Lean

`contracting-branching-pairs-are-not-hyperlinear` and the route `branching-kazhdan-pairs-via-prediction` are written and refereed. They use `no-rooms-in-matrix-algebras`. That statement is the group-free half of the direct argument for 2V. It is now proved in Lean (`no_rooms` in
`GroupApproximation/TwoTapes/NoRooms.lean`), and one AI agent compared the definition of rooms there with the one used here. Not in Lean: the step from branching pairs to rooms. For pairs that do not commute see `branching-kazhdan-pairs-have-equal-commutants` (16 December 2026).

## 3. Few relators

Landed as `nonhyperlinear-groups-with-few-relators`. Not verified: whether the thirteen-relator construction, started from a universal torsion-free group, gives a torsion-free example with 2 generators and 13 relators. It would need a torsion theorem for the small-cancellation step in that paper.

## 4. Open here

- Is there a finitely presented residually finite Kazhdan group that contains its square? It would make both vertex groups of the amalgam finitely presented and residually finite.
- Does the tracial criterion hold with one-sided inclusions for `x_1, x_2, x_1^(-1)x_2` and two-sided ones for `y`?
- Is there a version with explicit constants, as small cancellation would need? A version with finitely many relations and no constants is immediate by compactness. Let `(A,D)` be a branching pair of Kazhdan groups in
  `G = <A, D, x_1, x_2, y>`, let `r_1, r_2, ...` be all words in a finite generating set `S` that are trivial in `G`, and let `w = [a,a']` with `a, a' in A`. For every `ε > 0` there are `n` and `δ > 0` such that for
  every `d` and all unitaries `u_s in U(d)`, `s in S`, with `‖r_i(u) - 1‖_2 ≤ δ` for `i ≤ n`, one has `‖w(u) - 1‖_2 < ε`. Otherwise counterexamples for `n = 1, 2, ...` and `δ = 1/n` would define a homomorphism from
  `G` to the unitary group of a tracial matrix ultraproduct that does not kill `w`. What is missing is `n` and `δ` as explicit functions of `ε`. This needs the internality of commutants with explicit constants.
