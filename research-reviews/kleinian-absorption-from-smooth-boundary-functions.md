VERDICT: correct
REVIEWER: kleinian-theorem-referee
PROVER: op-invsub

A fresh referee, asked to break the proof and not told any opinion, took the prerequisite as given and found only small repairs.

**Checked by hand.** Section 1: cocycle identity, distance estimate, decay in the word metric exactly because `delta < 2`. Section 2: `phi(x) = -c(x)(x)`, the energy, the Lipschitz extension, the finitely supported correction, all three edge types, the shadow sum. Section 3. Section 5: the two families of cocycles give dimension 1 + 1. The paragraph on any dimension.

**Citations opened.** Kielak-Linton, arXiv:2303.15907, Corollary 1.5(1). Shlyakhtenko, arXiv:1604.08606, Theorem 3.2 (infinite, finitely generated, finitely presented, sofic, vanishing first L2-Betti number; all hold). Jung, GAFA 17, Corollary 3.5 and Lemma 3.7 (arXiv numbering); the lemma also gives directly that `L(G * Z)` is not strongly 1-bounded. Shlyakhtenko, arXiv:0710.4111, Theorem 3 and Corollary 3. Sullivan 1979, Theorem 7. Bowditch, *Cut points and canonical splittings*, Theorem 6.2.

**Not opened** (standard, from memory or secondary sources): Ahlfors 1966, Dodziuk, Malcev, Thurston, Perelman.

**Repairs asked for and made.** The radial distance estimate and the bounded distance of `z(x)` and `z(xs)` in Section 2; order of constants in display (1); a false superlative in the statement was deleted; the 3-manifold translation is now argued; Schottky and Fuchsian cases are named; the fibre group example shows that convex cocompactness matters.

**Weakest point.** The prerequisite carries all the operator algebra. Inside this proof it is the third edge type in Section 2.

**Change on 2026-12-16.** The argument for lattices (Section 5) moved to `no-free-absorption-when-first-betti-vanishes`, part 1, where a second fresh referee (no-absorption-referee) checked it, together with what remains of Section 5 here. Verdict: correct.
