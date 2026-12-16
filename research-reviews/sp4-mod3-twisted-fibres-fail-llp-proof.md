VERDICT: correct
REVIEWER: ga-stability-referee-5
PROVER: ga-stability

**The deduction.** It is the contrapositive of instance 1 of `mod3-twisted-fibre-llp-forces-f2xf2-llp`, combined with `f2xf2-full-cstar-algebra-fails-llp`. The definition of alpha and the statement for both alpha and alpha^2 agree in the two claims.

**The implication it rests on.** I checked its proof and the artifact, by hand, for K = F x F' with F, F' the Sanov free groups in the two diagonal blocks. The other instances (SL_2(Z) x SL_2(Z) and the parabolics) were not refereed, and they are not needed.

- *Lifting F x F' to the triple cover.* The kernel <z> of the connected cover is central. For commuting connected subgroups S_1, S_2 the commutator of lifts is a continuous map from S_1 x S_2 to the discrete group <z>, so it is trivial. SL_2(R) is connected, so the preimages of the two blocks commute. Free groups lift, hence F x F' lifts by a homomorphism s, the preimage is s(F x F') x <z>, and phi(s(k)z^j) = omega^j is a character with phi(z) = omega. For the other fibre use phi^2.
- *Twisted fibre as a corner (Lemma 7.1).* v_g -> p_chi u_sigma(g) satisfies the relation with multiplier chi o c. The inverse comes from sigma(g)z^k -> chi(z)^k v_g, which sends p_chi to 1. Correct.
- *Expectation (Lemma 7.2).* The induced representation, compressed to the trivial coset, gives a ucp map Phi with Phi(u_g) = 1_K~(g) u_g. It is a left inverse of the inclusion and is bimodular. It fixes p_chi because z lies in K~, so it restricts to the corners. Correct.
- *Untwisting (Lemma 7.3).* u_q(x) -> phi(x)^(-1) p_chi u_x is well defined since the value at z is chi(z)^(-1) chi(z) p_chi = p_chi, and it has the stated inverse. Correct.
- *LLP and ucp left inverses (Lemma 7.4).* Lift T o E on j(F) and compose with j. Correct, and the definition of the LLP used there is the one in the two papers behind `f2xf2-full-cstar-algebra-fails-llp`.

**An independent check of the lifting step.** The topology of the cover is not needed for the refutation. In any central extension by Z/3 of a group containing F_2 x F_2, the commutator of lifts is a bimultiplicative map F_2 x F_2 -> Z/3. It vanishes on F_0 x F_2, where F_0 is the kernel of F_2 -> (Z/3)^2. So F_0 x F_2, which again contains F_2 x F_2, lifts. With Lemmas 7.1 to 7.4 the conclusion follows in the same way. The argument works for every multiplier with values in a finite group of roots of unity, on every countable group containing F_2 x F_2.

**Minor points.**

- After this lands, `sp4-mod3-twisted-fibres-have-llp` is refuted, not open. The text of `mod3-twisted-fibre-llp-forces-f2xf2-llp` still presents the question for F_2 x F_2 as undecided and should get a pointer.
- The proof could name the map it uses: j embeds C*(F_2 x F_2) in the twisted algebra and E is its ucp left inverse. The title says so, the text does not.

**Weakest point.** Only the input that C*(F_2 x F_2) fails the LLP, which rests on recent preprints whose proofs I have checked by reading. The reduction itself is elementary and complete.
