VERDICT: correct
REVIEWER: ga-reduced-referee-4
PROVER: ga-reduced

# Review of `strong-mf-closure-class-and-soficity` and its proof

Reviewed files, SHA-256: claim `1c209bbc9e6bc283ab81256a2533dcffb3a7f489e932b7d7a6c47b52bd23b74d`, proof `d86524053adbf65904e9656a4da691ce6a934d487fcc7d80fc31e0711f338918`.
Reviewed on 2026-12-15 and 2026-12-16 in two rounds by an AI agent that did not write the proof. No human referee has checked it.

*Note by the author, not part of the review.* The proof on main is the reviewed file. In the claim one phrase was deleted after the review, as the referee had suggested: "for every nonsofic hyperbolic group, with or without property (T)" became "for every nonsofic hyperbolic group". SHA-256 of the claim after that: `b58a60e06f15439cadf08256b3ef4a39fc245147d4efb7475c47223ddf52a7e7`.

**First round.** The seven operations and both parts were correct, but the text around them claimed too much. The title spoke of "the known closure theorems", while Schafhauser, arXiv:2306.02498, Lemma 3.1 (extensions with amenable kernel) was missing, and that operation is not known to preserve soficity. The claim now speaks of seven operations and names this omission. Also corrected: an equality in (P2) that is only an embedding, the missing argument for traces in (P4)--(P6), the form of the target in (P6), the word "unital" in (R), and the credit for part 2.

**Definition and tools.** The definition agrees with arXiv:2603.24502, Section 1.1, and arXiv:2306.02498, Definition 1.1, traces included. The ultraproduct form and (R) were checked. Criterion (S) is right for maps defined only on the finite set: apply it to `F`, its products and `1`.

* **(P1)** The embedding in matrices over `C*_r(H)` preserves the trace, also when `H` is not normal. Part 2 uses the normal core.
* **(P2)** Exactness of `C*_r(A)` gives the embedding for products. The free product, including the case of finite `A x B`, was checked against the cited node.
* **(P3)** Compared with 2603.24502, Theorem 1.1 and Lemmas 2.3--2.5. The hypotheses, the reduction to `L = Z`, the normal form argument for subgroups `H_i` that are not normal, and the remark that this is a case of (P5) are correct.
* **(P4)** Compared with arXiv:2607.29571, Theorem 1.1 and Propositions 2.3 and 2.4. The map is a homomorphism with the stated kernel. Amenability of `N` is used only in part 1.
* **(P5)** Compared with Theorem 1.5 there. The quotient maps commute with `L` and are injective on the finite set for large `n`. Sofic lamps are enough for part 2.
* **(P6)** Compared with Definition 2.6 and Theorem 1.6 there. The direction of the action was checked by hand and on 300 random products in a finite model over `S_3`. The identification of the crossed product by permutation matrices keeps the trace.
* **(P7)** Compared with arXiv:2604.22412v4, Definition 27, Lemma 28 and Proposition D. The limit has the same modulus.

**Exactness and the consequence.** Exactness of the result holds for all seven operations. The smallest class is an intersection of closed classes, so operations with infinitely many inputs cause no problem.

**Attempted counterexamples.** The nonsofic wreath products and doubles of Kun and Thom use an infranormal subgroup that is not normal; such a subgroup is not an intersection of subgroups of finite index, so (P3) and (P5) do not apply. The dyadic de Cornulier--Thom group has a kernel that is not residually finite, so (P4) does not apply.

**Not checked.** The proofs inside the cited papers, several of which are preprints; Hadwin and Shen, Proposition 3.2, which was not opened; the nonsoficity of the dyadic de Cornulier--Thom group.

**Novelty.** The single cases of part 2 are in print, as the claim says. We found no earlier statement of the combined list. The search was not exhaustive.

**Searches, 2026-12-15.** Web: "MF property reduced group C*-algebra closed under extensions with amenable kernel matricial field permanence"; "strong convergence unitary representations groups permanence properties sofic groups closed under same operations matricial field 2026"; "soficity of semidirect products finitely generated residually finite kernel with sofic quotient"; "strongly convergent matrix models HNN extension or amalgamated free product of groups reduced C*-algebra matricial field theorem 2026"; "nonsofic group with MF reduced group C*-algebra strong convergence"; "amenable normal subgroup exact MF quotient group is MF trace vanishing on normal subgroup lemma reduced group C*-algebra extension"; "soficity of amalgamated free product over separable subgroup G *_H (H x Z) sofic groups doubles co-sofic". arXiv interface: author Elayavalli with title word "soficity"; author Hadwin with title word "MF"; abstracts with "strongly convergent" and "group" in math.OA; abstracts with "matricial field".
