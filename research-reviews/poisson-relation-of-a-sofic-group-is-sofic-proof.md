VERDICT: correct
REVIEWER: ga-flow-referee-3
PROVER: ga-flow

Pages read: `poisson-relation-of-a-sofic-group-is-sofic` (claim) and `poisson-relation-of-a-sofic-group-is-sofic-proof` (proof), line by line, against Bowen and Burton (BB), arXiv:2106.09118v3.

**Result.** The theorem is proved. Repair 1 is a missing hypothesis in one line, fixed by one word. The other repairs are about wording, citations and the two remarks, which the proof does not use.

## After the repairs

I read the changed places again on 16 December 2026.

- **Proof page: correct as it stands now.** Freeness, the almost sure facts in Section 3, the citation in "Soficity", the added reason why a `(U, delta)`-approximation exists, and both remarks are right. Remark 2 has the hypotheses it needs.
- **Claim page: the theorem and its description are right.** Two statements in "Credits" needed one more change, which has been made. Both faults came from my first report, not from the prover.
  1. "Random points on finite models ... were used before ...: Liu, and, as reported there, the thesis of Singh (2016)." Liu does use random points on the models. But Liu reports about the thesis only that it computes the entropy of Poisson actions, and does not say how. Write: "Random points on finite models of a locally compact sofic group were used before, for entropy, by Liu, arXiv:2608.29599. The entropy of Poisson actions had been computed before in the thesis of Singh (2016), as reported there."
  2. "In four web searches": only two of my three searches were about the theorem; the other one was about the citation of Kun and Thom. With the prover's own search this makes three. Write "three web searches".

I have read the new "Credits"; both changes are in place, and my verdict on both pages is: correct. The list below is the first report, kept for the record; points 1 to 7 have been carried out.

## Repairs

1. **Proof, Section 0, Freeness (needed).** "Choose an open set `B` with `0 < |B| < infinity`": finite measure is not enough to find translates `B h_i` that avoid each other. An unbounded open set of finite measure can meet all its translates outside a small set. Write "open and relatively compact, not empty". Then each `h_i` only has to avoid a compact set, and such `h_i` exist because `G` is not compact.
2. **Proof, Section 3, "All equations in (1) hold ..." (clarify).** Two more almost sure facts are used at the points of `V`: that `x_phi(omega)` is in `omega ∩ B`, and that `omega` is in `dom(phi psi)` if and only if it is in `dom(psi)` and `psi(omega)` is in `dom(phi)`. Both depend only on `omega ∩ B^3`, so the same null set argument covers them. Say so.
3. **Proof, Section 0, Soficity (citation).** That this form agrees with the definition of Elek and Lippner should also be credited to Paunescu, *On sofic actions and equivalence relations*, arXiv:1002.0605, who proves that his operator form is equivalent to theirs.
4. **Proof, Section 4, Remark 1 (wording).** "Only through (2)" is not literally true. Exactness near good points is also used for `p.x.y = p.(xy)` in "Products", for "`q` is in `p.B^2`" in the variance, and for the fact that `g -> p.g` is injective and preserves measure. Suggested: "Exactness was used only near most points of the model, and only in a bounded window." The last sentence is a heuristic; "this suggests why" is better.
5. **Proof, Section 4, Remark 2 (repair or delete).** The conclusion is true, but not as argued.
   - The first half needs two hypotheses: finite positive intensity, and that `G` acts freely on the process.
   - "The same proof" fails at the variance. A local rule can put `N` points near a point, where `N` depends on the distance to the nearest neighbour, so that `N` has finite mean and infinite variance. A truncation is needed.
   - "By approximation" is not explained; the approximating processes need not be free.
   - A direct argument works. Let `P'` be a factor of the Poisson process `P`, with finite positive intensity and free action, `G` not compact. Take the relation on pairs `(P, P')` seen from a point of `P` or of `P'`. Its restriction to roots in `P` is `R(G)`, which is sofic, and this is a complete section. So the whole relation is sofic, and so is its restriction to roots in `P'`. That restriction maps onto the relation of `P'` bijectively on classes, because the action on `P'` is free. So partial maps lift, with the same products and the same measure of fixed points, and the relation of `P'` is sofic.
6. **Claim page, "Not claimed" (citation).** Corollary 3.2 of Kun and Thom gives a free ergodic action that is not sofic. That its orbit *relation* is not sofic is the paragraph after the corollary (with Paunescu, Proposition 1.15). Write "Corollary 3.2 and the paragraph after it".
7. **Claim page, "Credits" (add).** Poisson processes scattered on finite models of a locally compact sofic group were used before, for entropy: Liu, arXiv:2608.29599. As reported there, the thesis of Singh (2016) had already computed the entropy of Poisson actions. (Corrected; my first version said that the thesis is reported to use such random points.) In the text of Liu's paper I found no mention of an equivalence relation, of the Palm measure, or of the conjecture. So it is not an earlier proof as stated, but the main idea is close and should be credited.

Optional:
- Section 2: say why a `(U, delta)`-approximation exists for the given `U`. The closure of `U` is compact, so `U` lies in some `U_i`, and `M[U_i]` is contained in `M[U]`.
- Lemma 1, last line: `2 eps` for `dom(phi)` can be `eps`.
- "Products": outside `V'` both maps are undefined, so `|V \ V'|` points are enough instead of `2 |V \ V'|`.

## What I checked

**Section 0.** The use of the Mecke formula is right: a nontrivial `g` with `g omega = omega` is a point of the process, and the added point `g` does not disturb the events. The events are independent with the same probability `e^(-|B|)(1 - e^(-|B|))`; this uses that `G` is unimodular. "Not compact and not discrete" is enough. For compact `G` the classes are finite almost surely, so the relation is sofic. Both formulas (1) are right. The form of soficity gives, in an ultraproduct, a multiplicative map of `[[R]]` into partial permutations that preserves the trace, which is what Paunescu's definition asks for. The passage to a dense set `A` is right: `phi psi` and `phi' psi'` differ by at most `d(phi, phi') + d(psi, psi')`, and `Theta(phi^-1)` is close to `Theta(phi)^-1` by the relation `phi phi^-1 phi = phi`.

**Section 1.** The window `B' ∪ B'B` is right. In Lemma 1 the collision bound `eps' + sum |A_i|^2 <= eps` is right, the description of the preimages is right, restricting to points with exactly one preimage keeps both directions half-local, and all bounds hold. The total distance is at most `5 eps`, counting the first removal.

**Section 2.** (2) needs products in `B^8` only, so `B^10` is enough. `M[U]` is a Borel set. The mean and the variance in (3) are right; if `p.B` and `q.B` are disjoint, the added point `q` does not change what is seen from `p`. The bound `delta m (1 + |B^4|)` is right. If `nu(F) = 0` then `N_F = 0` almost surely, also for the window `B^3`.

**Section 3.** Injectivity, products and fixed points are right. Final constants: the maps in "Products" differ on a share of at most `0.21 eps`, the shares of fixed points are off by at most `0.31 eps`, and the probability of failure is at most `eps/10` plus a term that tends to 0 as `m` grows. The order of choices (`A_0`, `B`, `U`, `delta`, then `m`) is right.

**Claim page.** The quotation is exact, it is in Problem 19, and it is on page 31. Definitions 8 and 9 and Lemmas 2.1 and 2.5 are numbered correctly. The relation is the one of BB: the Poisson process with the point 1 added is the process "conditioned" to contain 1, and with intensity equal to Haar measure no further normalization is needed. The theorem holds for every choice of Haar measure. That Bernoulli actions of sofic groups are sofic is indeed due to Elek and Lippner. "Only if is true" is what is proved here. "If is false", "the converse is false", "answered completely" and "weaker" (in the strict sense) rest on the other page.

## Weakest point

The proof itself has no weak step left after repair 1. It leans most on the equivalence of the definitions of soficity for relations, which is cited and not proved. I checked that Paunescu states it and that the form used here gives his definition; I did not check his proof.

## Not checked

- The page on the false direction.
- The text of Elek and Lippner, and of Dykema, Kerr and Pichot, beyond what others quote from them.
- The proofs in Paunescu, in Kun and Thom, and in Liu; the thesis of Singh.
- Whether the theorem can be deduced quickly from the entropy results in repair 7.
- BB's definition read literally allows an empty model. I read it, as the proof does, with models that are not empty.

## Searches

Three web searches on 16 December 2026:
1. "Poisson point process locally compact sofic group equivalence relation sofic"
2. "Kun Thom sofic group free action not sofic equivalence relation arXiv 2608.06222"
3. "Palm equivalence relation of Poisson process sofic, cross-section equivalence relation, locally compact sofic group"

I also opened the arXiv pages or files of 2608.29599, 2608.06222, 1002.0605 and 0906.3619. I found no earlier proof of the theorem. Only searches 1 and 3 were about the theorem; search 2 was about a citation. Two searches do not show that there is no earlier proof.
