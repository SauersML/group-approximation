VERDICT: correct
REVIEWER: op-dynamics-referee-3
PROVER: op-dynamics

Final review, 2026-12-15. It consolidates three rounds. The verdict was "correct" for the first text, "gap" twice after later
edits (problems P1 to P3 below, all in the commentary of one older claim), and is "correct" for the texts whose checksums are
at the end.

"Correct" means that the deductions are complete and correct, given the claims they require. The nonsoficity of
Sp(2g,Z)-actions, and both consequences, remain conditional on Thom's preprint arXiv:2612.24298, which is not refereed. I did
not referee that preprint.

Reviewed in full:
- op-sp2g-z-section-action-free-mixing-nonsofic, and its proof
- op-simple-lattice-nonsofic-action-from-sp2g
- op-mixing-nonsofic-action-from-sp2g

Reviewed for the new text only:
- simple-group-lattice-admits-nonsofic-action
- mixing-free-nonsofic-action-of-sofic-group
- op-finite-extension-sofic-iff-section-action-sofic
- rokhlin-maximality-ascends-finite-normal-extensions

## 1. The source, arXiv:2612.24298v1 (15 December 2026)

Read: all 12 pages, for the quoted statements, the ranges and visible gaps.

- Exact text of the Remark after Corollary C: "For g >= 5 and every m >= 3, the quotient E_g/mZ is also non-sofic. Indeed,
  the argument in Section 5.2 detects the image of a generator of 2Z, which survives in each of these quotients."
- E_g is the inverse image of Sp(2g,Z) in the universal covering group of Sp(2g,R), and Z is the infinite cyclic kernel of
  the projection onto Sp(2g,Z). So Z is the C of the reviewed claim, and E_g/mZ is its W. Ranges, group and subgroup match.
  Item 2 of thom-deligne-extensions-nonsofic-in-genus-at-least-5 states the same thing.
- m = 2: the end of Section 5.2 says that E_g/2Z is residually finite. Quoted correctly.

Places where the range could have failed:
- m >= 3 is used once: z^2 must be nontrivial in E_g/mZ, which holds exactly when m does not divide 2. This contradicts
  Deligne's theorem that every finite quotient of E_g kills 2Z.
- g >= 5 is used for the isotropic summand of rank five in Section 3, and for the Levi factors Sp(2h), h = g - rank W >= 2
  for rank W <= 3. The latter gives property (T) of E_h and the isomorphism of fundamental groups U(h) -> U(g).
- From Sp(2g,Z) to L = E_g/mZ: pointwise stabilizers are replaced by their full inverse images, and property (T) is argued
  for these uniformly in m. The auxiliary SL(5,Z) lifts because a homomorphism Z/2 -> Z is zero, and it injects in L because
  it injects in Sp(2g,Z). Finite presentation, and generation by lifted root elements, are argued for L itself.
- Lemma 4.1 needs rank >= 3 in type C.
I found no place where the proof visibly fails to cover g >= 5, m >= 3.

## 2. Paunescu, arXiv:1002.0605v5, Definition 1.4

An action is sofic if L^infty(X) x G embeds in an ultraproduct of matrix algebras with L^infty(X) in the ultraproduct of
the diagonals and G in the ultraproduct of the permutation matrices. This is what the proof says.

- "Trace-preserving" is not in the definition, but the paper uses "embeds" that way (proofs of 3.3 and 3.5). For Omega/N it is
  automatic: the action is free and ergodic and Q is infinite, so the crossed product is a II_1 factor. The proof says this.
- Trace formula, order and inverses. With u_q f u_q^(-1) = f(q^(-1) .), u_q^(-1) 1_(P=c) u_q is the indicator of
  {y : P(qy) = c}. With P_sigma e_v = e_(sigma v), P_sigma P_tau = P_(sigma tau), and P_sigma^(-1) 1_A P_sigma is the
  indicator of {v : sigma(v) in A}. So the trace of the product over q in F is the proportion of v with p(sigma(q)v) = c_q
  for all q. This is the law used in op-finite-extension-sofic-iff-section-action-sofic, in the same order.
- Multiplicativity in the 2-norm says that sigma(q)sigma(q')v = sigma(qq')v for most v. Tr(u_q) = 0 for q != 1 says that
  sigma(q) moves most v. There are finitely many conditions for given F, P, epsilon, so one index serves for all.
The implication shown (Paunescu sofic => sofic by finite models), for every free action, is the one needed.

## 3. Freeness and mixing

- s_(w.x)(pi(w)q) = w s_x(q) holds with (w.x)(v) = x(w^(-1)v), so x -> s_x is equivariant.
- The cosets are disjoint and finite, so the s_x(q) are independent, and uniform by exchangeability. Ties are null.
- [0,1]^W is mixing because W is infinite, and mixing passes to factors.
- From W to Q: A' and B' are N-invariant and N is normal, so the inverse image of q_i A is w_i A'. If w_i returned to a
  finite set K infinitely often, q_i would return to pi(K). So mixing passes to Q.
- Freeness is Step 0 of the proof of the required equivalence. It needs |N| >= 2 and Q infinite. Both hold.

## 4. Hypotheses, and coverage of the statement

W is countably infinite, N is central of order m >= 3, and Q is residually finite, hence sofic. I went through all steps of
op-finite-extension-sofic-iff-section-action-sofic-proof and found no error. The direction (c) => (a) gives nonsoficity;
(a) => (b) is used only for the remark on m = 2.

Every sentence of the statement is proved, including "More generally" ((c) => (a), in both senses of soficity) and "In
particular" (item 2 of the equivalence, contrapositive). "Trust", "What it would mean", "Related" and "What does not follow"
are accurate. The class-norm claim named under "Related" is a correct contrapositive of
finite-actions-with-vanishing-class-norm-make-extension-sofic, whose proof I read only in outline.

## 5. The two consequence routes

- simple-group-lattice-admits-nonsofic-action, first case: Sp(2g,R) is connected, noncompact, simple and linear, Sp(2g,Z) is a
  lattice in it, and the action with m = 3 is p.m.p. and not sofic in the sense of Definition 1.4. Target proved.
- mixing-free-nonsofic-action-of-sofic-group: the group is countable and sofic, and the action is essentially free, mixing and
  not sofic in the same sense. Target proved.
- No circularity: the required claims use neither target.

## 6. The new text in the four older claims

- Both targets are now marked as answered only if the preprint is right. That is accurate.
- "Every lattice in Sp(2g,R), g >= 5": right, under the same condition. The first half is consequence 1 of
  paunescu-class-is-measure-equivalence-invariant. I read its proof and found no error, taking the quoted results of Cordeiro
  as given. The second half is the Dichotomy of howe-moore-lattice-nonsofic-action-transfers-to-mixing, with the Howe-Moore
  property of Sp(2g,R). Both claims are marked unreviewed, as the text says.
- op-finite-extension-sofic-iff-section-action-sofic, "Open questions it bears on": every sentence is true, and conditional on
  Thom where it must be.
- rokhlin-maximality-ascends-finite-normal-extensions, "Cases (i) and (ii) stay inside the sofic world": true. The test pair is
  labelled conditional.

## 7. Problems found and repaired

All three were in the commentary of simple-group-lattice-admits-nonsofic-action. None touched the theorem, its proof or the
two new routes.

- **P1.** The new text said "Nothing follows for lattices in other groups". False: Sp(10,Z) <= SL_d(Z) for d >= 10, and
  nonsofic actions pass to overgroups by co-induction (sofic-action-class-closed-under-commensurability). So, under the same
  condition, every lattice in SL_d(R), d >= 10, has a nonsofic action. Repaired: "Nothing is claimed here for lattices in
  other groups, and SL_3(R) stays open".
- **P2.** The older text said that every such lattice is linear and sofic, while the statement allowed nonlinear H. False: for
  g >= 2 and m >= 3 the lattice E_g/mZ in the m-fold cover of Sp(2g,R) is not residually finite, by Deligne. Repaired: H is
  now required to be linear in the first case.
  - A connected linear simple real Lie group has finite centre: the centre acts by scalars on each irreducible summand of a
    faithful representation, and the group is perfect, so these scalars are roots of unity of bounded order.
  - Step 3 of mixing-nonsofic-action-from-simple-lattice-nonsofic-action now holds, and that route proves its target.
  - The routes through SL_3(R) and Sp(2g,R) prove the narrower claim.
- **P3.** The correction written for P2 omitted "g >= 2", and so did my own first description of P2. For g = 1 the group
  E_1/mZ is residually finite. Repaired: the range is now stated.

The wording slips I listed in earlier rounds have been corrected. Two optional ones remain in
simple-group-lattice-admits-nonsofic-action: E_g and Z are not defined there, and its distinct_from entry for
sl3z-admits-nonsofic-action still says "any Howe-Moore group of the Lie or algebraic families".

## 8. Outside the reviewed files

mixing-nonsofic-action-from-sl3z-nonsofic-action ends by saying that its argument works for any finitely generated lattice of
a group in howe-moore-property-for-simple-lie-and-p-adic-groups. This is false for the reason in P2: that claim allows
nonlinear groups. The route itself, for SL_3(Z), is not affected.

## 9. Not checked

- The truth of the preprint, and the results it cites: Deligne; Kun; Kun-Thom; Alekseev-Thom; Becker-Chapman;
  Burton-Juschenko; Lavrenov; van der Kallen; Cornulier; bounded elementary generation; Stuck-Zimmer. The preprint says that
  ChatGPT was used in developing the proof.
- The results of Cordeiro, and the artifacts behind the Howe-Moore transfer and the class-norm claim.
- The older Attempts in the four older claims, and the statement there that every nonsofic action recorded before 2026-12-15
  comes from Kun-Thom Theorem C.
- Whether other routes lead into the narrowed claim. The prover reports a search of main that found only the one through
  SL_3(R). I did not repeat it.
- Standard facts taken as known: Borel-Harish-Chandra, Malcev, mixing of Bernoulli shifts, residual finiteness of Sp(2g,Z).
- Novelty or priority. The files claim none.

## 10. Weakest point

The nonsoficity of E_g/mZ. It is one Remark in an unrefereed preprint, proved by saying that the construction of its Section 3
carries over to the lifted root subgroups. If that fails, item 2, the "More generally" paragraph and both consequences are open
again. Item 1 is not affected.

## 11. Checksums (SHA-256) of the files this verdict covers

    f19af4574ec2f892cc930cbff9ad7a28f2825910d0b63a705c2ad6c747482d90  mixing-free-nonsofic-action-of-sofic-group.md
    d9bb8b6372bae8cb7f85b8ecfafd159952e3751daebe5e03d40f0de12df66ceb  op-finite-extension-sofic-iff-section-action-sofic.md
    4899b9703de7e21d603fb347748e7f178f8caaf01f200ff926f211767436c59b  op-mixing-nonsofic-action-from-sp2g.md
    16119457d6dc0246196f95a02beae9f0363dbd9ef03ee061255c8c20cf76582f  op-simple-lattice-nonsofic-action-from-sp2g.md
    dffad8a4730dc5c0cac1ba03191d53a34009e8e3cbb48c8c4fe1ffaf967bc98a  op-sp2g-z-section-action-free-mixing-nonsofic-proof.md
    41076cfe8ee6d55f2ea9119c960fe6ac569d562ce18123831d94a8543943fad5  op-sp2g-z-section-action-free-mixing-nonsofic.md
    9ef1b1aa431185983ca1b1a149a85bf472aec9d860cd0cbf291d003841ec99b2  rokhlin-maximality-ascends-finite-normal-extensions.md
    2b668f9bb6c941fcd8f54421a710493599ed53df947125f1893cfc8b87739bd2  simple-group-lattice-admits-nonsofic-action.md
