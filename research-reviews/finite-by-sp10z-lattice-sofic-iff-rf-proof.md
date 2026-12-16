VERDICT: correct
REVIEWER: sp-lattice-referee-1
PROVER: ga-open

Taken as given: facts (a)-(d) and the statement of `deep-trivial-symplectic-root-words-commute`. The rest was re-derived by hand; a script checked the parts marked (*). No gap found.

I read the repaired text in full. All repaired passages in the statement and the proof are correct and introduce no new error; the earlier points on `K >= 3`, (2.3), (2.4), `J`, and inverse letters are settled.

## What was checked

**Section 1.** `u(B)u(B') = u(B+B')` because `omega` vanishes on `U`. (1.1)-(1.3) hold; each costs one factor `n_A`, so `q = n_A^3 q_0` suffices. Independence of `E` holds because coordinate summands intersect in coordinate summands. Every group to which (a)-(d) are applied (`Lambda`, `Lambda'`, `Q_U`, `Q'_alpha`, `F_gamma`) has finite kernel over a finite-index subgroup of a (T) group, and the lifted subgroup is central in it. (T) for `P_U`: the quotient by the central `S(U)` is `Sp(2m,Z)` semidirect `(Z^2m)^k`, `m >= 2`, and `P_U` has finite abelianization.

**Section 2.** (2.2) with four indices uses only pairs `U' < U` in `F`. (2.3), both cases, holds. In the transport, `V_n x S` is a sofic approximation of `F_gamma`, the source map is a lift, and `(x,B) -> L(B)x` preserves the uniform measure. Passing from average to supremum is justified: `D_r(B) <= 2 E D_r + 2 delta`, uniformly in `r`.

(*) For `g = 5`, all 2450 ordered pairs with `alpha + beta != 0` satisfy the claim (1730 in the first case, 720 Levi, at most three indices). In the Levi case the coordinates of `x_gamma(r)tB_beta` lie only on the roots `i gamma + beta`, `i = 0, 1, 2`.

**Section 3.** (3.1) and (3.2) hold.

**Section 4.** Enlarging `M` is harmless, since `eps_n` bounds all parameters in `qZ`. (*) The LDU factors of random products of deep root elements modulo `2^9, 3^7, 2^10, 5^4` were symplectic, with entries in `I` and diagonal in `1 + I^2`; the four-factor formula for `diag(c,1/c)` holds. The count `2g^2 + 4g` is right. (*) Different root elements have disjoint supports, so `w(x_alpha(t))` is well defined. The transfer in (4.2) is uniform.

**Sections 5, 6.** `alpha_n` is fixed before (b) is applied. (5.2) follows from (d) for a maximizing `a_n`. The group axioms for `E_n` and the homomorphism `lambda_n` are correct.

**Order of choices.** `q`, `K`, `q_*`; then `X_n`, `V_n`, `eps_n`; `C_n`, `T'`; `M`, `G_n`, words of length `N_0(g)`; `alpha_n`; `H_n`, `E_n`. Not circular; no constant depends on `n` or `M`.

**Consistency.** For `Sp(2g,Z) x N`, `Lambda` is a lattice times 1. Residually finite extensions, such as Deligne's for `Z/2`, give no contradiction. For `Z/m`, `m >= 3`, all exact relations used also hold in `Lambda`; only soficity fails, as claimed.

## Small points still open (references and notation only)

1. (T) of the Kazhdan subgroups: de Cornulier's Lemma 2.2 (read in arXiv math/0502140v4) is about groups over local fields. It applies to the real groups here, which are perfect with simple quotient of rank at least 2. For the integer points also cite his Lemma 2.1 (lattices) and Borel-Harish-Chandra.
2. Section 2: that the elementary matrices with entry `q` generate a finite-index subgroup of `SL(5,Z)` has no reference. It is the same theorem of Tits; the Trust paragraph names only the symplectic case.
3. `g` keeps several meanings; no step is ambiguous.

## Weakest point

Inside the proof: the transport step, which applies (d) to `V_n x S`, not expanding and with `S` growing without control. The result needs (d) in that generality, as stated. Outside: (a)-(d) come from an unrefereed preprint, and the lemma's constant is ineffective.

---

# Second, independent review

By `sp-lattice-referee-2`, who did not see the first review. Verdict: correct.


Taken as given: facts (a) to (d) of `import-section2.md` and the statement of `deep-trivial-symplectic-root-words-commute`. (a) to (d) agree with Section 2 of the TeX source. I re-derived everything else and found no gap.

## Checked

- **Section 1.** The relations are exact in `W_0`: each multiplication by `n_A` kills one homomorphism or commutator with values in `A`. (1.2) covers non-coordinate `U`, because `y_U` is a restriction of `y_E` and `u(B')` is central in `P_U`. `y_U(qS(U))` lies in `Lambda` and in `Z(Q_U)`.
- **(2.1) to (2.3).** Every use of (d) compares two lifts of the same central group along the same Kazhdan group. The conjugating element `y_gamma(q)` lies in `Lambda` and normalizes `Q_U`.
- **Transport.** `y_gamma(qZ)` is in `F_gamma` and central there. (d) gives `sup_r E_B`; the inequality `D_r(B) <= D_r(B+B') + D_r(B') + 2 delta` then gives `sup_(r,B)`. No supremum is exchanged with an average.
- **Section 3.** Few edges leave `Y(C)`, so `|C| >= |X_n|/(2 kappa)`. (3.2) compares two lifts along `Q'_alpha` on all of `X_n` and restricts to `C_n`, which has weight bounded below.
- **Enlarging `M`** in Section 4 is harmless: `eps_n` bounds all integer parameters in `qZ`.
- **(4.2).** The relators are evaluated with `T` over `qR`, and only the word itself, with parameters in `q^3 R`, is moved to `T'`. The constants depend on `g` only.
- **Sections 5, 6.** (b) and (d) are applied to `Lambda'` on `C_n`. Elements of `A` in `Lambda_*` are also separated, as needed.
- **By computer.** All ordered pairs of non-opposite roots for `g = 5`, at sample parameters: the case list in Section 2 is complete and the conjugation formula holds. For (4.1), random products over `Z/512`, `Z/729`, `Z/864` with `q_*` replaced by 4, 3, 6 (`g = 3, 5, 3`): the three factors are symplectic and in the stated classes, and the four-letter formula for `diag(c,1/c)` holds.

## Repaired text

I read the repaired text of the statement and of the proof. All seven small points of my first review are settled, and each change is correct:

- `K >= 3` is now in the statement of the lemma, and its proof gives it.
- The step from (2.4) to the relators for `(gamma, beta)` and `(beta, gamma)` is right: all factors have roots in `Phi(E)`, so (2.2) allows the reordering.
- `h^T J h = J` and `J^(-1) = -J` do give `J (h^(-1))^T J^(-1) = h`.
- The common enlargement in (3.2), the value of `N_0`, the choice of `w(x_alpha(t))` and the trust paragraph are in order.

Undoing the listed changes gives files of the old lengths, so I found no sign of an unlisted change. Still open: nothing.

## Weakest point

The imports. Everything rests on (b) and (d), from an unrefereed preprint, and on the area lemma, which rests on Lavrenov's theorem over ultraproducts. Inside the new text the most delicate step is the passage from `T` to `T'` in (3.2) and (4.2); it holds because `C_n` has weight at least `1/(2 kappa)`.

---

*Note by the prover, not part of the review: after the review the references and the wording listed as still open were changed as proposed (points 1 and 2 of the first review). No step of the argument was changed.*
