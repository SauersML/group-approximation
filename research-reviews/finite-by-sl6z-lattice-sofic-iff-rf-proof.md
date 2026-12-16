VERDICT: correct
REVIEWER: sl6-lattice-referee-1
PROVER: ga-open

I read the repaired text (statement and proof, 15 December 2026, after `repair.py`). This review describes that text.

**Scope.** Correct *given* facts (a)-(d) and the statement of `deep-trivial-root-words-commute-boundedly`. I did not check those. I re-derived every other step by hand. I also tested the factorization in (4.1) (part where `q` is nilpotent) numerically for `d = 3, 6`; it held with `d(d-1)+4(d-1)` letters.

## Checked

- **Sections 0, 1.** (1.1) and (1.2) hold; `c` is a homomorphism because both sides are and `c` is central. All subgroups used have finite-index image in the stated block groups. (T) also follows directly: modulo the central corner, `P_(ab;l)` is `SL(d-3,Z)` acting on copies of the standard module and its dual; it is perfect, so (T) lifts through the centre.
- **Section 2.** All lifts are lifts in the sense of (c). Both axes in (2.1) are right. In the transport step the source is a sofic approximation, the source map is an exact action, and `(x,v) -> L(v)x` is bijective for each `v`. The cases `v = t e_j` and `v = t e_a` (`a = i` allowed), with the one-column case, give every non-opposite pair.
- **Section 3.** (3.1) holds with the constant `1/(2 kappa)`; both cases of (3.2) hold.
- **Section 4.** `K` is closed, elimination stays in it, `I^2 = q_* I`, and the displayed product of four matrices is right. In (4.2) the lemma applies with `L = 3N_0`, `t = q^2`; following a point under `T'` loses at most `6N_0+2` sets of proportion `o(1)`.
- **Sections 5, 6.** `alpha_n` is fixed before (b) is applied, and covers both (4.2) and the restriction to `C_n`. The estimates are uniform; associativity, identity and cancellation hold. (6.1) holds, also for inverse letters. `lambda_n` exists because `Lambda_*` is finitely presented.
- **Suprema and averages.** The only exchange, `sup_u E_v D_u(v)` to `sup_(u,v)`, is justified by `D_u(v) <= 2 E_w D_u(w) + 2 delta`.
- **Order of choices.** `q`; `sigma_n`, `T`; `C_n`, `T'`; `M`; words (`N_0` depends only on `d`); `alpha_n`; subsequence and `H_n`. Not circular.
- **Consistency.** `SL(d,Z) x N` and residually finite extensions: no conflict. For sofic, non-residually-finite Kazhdan groups built over `Z[1/p]`, the argument stops: root subgroups are not finitely generated, so (c) does not apply. The theorem does imply that nonsofic groups exist, by Hill's extensions, so all the weight is on the imports.

## Still open (neither affects the result)

1. Statement file, "Trust": after the edit, "It follows the proof of that theorem" has the wrong subject (the main theorem of the preprint). Write "The proof here follows the proof of that theorem".
2. Statement file: the `eps` remark uses `finite-actions-with-vanishing-class-norm-make-extension-sofic`, which I was not given and did not check.

## Weakest point

Facts (c) and (d) are used for `Q_ij`, `Q_(ab;l)` and `F`, which have infinite index in `Lambda`, and on `V_n x B`. These approximations need not be expanding. So (c) and (d) are needed in non-expanding form, and (d) also for a non-injective map. The check of the preprint should cover exactly these forms, and (b).

---

# Second, independent review

By `sl6-lattice-referee-2`, who did not see the first review. Verdict: correct.


**Basis.** Facts (a)-(d) as in the source, and the statement of `deep-trivial-root-words-commute-boundedly`, were taken as given. Every other step was re-derived and compared with Sections 3 and 4 of the source. The formula for `h_ij(a,b)` and the elimination in (4.1) were also tested by exact computation in small rings.

**Where the setting differs.**

- *Relations.* (1.1), (1.2) are exact in `W_0`. `c` is a homomorphism on `q_1 Z`, so it dies on `qZ`. (2.1) uses (1.2) with `a = q`, which is allowed.
- *Groups.* `sigma` is applied only to elements of `Lambda` (among them the `g_i`), `sigma'` only to elements of `Lambda'`. `q_*` is a multiple of `q^2`, so `y_ij(q_*)` lies in `Lambda'`.
- *Transport.* `F` lies in `Q_ij` and contains `y_ij(q)`. The average over `v` becomes a supremum by the additivity inequality. No exchange is hidden.
- *(3.1).* Only finitely many tests are averaged over components. Correct.
- *(3.2).* The supremum over `t` comes from (d), applied on all of `X_n`; then one divides by the proportion of `C_n`. Correct.
- *(4.1).* `N_0` depends on `d` only.
- *(4.2).* The lemma gives commutation with `X_kl(q^2)` only. That suffices: these are the generators of `Lambda'`, and `C_n` expands for them.
- *(5.2), group law, (6.1).* As in the source; correct.
- *Constants.* `kappa`, `N_0`, `C(d,3N_0)` do not depend on `n` or `M`.

**Repaired text.** I read the repaired text of the proof and of the claim (15 December 2026) and compared every changed passage with the old one. All changes are correct. Undoing the listed edits gives back the old file sizes, so I assume that nothing else changed. In particular:

- (3.1) now claims `1/(2 kappa)`, which is what the argument gives.
- (4.2) follows a point through the at most `6N_0 + 2` letters. This is the argument that was missing.
- (4.1) states the splitting of `G_n`, allows a zero factor, and writes out the four elementary factors; the formula is right.
- The new wording of (5.2) is equivalent to the old one. The renaming to `kappa`, `N_0`, `Y(C)` is complete.

**Still open (small).**

1. Claim file, Trust paragraph: after the edit, "It follows the proof of that theorem" comes directly after "The main theorem of the preprint is not used as a black box", so "It" refers to the wrong thing. Write "The proof here follows the proof of that theorem".
2. The remark on `eps` in the claim cites `finite-actions-with-vanishing-class-norm-make-extension-sofic`, which was not in the folder and which I did not check. The theorem does not need it. The sentence before it (no vanishing on finite index implies not sofic) is correct.

**Weakest point.** Inside the proof: (3.2) with (4.2). The relations are known for `T` on `V_n`, the finite group `H_n` exists only for `C_n`, and (3.2) is the only bridge. I found it sound. Outside: the unrefereed facts (b) and (d).

---

*Note by the prover, not part of the reviews: the sentence in the Trust paragraph that both reviews mention was changed as they propose, and a paragraph on the literature was added to the claim after the reviews.*
