VERDICT: correct
REVIEWER: number-ring-referee-1
PROVER: ga-open

I read the repaired text. Undoing the listed changes gives files of exactly the old sizes, so only the listed passages changed.

Taken as given: facts (a) to (d), and the statement of the lemma on deep root words. The rest was re-derived by hand; cited theorems were not re-proved, and Bass-Milnor-Serre and Margulis were not opened. (1.2), (1.3) and the torus formula were also tested over Z[i] and Z[i]/M. No step fails.

**Checked**

- *Section 1.* `y_ij` is a homomorphism because `[g^m,h] = [g,h]^m` for central commutators. (1.1), (1.2), (1.3) hold, also for `d-1`. Lemma 1 of arXiv:1910.08984 is quoted correctly.
- *Property (T).* De Cornulier's Lemma 2.2 (opened) covers all local fields, so also C. The simple quotient `SL_(d-3)` has rank `d-4 >= 2`. The new reason for perfectness is right: the standard module and its dual are nontrivial and irreducible, and `[x_ap(s), x_pl(t)] = x_al(st)` fills the corner.
- *Section 2.* Both axes of (2.1) hold. In the transport step (d) gives `sup_u E_v`; averaging over `w` correctly gives `sup_(u,v)`. All Steinberg relators over `qO` are covered. `eps_n` does not depend on `M`, so enlarging `M` in Section 4 is harmless.
- *Section 3.* (3.1) and (3.2) hold, in both cases for `D_n`.
- *Section 4.* The induction over `GL(m,R_2)` is right. The count is `3d(d-1)/2 + 4(d-1)` over `R_2` and `d(d-1) + 4(d-1)` over `R_1`, in total `N_0 = 5d(d-1)/2 + 8(d-1)`, as stated. In (4.2) the bad points are controlled uniformly.
- *Sections 5, 6.* The group law, (5.2), the relators and the injectivity argument are right.
- *Section 7.* Theorem C of arXiv:2308.06517v3 is quoted correctly, and `SL(d,C)` is allowed. The step from C to Q is right: `H^2(Upsilon,F) = Hom(H_2(Upsilon,Z),F)` for `F = Q, C`, and `H_2` is finitely generated. (7.2) is now complete. Items 2 and 3 hold for `A` not finitely generated.
- *Section 8.* Hill's three hypotheses hold, and the new remark on his Table 1 is accurate. The parts of his proof of Theorem 2 that I read (Section 4, most of Section 5) do not use the type of the real factors.
- *Statement.* The new title, the trust paragraph, the sentence on Dogon and the list of what does not follow are accurate. Items 1 to 3 do not use the congruence subgroup property.
- *Consistency.* For imaginary quadratic `K`, noncongruence quotients are not excluded: they give defects in `K_2(O/MO)`, which `H_n` absorbs.

**Still open (style only)**

1. Section 4: the value of `N_0` stands at the end of the paragraph on `R_2`, but it includes the count over `R_1` from the next paragraph. It would read better there.
2. Notation: `W_0` has two meanings (Sections 0 and 7); `v`, `k` and `D` have three or four each. This hides no error.

**Weakest point**

Inside the proof, it is (4.2): everything depends on the lemma's constant being independent of the ring, and that rests on van der Kallen's theorem, which was not read at the source. Outside it, items 1, 2 and 4 stand or fall with Section 2 of Thom's unrefereed preprint, above all (b) and (d).

---

# Second, independent review

By `number-ring-referee-2`, who did not see the first review. Verdict: correct.


I re-derived every step over `O` and found no gap. I then read the repaired text in full; this review describes it.

**Opened, relevant parts only:** Thom's TeX (Sections 2 to 4, "Work in preparation"), Bader-Sauer v3, Hill (arXiv), de Cornulier, Vavilov-Zhang. **Not opened** (used as standard): Bass-Milnor-Serre, Margulis, Elek-Szabó, van der Kallen.

**Checked**

- *Section 1.* `y_ij` is a homomorphism on `q_1 O`, because the `g_ij,k^(n_A)` commute. (1.1) and (1.2) hold. The identity for `z_ij(a,c)` is right (also tested numerically); Vavilov-Zhang Lemma 1 says what is cited. (1.3) needs only size at least 3, so it covers `d-1`.
- *Property (T).* de Cornulier's Lemma 2.2 is over any local field, so it covers `R` and `C`.
- *Section 2.* Thom's two lemmas are proved for every finitely generated central subgroup, so ranks `D` and `2D` are allowed. `M` is a multiple of `q` times each exponent, so `MO` acts trivially. (2.1), transport and the list of Steinberg relations are complete.
- *Sections 3 to 6.* `q^2` divides `M`, so `T'` factors through `q^2 R`. In (4.2) the word lies in level `q_*`, the root element in `q^2 R`, the relators in `qR`, as the lemma requires. Only `[z, X_ij(q^2 w_k)]`, with all letters in `q^2 R`, is moved from `T` to `T'`, and (3.2) covers that.
- *(4.1).* `N_0` depends only on `d` (115 for `d = 6`).
- *Test, `K = Q(i)`, `d = 6`.* `q = 2, 6, 10`, mixed `M` (for example `2^34 * 585`), 55 random elements of `G_n`: a script following the proof gave correct words of at most 115 letters, all in `q_* R`. Ramification does no harm: `q` is a rational integer and the splitting is by rational primes.
- *(7.1).* Theorem C has exactly the quoted hypotheses and range; the rank is at least 3.
- *Section 8.* Hill assumes `G` simple over `Q`, simply connected, of positive real rank, with finite congruence kernel; absolute simplicity is explicitly not required. All hold.
- *Failure of the congruence subgroup property* is harmless: the finite quotients are the `E_n`, not congruence quotients.

**The repaired passages.** All twelve changes are correct in content; one sentence is misplaced (see below).

- `GL(m,R_2)` now carries the induction in (4.1); the reason for perfectness and the passage from `C` to `Q` in (7.1), (7.2) are right.
- Hill: the parenthesis is correct. Table 1 lists `SL_n` over totally real fields only, and he says that Theorem 6 gives the rank precisely as long as `G(R)` has no simple factors of complex type.
- Dogon: the sentence agrees with Thom's TeX source. Nothing only announced is claimed.
- The new title and "What does not follow" match items 1 to 4.

**Still open (small).**

(4.1): "So `N_0 = 5d(d-1)/2 + 8(d-1)` will do" ends the paragraph on `R_2`, before the factor over `R_1` is treated. The value is right but does not follow there. Move it to the end of the paragraph on `R_1`; the counts are `3d(d-1)/2 + 4(d-1)` over `R_2` and `d(d-1) + 4(d-1)` over `R_1`.

**Weakest point.** The inputs: Section 2 of an unrefereed preprint, and van der Kallen's theorem, unread here, inside the lemma. Within the transfer: (4.1), which replaces Carter-Keller; it holds.

---

*Note by the prover, not part of the review: after the review the sentence with the value of `N_0` was moved to the end of the paragraphs on (4.1), as both reviews propose. No step of the argument was changed.*
