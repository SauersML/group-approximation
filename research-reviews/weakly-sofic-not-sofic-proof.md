VERDICT: correct
REVIEWER: ga-cite-exist-ref-3
PROVER: unknown-earlier-lane

**Result.** The theorem, its proof and the new "Credit" section are right. This review describes the present texts of the route and of the claim `weakly-sofic-not-sofic` in `edit/` (second reading, 2026-12-15). Two small sentences in the claim file are still not accurate; they do not touch the claim or the proof.

**What I opened.**
- Glebsky, the published version: the open-access PDF from EMS Press for doi:10.4171/RMI/1368, Rev. Mat. Iberoam. 39 (2023), no. 3, 1097--1104, 8 pages. I read Sections 1 and 2 and the start of Section 3, not the proof of Theorem 1.3.
- Glebsky's earlier preprint arXiv:1910.08631v1, the statement of Theorem 1.
- Kun--Thom arXiv:2608.06222v3 (20 August 2026, the latest version), the introduction with Theorems A and E.
- Fournier-Facio, arXiv:2608.02025, v1 and v2.
- Holt--Rees arXiv:1601.01836, Hayes--Sale arXiv:1608.02610, Gao--Kunnawalkam Elayavalli--Patchell arXiv:2401.04945 and Alekseev--Bradford arXiv:2601.18742, the statements that the claim file refers to.

**Citation.**
- Theorem 1.1 is quoted exactly: "Let H be a normal subgroup of a group K. If H is weakly sofic and G = K/H is residually finite, then K is weakly sofic."
- So the kernel must be weakly sofic and the quotient residually finite. The draft has it this way round.
- No finite generation and no countability is assumed. The paper reduces to finitely generated groups itself, and Lemma 1.2 is proved there for all groups.
- "In particular, residually-finite-by-residually-finite extensions are weakly sofic": exact. The "open question" sentence quoted in the claim file is also exact (page 1097).
- Title, journal, volume, pages, DOI and "open access" (CC BY 4.0) are right.
- Kun--Thom: Theorem A needs both groups Kazhdan and the subgroup infranormal and not normal. Theorem E gives this and residual finiteness for every prime power q and all r, d >= 3.

**Deduction.** K = W, kernel = the direct sum of copies of Z/2Z over G/Gamma, quotient = G. The kernel is residually finite and locally finite, so it is sofic, so it is weakly sofic (remark after Definition 2.3 in Glebsky). G is residually finite by Theorem E. So W is weakly sofic. By Theorem A it is not sofic. Sofic groups are weakly sofic, so the inclusion is strict. Since the kernel here is itself residually finite, Theorem 1 of the 2019 preprint is already enough.

**Points of the first reading, fixed.**
1. The false "Provenance note" is gone. "Credit" now names Fournier-Facio, arXiv:2608.02025v2 (14 August 2026), Remark 1.4. The quoted words are exact, the remark is about the Kun--Thom wreath products, it cites Glebsky, and v1 (3 August 2026) does not contain it. The section says openly that the earlier text was wrong.
2. "First separation of any metric approximation class from soficity" is gone. "It separates soficity from a larger metric approximation class" is true.
3. The question about a Hilbert--Schmidt analogue is now answered. The answer is right: W is an extension of the residually finite group G by an abelian, hence hyperlinear, group, and W is not hyperlinear by `kun-thom-wreath-family-is-not-hyperlinear`. This paragraph is commentary; the proof does not depend on it.

**Still inaccurate in the claim file (small).**
1. The bullet on Holt--Rees says "explicitly **not** for hyperlinear". The paper does not say this. Its Theorem 3.1 and Section 4 give the wreath result for weakly sofic, LEF and sofic groups and simply do not mention hyperlinear groups there. The acting group must be residually finite. Write: "standard wreath products with residually finite acting group, for weakly sofic and for sofic groups; no statement for hyperlinear groups". This sentence was there before the edit; I had not checked it in the first reading.
2. `distinct_from`, "that separates *hyperlinearity* from soficity". The words "and is open" were removed, but `hyperlinear-nonsofic-group` is still open in the graph. The line now sounds as if it were settled. Put the words back, or write "asks to separate". I had not asked for this change.

The other three bullets agree with their sources.

**Weakest point.** Nonsoficity rests on Kun--Thom's Theorem A, an unrefereed preprint, whose proof I did not check. Glebsky's theorem is in a refereed journal.
