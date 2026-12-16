VERDICT: correct
REVIEWER: ga-nonsofic-referees-12-13-14-15
PROVER: ga-nonsofic

Four fresh AI referees read the route on 2026-12-15, each asked to break it. The first three read a version for `m = 3` and `k_0 = Z` or `F_p`, at the same time and without seeing each other's reports, and found no gap. The fourth read the version for every `m >= 3` and every finite field and found two errors, both repaired:
- section 6 took `k_0[N]` as a subring of `K[N]`, which fails when `K` does not contain `F_q`; the regular representation of `F_q` over `F_p` repairs it;
- section 3 named the wrong subring for non-prime `q`.
The verdict is for the repaired version.

What was checked:
- every step by hand; Whitehead's identity, `[e_ij(r), e_jk(s)] = e_ik(rs)` and the defect also by exact computation over the integral group ring of a free group;
- that the compression semigroup of `Gamma` generates all of `G`, not a subgroup;
- the statements and hypotheses of Theorem B of Kun--Thom, arXiv:2608.06222, and Corollary D of Alekseev--Liu--Thom, arXiv:2609.37761v2, in the sources. One referee also read the proof of the first, with the results it uses from arXiv:2608.05362, arXiv:1606.04471 and arXiv:1901.03963, and the deduction of the second from Theorem B of the same paper; no gap and no hypothesis missing from the statement was found;
- Definition 4.1 and Proposition 2.6 of Arzhantseva--Paunescu, arXiv:1212.6780: the notion of linear sofic obtained is the published one.

Attempts to contradict the result, none successful: a sofic action of `EL_3(F_p[N])` on vectors over a sofic model of `N` works only if the errors vanish, which is the LEF case; a unitary analogue with `SU_3(Z[i,1/5])` and diagonal matrices over `N` lies in a hyperlinear group and carries the same defect, but it does not have property (T); Theorem B does not apply to `N` itself, which lacks (T).

Not checked: the proof of Theorem B of arXiv:2609.37761v2 (see `notes/branching-pairs/open-steps.md` for its readings), and the proof of the theorem of Ershov--Jaikin-Zapirain.

Weakest point: non-soficity rests on preprints of 2026.
