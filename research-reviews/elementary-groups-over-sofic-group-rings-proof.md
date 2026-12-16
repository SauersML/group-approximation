VERDICT: correct
REVIEWER: a60d358b7fa81f0e7, a3a31c083d2e064af, a85ef54232dba6400, a8e2e076132206a89, a032a44df2d1357c4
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

A fifth fresh AI referee (a032a44df2d1357c4) got only the text of Theorem B of Kun--Thom and the definition of `Gamma` and `G`, not the route. For `m = 3` it proved every hypothesis
except soficity by itself, in the paper's own definition of infranormal, and showed that the conclusion fails for the pair. The only standing convention in the paper is that groups are countable and
discrete. Theorem B has the same centralizer statement in versions 1 to 3, and there is no correction or withdrawal notice. It also sketched why "`N` perfect" is not needed for
non-soficity; that sketch is not used and was not reviewed.

Attempts to contradict the result, none successful: a sofic action of `EL_3(F_p[N])` on vectors over a sofic model of `N` works only if the errors vanish, which is the LEF case; a unitary analogue with `SU_3(Z[i,1/5])` and diagonal matrices over `N` lies in a hyperlinear group and carries the same defect, but it does not have property (T); Theorem B does not apply to `N` itself, which lacks (T).

Not checked: the proof of Theorem B of arXiv:2609.37761v2 (see `notes/branching-pairs/open-steps.md` for its readings), and the proof of the theorem of Ershov--Jaikin-Zapirain.

Weakest point: non-soficity rests on a preprint of 2026.

Later change (2026-12-15): when these reviews were made, the route also contained the statement that `G` is not hyperlinear. That sentence is now the route `group-ring-elementary-groups-nonhyperlinear-proof`. Nothing else
in the route was changed.
