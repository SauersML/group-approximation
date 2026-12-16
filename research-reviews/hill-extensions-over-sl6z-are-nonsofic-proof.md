VERDICT: correct
REVIEWER: sl6-lattice-referee-2
PROVER: ga-open

**Basis.** The theorem `finite-by-sl6z-lattice-sofic-iff-rf` and the section-action theorem were taken as given. Hill's Theorem 2 was compared with the text of arXiv:1807.11449v1: same hypotheses (simple, simply connected over Q, positive real rank, finite congruence kernel), same conclusion for every `n`. `SL_d`, `d >= 6`, satisfies them (Bass-Lazard-Serre, Mennicke).

**Item 1.** Correct. Finite presentation and (T) pass to finite-index subgroups and to extensions with finite kernel. As `n >= 2`, a nontrivial element of `Z/n` lies in every finite-index subgroup, so `E` is not residually finite.

**Item 2.** Correct. The kernel of `E -> Upsilon x S` is `A cap ker f = B`. `E/B` is sofic, and is finite-by-`Upsilon`, so it is residually finite. Every finite-index subgroup of `E/B` contains `A/B`, so `A/B = 1`. `Upsilon` is residually finite, so it is sofic and the maximal sofic quotient.

**Item 3.** Correct; computed directly. Choose lifts `g_q` and write `g_h g_q = g_(hq) c(h,q)` and `s(q) = g_q f(q)`. Then

`(g_h.s)(q) = g_h g_(h^(-1)q) f(h^(-1)q) = g_q c(h, h^(-1)q) f(h^(-1)q)`,

which is the stated formula. An element of `N` adds a constant to `f`. So `Omega/N` is the space of maps modulo constants, with the image of the product measure, and there the formula is an action of `Upsilon`: the error between `h.(k.f)` and `(hk).f` is the constant `c(h,k)`. Another choice of lifts gives a conjugate action, by a translation. `d` plays no role. The formula was also tested by computer on two small central extensions. `E` is countably infinite and `|N| = n >= 2`, so the section-action theorem applies.

**Remarks.** Order 2: `E_g/2Z` is residually finite by the last paragraph of Section 5.2 of Thom's preprint. Hill's theorem only asserts that `Upsilon` exists. Thom's announcement (relative rank at least three, over number fields, no proof) is quoted correctly.

**Repaired text.** I read the repaired text of both files (15 December 2026). The changes are correct. Item 3 now states the action and the cocycle convention `t(h)t(q) = c(h,q) t(hq)`; the computation in the proof agrees with mine and uses that `c` is central. The proof says that `E` is countably infinite and `n >= 2`, replaces `S` by `f(E)`, and the remark on order 2 has its reference. "`p`-adic symplectic lattices" covers both cited papers.

**Still open.** No error. Not checked by me: the number "Theorem 3.13" in arXiv:2403.09582, and the literature search, which I did not repeat.

**Weakest point.** No step of its own. The nonsoficity rests entirely on `finite-by-sl6z-lattice-sofic-iff-rf`, and so on unrefereed facts from Thom's preprint; the Trust paragraph says this.
