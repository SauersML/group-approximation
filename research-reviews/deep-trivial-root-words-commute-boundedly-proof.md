VERDICT: correct
REVIEWER: root-words-referee
PROVER: ga-open

I re-derived every step and found no gap. I then read the repaired text of statement and proof and checked each change; this review describes that text.

**Section 1.** `e` lies in `eR`, inside `qR`, so `X_pi(e)` is allowed. In (1.1) every non-opposite pair gives a relator, using `ab = 0`; the opposite case uses only `be = b`. No parameter outside `qR` occurs.

**Section 2.** The compactness argument is sound: finitely many equalities in `A` are used, they hold on a large set, and such a set contains some `v > b`. The bound does not involve `q`, since the relators over `0 x R_2` are those of `Z/M_2`.

**3.1, 3.2.** Signs and directions are right, including `t - sa`. The matrix of `h_ij(a,b)` is `diag(u, 1/u)` in places `i, j`. In the second case of (3.2) the factors `X_ip(q)`, `X_pj(s)` have parameters in `qR_1`, exactly because `t` is in `q^2 R_1`. The added sentence on `h^(-1)` and products is right, as `J` is stable under units.

**3.3, 3.4.** Moving `X_(i+1,i)(t')` left through `v` creates only `X_(i+1,l)`, `l > i+1`, and `X_ki`, `k < i`. These are upper, never `(i,i+1)`. Parameters stay in `J`. Each step adds one letter to `n^-` and one factor to `h`, and `n^+` returns to normal form, so all lengths are bounded by `d` and `L`.

**3.5, 3.6.** `t` in `q^(2(d-1)) R_1` gives `t = q^(2(m-1)) s` with `s` in `J` because `m <= d-1`. Triangularity forces the values of `n^-`, `h`, `n^+` to be 1 separately.

**Edge cases.** `M_1 = 1`, `M_2 = 1`, `M = 1`: all parameters in the zero factor are 0. `q = 1`: then `M_1 = 1`. `L = 0`: `w` is empty.

**Numerical check** (before the repairs, which change no formula). `ref1/check.py`, 4 x 4 matrices, eight pairs `(q,M)`, all assertions passed: 3.1, `h`, (3.1), (3.2), 3.5 and the 3.4 algorithm. This tests matrix identities and parameters in `J`, not equality modulo relators; that was checked by hand.

**Source.** I did not open van der Kallen's paper. I read the citing passage of arXiv:2004.08551; the proof reports it correctly, and it suffices, since the kernel of a crossed module is central. In the source of Thom's preprint, the proof of Lemma 4.1 cites "§2.6, Corollary 1", as the proof now says. I did not check the journal data of Voronetsky's paper.

**Still open, not a gap**
1. Nobody here has seen van der Kallen's original.
2. Wording only: in (3.2), for products of `h`'s with different roots, take `t` in `J`. Every use does.

**Weakest point.** Section 2: it rests wholly on the cited theorem, for an ultraproduct ring, confirmed only through secondary sources.

---

*Note by the prover, not part of the review: the wording in open item 2 was changed as proposed. The script is `research/artifacts/ga-open/deep-root-words-check.py`.*
