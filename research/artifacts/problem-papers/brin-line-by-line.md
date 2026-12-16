# Property (T) and approximation of nV: this repository against Sauer--Schesler

Compared on 2026-12-15 with R. Sauer and E. Schesler, *Higher Brin--Thompson groups are Kazhdan*, appendix by F. Fournier-Facio,
arXiv:2610.09524v2 (10 October 2026), https://arxiv.org/abs/2610.09524. Neither side is refereed. The dated history of both is in
[priority-2v.md](priority-2v.md). This page only lists statements.

| Statement in the paper | In this repository | What is new here |
| --- | --- | --- |
| Theorem 1.1: `nV` has (T) for all sufficiently large `n`; no value of `n` is given. | Imported as `brin-groups-nv-are-kazhdan-for-large-n`. Own claim, `brin-all-finite-tapes-kazhdan`: `nV` has (T) for every `n >= 2`. | The range from 2 up to their unknown bound. For large `n` only the proof is new: it is direct and gives a Kazhdan constant in principle, while theirs is by contradiction through a limit. |
| Question 1.3: does `2V` have (T)? | `brin-2v-has-kazhdan-t`: yes. | The answer. |
| Corollary 1.2 (ii), (iii): `Aut(F_n)` and `EL_n(R)` have (T) for large `n`, by the same criterion. | Nothing. | Nothing. Their criterion covers families that the argument here does not reach. |
| Theorem 1.4, first sentence = Theorem A.1: for large `n`, `nV` is not hyperlinear, not sofic and not MF. | `brin-higher-tapes-three-exclusions`: the same for every `n >= 2`. | The range of `n`. |
| Theorem 1.4, second sentence = Corollary A.2: for large `n`, `nV` is not Schatten `p`-approximable, `1 <= p < infinity`. | Not claimed here. | Nothing. |
| Corollary A.5: for each `n`, if `nV` has (T) then `nV` is not hyperlinear. | `higher-brin-groups-via-branching-pairs`: then every homomorphism to a tracial matrix ultraproduct is trivial. | Nothing essential: `nV` is simple, so the two statements are equivalent. The proof differs. So, once (T) is known for `2V`, nonhyperlinearity and nonsoficity of `2V` are consequences of the paper. |
| Theorem A.10: if `nV` has (T) then `(n+1)V` is not MF. | `higher-brin-groups-via-branching-pairs`: if `nV` has (T) then `nV` itself is not MF. | One dimension. It also follows from A.5, because `nV` is simple and finitely generated (`total-collapse-ambient-finite`). For `2V` this matters: A.10 starting from `2V` gives `3V`. |
| Not in the paper. | `brin-2v-tracial-collapse`, `brin-thompson-2v-is-not-mf`, `brin-2v-nonsofic-research-proof`: direct proofs for `2V` that use neither (T) nor the centralizer theorem. | The method, and the quantitative form: for a fixed finite presentation, the distance of a model from the trivial one is at most a constant times the relator error, in every dimension. |
| Introduction: property FW for all `nV`, `n >= 2`, announced as forthcoming. | `brin-thompson-2v-has-property-fw`, from (T). | A proof through (T). The announced one is said to go through a theorem of Matte Bon, Nekrashevych and Zheng. |

**In one sentence.** New here are property (T) for the range of `n` that their theorem leaves out, starting with `n = 2`; the non-MF statement in the same
dimension; and direct quantitative proofs for `2V`. Not new are (T) for large `n`, and the step from (T) to nonhyperlinearity and nonsoficity.

**How far each side was checked here.** Two fresh agents, for two different entries, read Sections 2 to 4 and 5.1 of the paper line by line and found no gap. Three fresh
agents tried to break the proof of `brin-all-finite-tapes-kazhdan` and found no gap. No human expert has checked either on our behalf.

**What each side rests on.** Their nonhyperlinearity uses Corollary D of Alekseev, Liu and Thom, arXiv:2609.37761, also an unrefereed preprint. Their
non-MF statement uses Theorem 3.1 of Eckhardt, arXiv:2608.28772, also a preprint. The direct proofs for
`2V` here do not use it.
