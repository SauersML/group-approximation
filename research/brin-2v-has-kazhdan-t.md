---
rg: 2
id: brin-2v-has-kazhdan-t
kind: claim
title: "Ordinary Brin 2V has Kazhdan property (T)"
artifacts:
  - papers/brin-2v-property-t/brin-2v-property-t.tex
  - papers/brin-2v-property-t/brin-2v-property-t.pdf
  - research/artifacts/problem-papers/rigidity.tex
  - research/artifacts/problem-papers/rigidity.pdf
  - research/artifacts/two-tapes-branches/kazhdan-angle.md
---

**Status (2026-12-16).** Proved in Lean 4, and by a written proof that several AI agents checked, one of them blind. No human expert has checked either.

**The short paper** (9 pages, 16 December 2026) is `papers/brin-2v-property-t/brin-2v-property-t.pdf`: question, answer, picture and idea on page one, then the whole proof. Two AI agents went through all its proofs and found no gap.

**The Lean proof** states that `2V` has a finite Kazhdan set with a positive constant, for all unitary representations on complex Hilbert spaces (`Brin2vKazhdan.hasPropertyT_brinTwoV`). It imports only Mathlib, assumes nothing from the literature, has no `sorry` outside the separate statement file, and uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
It is in the folder `palomar-packages/brin-2v-kazhdan`, commit [`754ea567e`](https://github.com/SauersML/group-approximation/tree/754ea567e5ed675a5344fc78f577714995179ccc) ([build](https://github.com/SauersML/group-approximation/actions/runs/49733511591)). The bound by the energy stated below is `exists_invariant_near_unitary` there. The package was built again on 16 December at commit [`3bffdd466`](https://github.com/SauersML/group-approximation/tree/3bffdd4666e8ee35297cde9713742e737fd41505) ([build](https://github.com/SauersML/group-approximation/actions/runs/49864275249)). It does not use that `2V` is simple; see `brin-2v-generated-by-short-swaps`.

**Who asked.** The earliest print that we found is M. C. B. Zaremsky's list *Some open problems*, Section 2, Problem 7, for all `nV` with `n >= 2`: "Do the Brin–Thompson groups nV (n ≥ 2) have the Haagerup property? Or Property (T)?" ([copy of October 2025](https://web.archive.org/web/20251227150449/https://zaremsky.github.io/open_problems.pdf)). By its own words the list was made on 15 June 2023 and later problems carry a date; this one carries none. A. Genevois asked for property (T) of `2V` in February 2026 ([Oberwolfach Report 8/2026](https://doi.org/10.4171/OWR/2026/8), Problem 9), and F. Fournier-Facio, X. Wu and Zaremsky call it open in 2026 ([arXiv:2603.24687](https://arxiv.org/abs/2603.24687), version 2, page 31). R. Sauer and E. Schesler asked it as Question 1.3 of [arXiv:2610.09524v2](https://arxiv.org/abs/2610.09524v2); they prove property (T) of `nV` for all large `n`. The question on the Haagerup property is older, see `brin-thompson-2v-is-not-a-t-menable`.

**Earlier answers.** Three searches by different AI agents on 15 and 16 December 2026 (arXiv, zbMATH, records on Zenodo, the web, papers citing the sources) found none. MathSciNet and Google Scholar were not searched.

**Statement.** Let `P` be a finite generating set of the Brin group `2V`. There is a constant `c`, depending only on `P`, such that in every unitary representation of `2V` the distance from a vector `v` to the invariant vectors is at most `c` times the energy
`E(v) = (sum over s in P of |sv - v|^2)^(1/2)`. In particular `2V` has property (T).

This answers the question for `n = 2`; for all `n >= 2` see `brin-all-finite-tapes-kazhdan`. It is separate from the results here on approximate actions of `2V`.

**The proof.** The main route is `two-tapes-standalone-rigidity`, the argument of the paper `research/artifacts/problem-papers/rigidity.tex` (Theorem 1). A blind reviewer read all of it and found no gap.

**Neighbours of the method.** None of them has the result.
- *Cheap copies.* J. Burillo and S. Cleary ([arXiv:0810.3926](https://arxiv.org/abs/0810.3926), 2010) have the same device for one element. M. Kassabov ([arXiv:math/0311487](https://arxiv.org/abs/math/0311487), 2003) uses many commuting elements at a low price for property (T). G. N. Arzhantseva, V. S. Guba and M. V. Sapir ([arXiv:math/0411605](https://arxiv.org/abs/math/0411605), 2006) take `2^n` commuting elements of length `O(n)` in Thompson's group `F` and compare them with the geometry of a Hilbert space; this bounds how well `F` embeds there.
- *Orthogonal parts.* E. Rozenman, A. Shalev and A. Wigderson ([2006](https://theoryofcomputing.org/articles/v002a005/)) use them to build expander graphs from a group on a rooted tree. The proof by OpenAI (2026) that `F` is not amenable, in the forms of S.-H. Kim and Y. Lodha ([arXiv:2610.18360](https://arxiv.org/abs/2610.18360)) and K. Juschenko ([arXiv:2612.04474](https://arxiv.org/abs/2612.04474)), compares a number of copies in a Hilbert space with the square of a constant, by another argument.
- *The iteration.* Halving a displacement again and again is a known way to an invariant vector: D. Fisher and G. A. Margulis ([2004](https://arxiv.org/abs/math/0312386)), B. Kleiner ([2007](https://arxiv.org/abs/0710.4593)), Y. Stalder ([2009](https://arxiv.org/abs/0803.2592)).

**Older variants, kept as further routes, with what is known about them.**
- `brin-2v-has-kazhdan-t-proof`: the first version, with word costs that are exponential in the depth. No review of its own. The case `n = 2` of the reviewed proof `brin-all-finite-tapes-kazhdan-proof` follows the same plan.
- `vesper-two-tapes-preprint-kazhdan`: Sections 2 and 6 of the longer draft `vesper.tex`, close to the paper. An internal check is attached to it. No independent review file.
- `brin-2v-kazhdan-by-one-extra-swap`: the note from which the paper grew. No independent review file.
- `brin-2v-has-kazhdan-t-via-squares`: a sum-of-squares version. Not reviewed.

## Attempts

**Known results together (2026-12-16): the criterion of Sauer and Schesler does not reach `2V` in the obvious way.**
- *Tried.* Their Theorem 2.7 (arXiv:2610.09524v2) gives property (T) for large `n` in families `G_n` generated by copies `t_{ij}` of finitely many templates, one pair of indices at a time. The square and the disjoint union of `n` squares are related by prefix replacements, so `2V` is also the group of all prefix replacements of `n` squares, for every `n`. A family with `G_n = 2V` for all `n`, where `W` permutes the squares and `t_{ij}` acts on squares `i` and `j`, would give property (T) of `2V` from one large `n`.
- *Where it breaks.* The absorption property forces `t_{12}` and `t_{13}`, or `t_{21}` and `t_{31}`, to commute (their Lemma 2.4). Suppose `t` moves a point `p` of square 1 into square 2. Then `t_{13}` moves `p` into square 3, which `t_{12}` fixes, so `t_{12} t_{13}` sends `p` to square 3, while `t_{13} t_{12}` sends it to square 2. So they do not commute. The inverse of `t` then moves a point of square 2 into square 1, and the same argument shows that `t_{21}` and `t_{31}` do not commute either. If `t` moves a point of square 2 into square 1, exchange `t` and its inverse. Hence every template keeps each square in place, and the templates cannot generate.
- *A check.* The same family exists for Thompson's group `V`, which does not have property (T), so the criterion had to fail for it.
- *What would revive it.* A family with `G_n = 2V` in which the index group acts through the coordinates and not by moving disjoint pieces.
