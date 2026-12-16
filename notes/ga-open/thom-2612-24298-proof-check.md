# Check of the proof of Theorem A and Corollary C in arXiv:2612.24298v1

Paper: A. Thom, *Permutation stability of the integral special linear group and applications*, https://arxiv.org/abs/2612.24298, version 1, 15 December 2026. Checked on 2026-12-15, lane ga-open.

**Outcome.** No gap was found in the text of the paper. This is not a refereed confirmation. The proof uses several cited theorems whose own proofs were not checked, and three of the sources it leans on are unrefereed preprints of 2026. Results on main that use the paper keep the words "given Thom, not refereed".

**Method.** Three fresh agents, one part each, asked to break it and told nothing about anyone's opinion. Each took the other parts as stated. The LaTeX source of version 1 was read.

## What was read

| Part | Sections | Verdict |
|---|---|---|
| 1 | Definitions, 1 and 2: reduction to expanding approximations, the finite groups `H_C`, existence and uniqueness of lifts | no gap found |
| 2 | 3: uniform Chevalley relations for `SL(d,Z)`, `d >= 6`, and `Sp(2g,Z)`, `g >= 5` | no gap found |
| 3 | 4: bounded area of commutators, the finite groups `E_n`, Theorem A; 5.2: Corollary C, the Remark on `E_g/mZ`, `E_g/2Z` residually finite | no gap found |

Not part of this check: Section 5.1 (Bowen--Burton groups, Corollary B) and the announcements at the end.

For part 2 there was also an exact computation, evidence only: with one random choice of parameters per ordered pair of nonopposite roots, all 840 pairs in `SL(6)` and all 2400 in `Sp(10)` satisfied the relations used.

## Remarks on the text, all repairable in a line

- Section 2, end: "containing `z`" should be "containing `z` in its centre".
- Section 3, general covariance statement: the group `Q` must be infinite and meet the central kernel trivially. This holds in each use.
- Section 3, symplectic case: the lift for the direction `v_i + v_j` belongs to a summand that is not a coordinate summand; this is covered only by an earlier remark.
- Section 5.2: "all the comparisons in the proof of Proposition 3.1 apply" to the covering group is stated without details. The agent went through them and found that they do.

## One step in a cited source that we could not verify

The paper uses the expander decomposition of sofic approximations of Kazhdan groups with permutation labels: Kun, https://arxiv.org/abs/1606.04471, through Theorem 2.5 of Alekseev and Thom, https://arxiv.org/abs/2608.05362. In the arXiv version 5 of Kun's paper, the latest one, we could not verify one step in the last lemma before "(4) to (1)", as it is written. A second reader, who saw only that passage, came to the same view and to the same kind of supplement: choose the removed edges far from the boundary set, with correct Cayley balls around them. The argument, with
labels, is written out in `expanding-pieces-close-up-with-labels`. We found no journal version to compare. The theorem is not in question.

Independently of this, main has a Lean proof of the decomposition (`kun-expander-decomposition-formalized`), and `kt-component-family-from-expander-decomposition` produces components with genuine permutations as labels and a uniform Cheeger constant. The Lean files were not rebuilt for this check; only the definitions of the two structures were read.

## Cited results

| Source | What was looked at |
|---|---|
| Kun, arXiv:1606.04471 | Sections 1--3 with proofs, one step only skimmed |
| Alekseev--Thom, arXiv:2608.05362 (2026) | Proposition 3.3, Lemmas 3.2, 3.4, 4.2 with proofs; Section 5 statement only. Theorem 2.5: the derivation from Kun's theorem was read later by ga-arithmetic; it is for infinite groups, which is how it is used |
| Kun--Thom, arXiv:2608.06222 (2026) | Lemma 4.2, parts (1)--(3) with proof |
| Kun--Thom, arXiv:1901.03963 | the repair theorem and the proposition it uses |
| Burton--Juschenko, arXiv:2612.02968 (2026) | Lemma 2.1, statement only |
| Becker--Chapman, arXiv:2005.06652v1 and J. Eur. Math. Soc. 25 (2023) | Theorem 1.2: statement compared with each of the three uses (Sections 2.1, 2.2 and the end of the proof of Theorem A), all for finite groups, by ga-stability. Section 2 with proof, for finite groups, by ga-arithmetic: `finite-groups-are-uniformly-flexibly-stable` |
| Creutz--Peterson, arXiv:1303.3949 | statement only; the section number cited in the paper could not be confirmed |
| de Cornulier, arXiv:math/0502140 | Lemmas 2.1 and 2.2 |
| van der Kallen, *Another presentation for Steinberg groups* | Section 2.6, Corollary 1 and its deduction from Theorem 1 |
| Lavrenov, on symplectic Steinberg groups | main theorem and definitions, statement only |
| Kunyavskii--Plotkin--Vavilov | Theorem A, statement only |
| Deligne 1978 | pages 203--205, statement: every subgroup of finite index in the full inverse image of `Sp(2n,Z)`, `n >= 2`, contains twice the kernel |
| Benson--Campagnolo--Ranicki--Rovi | introduction |

Not opened: Stuck--Zimmer; Bekka--de la Harpe--Valette; Borel--Serre; Putman; Becker--Lubotzky--Thom; Wang and Margulis behind de Cornulier's lemma.

## Weakest points, for a second look

1. Lemma 2.2 of the paper (uniform uniqueness of lifts), on which all of Section 3 rests. A fourth fresh agent rewrote its proof with explicit error terms and found no gap: with `theta_n` the error of the intertwining identities divided by the expansion constant and `w_n` the discarded weight, the final bound is `2 theta_n + w_n`, uniform in the exponent and independent of the size of the target set. It also checked the uses in Section 3 and in display (4.3), where the map is not injective and the sets have uncontrolled size. For `SL(3,Z) x Z`, which does not have
   property (T), the conclusion fails, so property (T) is really used. The agent took the facts of Section 2.1 on the groups `H_C` as given.
2. The finite groups `H_C` rest on the repair statement in Alekseev--Thom and on Lemma 4.2 of Kun--Thom, both unrefereed. The agents read these proofs and found no error.
3. The theorem of Becker and Chapman carries the last step. It was taken as stated in this check; a full proof for finite groups, the only case used, is now on main in `finite-groups-are-uniformly-flexibly-stable`.
