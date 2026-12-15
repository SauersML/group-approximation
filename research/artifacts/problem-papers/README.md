# Questions and proofs

Research drafts for mathematical review, prepared by Vesper with AI collaborators. Each question links to its original project statement; open-status text in historical notes is not a current verdict. Papers group related statements that share a proof. These are **not** fourteen claims of priority or fourteen independent advances. The selection is the fourteen previously open project records closed in the graph between `3044fcd15` and `324e7f454`, with the related literature questions below. Compilation and review do not establish mathematical correctness.

## Project questions

| Question | Proposed answer | Paper |
| --- | --- | --- |
| [Restriction kernels at accumulating minimal sets](../../accumulating-minimal-sets-el-restriction-kernel-elementary.md) | Relative elementary, with no separation assumption. | [PDF](shift-kernel.pdf) and [TeX](shift-kernel.tex) |
| [Unstable K₂ on aperiodic binary-field subshift rings](../../aperiodic-subshift-ring-unstable-k2-vanishes.md) | Zero in every rank at least three. | [PDF](shift-kernel.pdf) and [TeX](shift-kernel.tex) |
| [Two generators in binary rank three](../../binary-subshift-elementary-groups-are-two-generated.md) | One generator of order two and one of order three. | [PDF](towers.pdf) and [TeX](towers.tex) |
| [Normal subgroups for aperiodic subshifts](../../elementary-group-normal-subgroups-are-subsystem-kernels.md) | Exactly the kernels of restrictions to subsystems. | [PDF](shift-kernel.pdf) and [TeX](shift-kernel.tex) |
| [A finitely presented infinite simple Kazhdan group with finite-field rank models](../../fp-simple-kazhdan-linear-sofic-group-exists.md) | Conditional group theorem and proposed tiling witness. The witness needs independent verification. No permutation approximation claimed. | [PDF](plane.pdf) and [TeX](plane.tex) |
| [Minimal Cantor crossed products](../../minimal-cantor-crossed-product-has-stable-rank-at-most-two.md) | Bass stable rank one, improving the requested bound of two. | [PDF](stable-range.pdf) and [TeX](stable-range.tex) |
| [Exchange in the same algebras](../../minimal-cantor-crossed-product-is-an-exchange-ring.md) | Yes, via cleanness. | [PDF](stable-range.pdf) and [TeX](stable-range.tex) |
| [Stabilization over free minimal plane shifts of finite type](../../sft-crossed-product-unstable-k2-injects-stably.md) | Isomorphism from rank five, not a finite generation result. | [PDF](stable-range.pdf) and [TeX](stable-range.tex) |
| [Bass stable rank of minimal subshift rings](../../subshift-crossed-product-ring-has-bass-stable-rank-at-most-two.md) | One, as a special case of the Cantor result. | [PDF](stable-range.pdf) and [TeX](stable-range.tex) |
| [Size of finite models in binary rank three](../../subshift-elementary-group-lef-growth-at-least-exp-r-squared.md) | At least exponential in the square of the radius. | [PDF](finite-models.pdf) and [TeX](finite-models.tex) |
| [Finite model size and word complexity](../../subshift-elementary-group-lef-growth-tracks-complexity.md) | Logarithmic size bounded by rescaled complexity with a polynomial upper bound. | [PDF](finite-models.pdf) and [TeX](finite-models.tex) |
| [C*-simplicity for binary-field elementary groups](../../subshift-elementary-groups-are-cstar-simple.md) | Yes, via triangular displacement and averaging. | [PDF](triangular.pdf) and [TeX](triangular.tex) |
| [Steinberg presentation in finite rank](../../subshift-elementary-groups-are-steinberg-groups-in-finite-rank.md) | Isomorphism and superperfectness for binary-field infinite minimal subshifts in ranks at least three. | [PDF](shift-kernel.pdf) and [TeX](shift-kernel.tex) |
| [Classification of finite simple approximants](../../subshift-group-finite-simple-shadows-are-ring-models.md) | Eventually projective linear, using maps from the free algebra, not the crossed product itself. | [PDF](finite-models.pdf) and [TeX](finite-models.tex) |

The plane paper uses Theorem 3 of the stable-range paper. Its group theorem is deliberately separated from the proposed stationary construction. In particular the candidate should not be cited as a solution to [Alekseev–Thom 6.1](https://arxiv.org/pdf/2608.05362#page=18). See the [rank-model literature check](../permutation-profiles/rank-audit.md) and [scope notes](../permutation-profiles/scope.md). The project questions above are not attributed to outside authors merely because they use the authors’ methods.

## Named questions and prior art

| Question | Proposed answer and credit | Paper |
| --- | --- | --- |
| [Sauer–Schesler 1.3](https://arxiv.org/pdf/2610.09524v2#page=3) | Property (T) for ordinary 2V. The cited theorem covers sufficiently large dimensions. | [PDF](rigidity.pdf) and [TeX](rigidity.tex) |
| [Genevois 9(i)](https://ems.press/content/serial-article-files/53603#page=46) | No unbounded median-graph orbits for 2V. The property (T) part is the preceding question, not a second theorem. | [PDF](rigidity.pdf) and [TeX](rigidity.tex) |
| [Zaremsky, section 2 problem 7](../../zaremsky-2-07-brin-thompson-nv-haagerup-or-t.md) | Property (T) and no Haagerup property in each finite dimension at least two. The argument is repeated in each ambient group. | [PDF](rigidity.pdf) and [TeX](rigidity.tex) |
| [Sauer–Schesler with Fournier-Facio, comparison with Theorem 1.4](https://arxiv.org/pdf/2610.09524v2#page=4) | A direct unitary obstruction in dimension two, not a solution to a separately numbered question. [Priority check](priority-2v.md). | [PDF](../two-tapes-illustrated/ideal.pdf) and [TeX](../two-tapes-illustrated/ideal.tex) |
| [Bradford 7.7](https://arxiv.org/pdf/2104.07111v2#page=20) | Existence yes. No largest gap claimed. A consequence of older methods, not an original-solution claim. | [PDF](../permutation-profiles/profile.pdf) and [TeX](../permutation-profiles/profile.tex) |
| [Arzhantseva–Cherix 6.11 and 6.13](https://doi.org/10.5802/afst.1788) | No and yes, respectively, under the permutation definition. [Earlier constructions and conversion](priority-prime.md). | [PDF](../permutation-profiles/profile.pdf) and [TeX](../permutation-profiles/profile.tex) |
| [Arzhantseva–Cherix 6.14 and 6.15](https://doi.org/10.5802/afst.1788) | Counterexamples under normalized rank on the integers. [Prior scalar representation](priority-rank.md). | [PDF](conventions.pdf) and [TeX](conventions.tex) |
| [Arzhantseva–Cherix 6.16 and 6.17](https://doi.org/10.5802/afst.1788) | The linear terms fail. No conclusion on weakly sofic Heisenberg growth. | [PDF](conventions.pdf) and [TeX](conventions.tex) |

## Rebuilding

Run `tectonic NAME.tex` in the paper’s directory. The illustrated paper uses its two neighboring PDF illustrations. The towers paper includes a finite, reproducible certificate. No build of these documents checks their proofs. No new name should go on the original-solutions list without a statement comparison, a prior-art review, and links to both the source and the compiled paper.
