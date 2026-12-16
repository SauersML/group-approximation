# Which groups forgive small mistakes?

One page for a student. Written 2026-12-16. A table of known results, with a few of our own.

A group is given by letters and rules. For the group `Z^2` there are two letters `a, b` and one rule, `ab = ba`. Suppose somebody hands you two large matrices that obey the rule *almost*. Can you change them a little so that they obey it *exactly*?

If this always works, and how good the "almost" has to be does not depend on the size of the matrices, we say that the group **forgives small mistakes**. The usual word is *stable*. A true solution is what books call a representation of the group, or, for permutations, an action on a finite set. The surprise is that the answer depends on the ruler with which mistakes are measured: a stricter ruler can turn a yes into a no, but also a no into a yes.

![Five ways to measure a mistake. Three bar charts show mistakes in 24 directions: many tiny ones are small in Frobenius, operator and Hilbert-Schmidt norm, 24 medium ones only in the last two, two full ones only in Hilbert-Schmidt norm. Below: a permutation with 2 of 24 guests in a wrong room, and a table of 7-adic numbers whose first five digits are right](five-rulers.svg)

## Five rulers

Let `A` and `B` be unitary matrices of size `n`, and let `e_1, ..., e_n` be the singular values of `A - B`, the "size of the mistake in each direction".

| Ruler | A mistake is small if | Size |
|---|---|---|
| **Frobenius** | all errors together are small, however many directions there are | `(e_1^2 + ... + e_n^2)^(1/2)` |
| **operator norm** | no direction is far off | the largest `e_i` |
| **Hilbert-Schmidt** (normalized) | the average is small; a few directions may be far off | `((e_1^2 + ... + e_n^2)/n)^(1/2)` |
| **permutations** | few guests are in a wrong room | the share of places at which two permutations of a finite set differ |
| **p-adic** | the first digits of every entry are right, counted from the units upwards; so a difference divisible by `p^5` is small | the largest `\|a_ij - b_ij\|_p`, for invertible matrices over the p-adic integers `Z_p` |

What is small for Frobenius is small for the operator norm, and what is small there is small for Hilbert-Schmidt. But a strict ruler is strict twice: it admits fewer almost-solutions, and it asks for a better repair. So a yes for one ruler does not by itself give a yes for another. We call the first four rulers *classical*.

## The table

**yes**: every almost-solution is near a true solution of the same size. **no**: some are not. "Larger": the answer if the matrices or the finite set may grow by a share that tends to 0. **?**: we found no answer. The names say who proved it, the numbers which statement.

The groups: *virtually free* means that some subgroup of finite index is free; only groups with finitely many letters are meant. `BS(m,n)` has two letters and the rule `t a^m t^(-1) = a^n`. In the group of the *Klein bottle* this is `t a t^(-1) = a^(-1)`. The *Heisenberg* group consists of the 3 x 3 upper triangular integer matrices with 1 on the diagonal; its rule is that `aba^(-1)b^(-1)` commutes with `a` and `b`. A *surface group* is the group of closed paths on a closed surface with holes like a pretzel; the genus is the number of holes. `F_2` is the free group on two letters.

| Group | Frobenius | operator norm | Hilbert-Schmidt | permutations | p-adic |
|---|---|---|---|---|---|
| **virtually free** groups: free groups, finite groups, `SL_2(Z)` | **yes**<br>De Chiffre, Glebsky, Lubotzky, Thom [5.3][DGLT] | **yes**<br>Eilers, Shulman, Sørensen [3.7][ESS] | **yes**<br>Gerasimova, Shchepin [Cor. 3][GS] | **yes**<br>Lazarovich, Levit [Thm. A][LL] | **yes**<br>Fournier-Facio [7.14][FF] |
| **`Z^2`**, the plane grid | **no**<br>Voiculescu's pair; De Chiffre, Glebsky, Lubotzky, Thom [Sect. 2.1][DGLT] | **no**<br>Voiculescu 1983<br>larger: **yes**, Lubotzky, Salomon [Thm. A][LS] | **yes**<br>Glebsky [Thm. 2][Gl] | **yes**<br>Arzhantseva, Păunescu [6.5][AP] | **?**<br>asked by Fournier-Facio [10.6][FF] |
| **Klein bottle** group, `BS(1,-1)` | **no**<br>[this project][POLY] | **yes**<br>Eilers, Loring, Pedersen 1998, see [4.9][ESS] | **yes**<br>Hadwin, Shulman [Thm. 5][HS] | **yes**<br>Becker, Lubotzky, Thom [1.2][BLT] | **?** |
| **Heisenberg** group `H_3(Z)` | **no**<br>Glebe [1.1][G1] | **no**<br>Eilers, Shulman, Sørensen [4.7][ESS] | **yes**<br>Hadwin, Shulman [Thm. 6][HS] | **yes**<br>Becker, Lubotzky, Thom [1.2][BLT] | **no**, for every `p`<br>[this project][HEIS] |
| **`BS(1,2)`**: `t a t^(-1) = a^2` | **no**<br>[this project][BS12] | **?**<br>asked by Eilers, Shulman, Sørensen [Sect. 6, no. 3][ESS] | **yes**<br>Levit, Vigdorovich [Cor. D][LV] | **yes**<br>Becker, Lubotzky, Thom [1.2][BLT] | `p = 2`: **yes**<br>Fournier-Facio [7.16][FF]<br>other `p`: **?** |
| **`BS(2,3)`**: `t a^2 t^(-1) = a^3` | **no**<br>De Chiffre, Glebsky, Lubotzky, Thom [2.3][DGLT] | **no**<br>Eilers, Shulman, Sørensen [4.11][ESS] | **no**<br>see (b) below | **no**<br>see (b) below | `p = 2, 3`: **yes**<br>Fournier-Facio [7.16][FF]<br>other `p`: **?** |
| **surface groups**, genus at least 2 | **no**<br>Kazhdan 1982, see Glebe [Sect. 4][G2] | **no**<br>Kazhdan 1982; Eilers, Shulman, Sørensen [4.8][ESS] | **?**<br>called open by Dogon, Vidick [footnote in Sect. 1][DV] | larger: **yes**<br>Lazarovich, Levit, Minsky [1.1][LLM]<br>same size: **?** | **?** |
| **`F_2 x Z`** | **no**<br>Glebe [1.1][G2] | **no**<br>Dadarlat [1.3][D] | **yes**<br>Hadwin, Shulman [Thm. 1][HS] | **no**, not even larger<br>Ioana [Cor. B][I1] | **?** |
| **`F_2 x F_2`** | **no**<br>Glebe [1.1][G2] | **no**, not even larger<br>Dadarlat [1.3][D]; Fournier-Facio, Willett [7.15][FW] | **no**, not even larger<br>Ioana [Thm. B][I2] | **no**, not even larger<br>Ioana [Cor. B][I1] | **?** |
| **`SL_3(Z)`** | **?** | **?** | **no**<br>Becker, Lubotzky [1.3][BL]<br>larger: **?** | **no**<br>Becker, Lubotzky [1.3][BL]<br>larger: **?** | **?** |
| **`SL_n(Z)`**, `n >= 4` | **yes**<br>Bader, Lubotzky, Sauer, Weinberger [1.3][BLSW] | **no**<br>`n >= 16`: the same authors [4.2][BLSW]<br>`6 <= n <= 15`: follows from Dadarlat [1.3][D] and known cohomology, [details][SLN]<br>`n = 4, 5`: [this project][SLN] | **no**<br>Becker, Lubotzky [1.3][BL]<br>larger: **?** | **no**<br>Becker, Lubotzky [1.3][BL]<br>larger: **yes** for `n >= 6`, Thom [Thm. A][T]; `n = 4, 5`: **?** | **?** |

## What to see in it

- **Opposite answers.** `Z^2` forgives for Hilbert-Schmidt and permutations and not for Frobenius and the operator norm. For `SL_4(Z)`, of the four classical rulers only Frobenius forgives.
- **Hilbert-Schmidt is friendlier than the operator norm, but not always.** In this table it says yes whenever the operator norm does, and for amenable groups this is a theorem ([ESS], 5.2). In general it is false: some sofic group with finitely many rules forgives in the operator norm and not for Hilbert-Schmidt ([this project][EXO]).
- **The p-adic column is a world of its own.** `BS(2,3)` never forgives in the four classical columns, but it does over the 2-adic and the 3-adic integers. The Heisenberg group forgives for Hilbert-Schmidt and permutations, but not p-adically.
- **A reflection can help.** `Z^2` has index 2 in the group of the Klein bottle, but only the larger group forgives in the operator norm. More generally, of the 17 wallpaper groups exactly the 12 with a reflection or a glide reflection do ([ESS], 4.2 and 4.3). In the Frobenius norm such a change is impossible: a subgroup of finite index forgives if and only if the whole group does ([this project][COMM]).
- **Matrices can forgive where permutations do not:** `F_2 x Z`, in the Hilbert-Schmidt norm.

## Four reasons for a no

**(a) A number that cannot move.** Shift the coordinates of `C^n` cyclically by one place, and multiply the k-th coordinate by `exp(2 pi i k/n)`. These two matrices commute up to the factor `exp(2 pi i/n)`, a tiny mistake for all three unitary rulers. Now join the matrix `A B A^(-1) B^(-1)` to 1 by a straight line. Its determinant runs along a closed curve in the plane; count how often the curve goes around 0. Here the count is 1 or -1. A change of the pair that is small in the operator norm does not change it, and for commuting matrices it is 0. This is Voiculescu's example for `Z^2`, and it works for surface groups too. In the Hilbert-Schmidt norm a commuting pair is near: there a few directions may be changed completely, and the count can jump. (For the Heisenberg group the pair is a true solution, and one needs a relative of it.) In the group of the Klein bottle a reflection changes the sign of this number, so it is always 0 and forbids nothing.

**(b) An element that no finite picture shows.** In `BS(2,3)` some element other than 1 becomes 1 in every finite quotient, and in every true matrix solution. But for each of the four classical rulers there are almost-solutions that show it. They cannot be near true ones. For permutations and Hilbert-Schmidt this is a general rule: if a group with finitely many rules forgives and can be imitated by finite things, then every element other than 1 is visible in some finite quotient ([AP], 4.3; [DGLT], 1.12). It applies because `BS(2,3)` can be imitated ([AP], 7.3).

Over the p-adic integers this reason is absent. An almost-solution there is an exact solution modulo a high power of `p`, so it comes from a finite quotient, and the hidden element stays hidden. For `p = 2, 3` the repair works because `a` has order prime to 6 in every finite quotient, so one may divide by this order.

**(c) One place removed.** Take a true solution for `SL_3(Z)` on `n+1` places that does not split into smaller ones, and delete one place. This is far off in very few directions and right in all others, as in the third bar chart. So it is a small mistake for Hilbert-Schmidt and permutations only, and for this group one can show, with Kazhdan's property (T), that it cannot be repaired without giving the place back. This is why "larger" is a fair question, and why the Frobenius column can be different.

**(d) A root of unity that is not there.** Over `Z_p` take the shift again and multiply by the powers of `1 + p` instead (for `p = 2` by the powers of 5). For a suitable size this is an exact solution for the Heisenberg group modulo `p^k`. In a true solution the commutator has only roots of unity as eigenvalues. No root of unity is near `1 + p`, or near 5 for `p = 2`. This is the no in the p-adic column.

These four do not explain every no in the table. The others, such as `F_2 x Z` for permutations, `BS(1,2)` for Frobenius or `SL_n(Z)` in the operator norm, need longer arguments; see the sources.

And two reasons for a yes. *Repair in steps*: for the Frobenius norm one can correct so that the new mistake is much smaller than the old one, if a certain second cohomology vanishes, and then repeat ([DGLT], 3.6 and 5.1). This gives `SL_n(Z)`, `n >= 4`. *Enough true solutions*: for [amenable](https://en.wikipedia.org/wiki/Amenable_group) groups, such as `Z^2` or `BS(1,2)`, almost-solutions for Hilbert-Schmidt or permutations are determined by their statistics, and it is enough that true solutions have all possible statistics.

## Good empty cells

1. **`Z^2`, p-adic.** Two matrices over `Z_p` commute modulo a high power of `p`. Are there commuting matrices nearby, with a bound that does not depend on their size? ([FF], Question 10.6 and Lemma 10.7.) A no would settle `F_2 x Z` and `F_2 x F_2` too, since both can be folded onto a subgroup `Z^2`: extend the bad pair by this map, repair, and restrict.
2. **`BS(1,2)`, operator norm.** If one may first add a true solution of any size, the answer is yes (Willett, [7.9 and 7.11][W]).
3. **Surface groups, Hilbert-Schmidt.** If the matrices may become much larger, the answer is yes (Fournier-Facio, Willett, [7.12][FW]).

We leave two neighbouring questions to others: `SL_3(Z)` in the Frobenius norm, and which amenable groups forgive for Hilbert-Schmidt.

## Small print

"Almost" means here that each rule fails by at most `delta`. If one asks instead that `phi(gh)` is near `phi(g) phi(h)` for *all* pairs of elements at once, the table changes: by a theorem of Kazhdan (1982) `Z^2` and all amenable groups then forgive in the operator norm. For the p-adic ruler the two questions agree for groups with finitely many rules ([FF], 4.11).

**Sources without a link.** D. Voiculescu, *Asymptotically commuting finite rank unitary operators without commuting approximants*, Acta Sci. Math. (Szeged) 45 (1983), 429-431. D. Kazhdan, *On epsilon-representations*, Israel J. Math. 43 (1982), 315-323. S. Eilers, T. A. Loring, G. K. Pedersen, *Stability of anticommutation relations. An application of noncommutative CW complexes*, J. reine angew. Math. 499 (1998), 101-143. We did not read these three; what we say about them is taken from [D], [G2], [ESS] and [LS].

**Whom to trust.** The cells "this project" were proved here in December 2026 and checked by AI agents only, by no human expert. [T], [LS], [FW], [W] and [DV] were read as preprints. One AI agent who had not seen the page compared every filled cell with its source and read the page as a student. It found no wrong answer; its corrections, mostly to credits, are in, and the new wording was not read again. Nobody here checked the proofs of others. A **?** means that we found nothing in this repository, on arXiv and on the web on 2026-12-16. In the same searches we found no earlier table with these five columns.

[DGLT]: https://arxiv.org/abs/1711.10238v2
[ESS]: https://arxiv.org/abs/1808.06793v4
[GS]: https://arxiv.org/abs/2107.10032v2
[LL]: https://arxiv.org/abs/2103.05583v1
[FF]: https://arxiv.org/abs/2105.00516v5
[G1]: https://arxiv.org/abs/2209.05425v3
[G2]: https://arxiv.org/abs/2312.01533v3
[LS]: https://arxiv.org/abs/2607.17578v1
[Gl]: https://arxiv.org/abs/1002.3082v1
[AP]: https://arxiv.org/abs/1410.2626v2
[HS]: https://arxiv.org/abs/1706.08405v3
[BLT]: https://arxiv.org/abs/1801.08381v2
[LV]: https://arxiv.org/abs/2206.02268v2
[DV]: https://arxiv.org/abs/2607.20135v1
[LLM]: https://arxiv.org/abs/1901.07182v3
[D]: https://arxiv.org/abs/2007.12655v2
[I1]: https://arxiv.org/abs/1909.00282v1
[I2]: https://arxiv.org/abs/2108.09589v1
[BL]: https://arxiv.org/abs/1809.00632v2
[BLSW]: https://arxiv.org/abs/2303.08943v2
[T]: https://arxiv.org/abs/2612.24298v1
[W]: https://arxiv.org/abs/2408.13350v3
[FW]: https://arxiv.org/abs/2603.18456v2
[POLY]: ../../research/polycyclic-frobenius-stable-iff-virtually-cyclic.md
[HEIS]: ../../research/nonabelian-nilpotent-groups-not-p-adically-stable.md
[BS12]: ../../research/bs12-has-no-fd-h2-but-is-not-frobenius-stable.md
[SLN]: ../../research/sln-z-not-matricially-stable-for-n-at-least-4.md
[COMM]: ../../research/frobenius-stability-is-a-commensurability-invariant.md
[EXO]: ../../research/matricial-stability-does-not-imply-hs-stability.md
