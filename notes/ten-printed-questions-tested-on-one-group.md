# Ten printed questions, tested on one group

`G` is the contracting group of `multispinal-groups-need-not-be-amenable`: `Alt(5)` acts on itself (60 letters), two letters repeat the marked copy, three letters pass to the plain copy. It is given by a finite automaton, it is a branch group, it is not amenable, and it has no nonabelian free subgroup. We went through printed questions about contracting, self-similar and branch groups and asked of each: does `G` decide it?

**The result.** Two questions are decided by our contracting groups for the first time as far as we know: 1, and the updated form of 6. Two more are decided by `G`, but others had decided them before. For one problem `G` is an example with a new feature. One question is decided by another group that we found while testing. The other four stay where they were.

| | Question | Where | `G` says | First answer |
|---|---|---|---|---|
| 1 | Are all contracting groups amenable? | Nekrashevych 2007; Kourovka 16.73(b); Bartholdi, Problem 11.4 | **no** | this project |
| 2 | For which contracting groups is `eta_p = theta_p`? | Nekrashevych 2026 | **not for `G`** | the problem stays open |
| 3 | Is every branch group boundedly acyclic? | Kourovka 21.116 | in degree 2 it is | **no**, by another group of this project |
| 4 | Are there f.g. branch groups that are not amenable and do not contain `F_2`? | Branch groups, Question 20; Kourovka 15.14(b) | yes | Kionke and Schesler |
| 5 | The same with "exponential growth" for "not amenable" | Branch groups, Question 16 | yes | follows from Grigorchuk and Šunić, 2006-2007 |
| 6 | Is every f.g. branch group isomorphic to a spinal group? Updated: to a branch polyspinal group? | Branch groups, Question 4; arXiv:2201.03266 | no, with a restriction; updated: **no** | Petschick and Thillaisundaram; updated: this project |
| 7 | Has every maximal subgroup of a f.g. branch group finite index? | Branch groups, Question 14; Kourovka 15.15 | not tested | no, Bondarenko 2010 |
| 8 | Are there finitely presented branch groups? | Branch groups, Question 8; Kourovka 15.13 | `G` is none | open |
| 9 | Are contracting groups that are not virtually nilpotent infinitely presented? | Nekrashevych 2007 | `G` is, as expected | open |
| 10 | Is the conjugacy problem solvable in all f.g. contracting groups? | arXiv:1010.1993, Question 1.2(i) | not touched | not looked up |

*Branch groups* is the survey of Bartholdi, Grigorchuk and Šunić, [arXiv:math/0510294](https://arxiv.org/abs/math/0510294), Chapter 12. *Kourovka* is No. 21 of the Notebook, [arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300), 14 December 2026. "f.g." is finitely generated, `F_2` the free group on two generators.

## One by one

**1. Amenability: decided, no.** Nekrashevych, slides "Contracting Groups" (CIRM, 22 February 2007, p. 4 of 21): "Many are amenable. (All?)". Problem 11.4 in Bartholdi's survey ([arXiv:1705.04091](https://arxiv.org/abs/1705.04091)) is credited to Nekrashevych. The Notebook asks for the opposite, "Do there exist non-amenable contracting groups?", so there the answer is yes. The first example is `contracting-group-that-is-not-amenable`; `G` is a smaller one. It is not the smallest that we know: `notes/new-branches/ten-letters` has one with ten letters. `G` is the smallest multispinal one that we know.

**2. Two sequences of numbers: an example with a gap across 2.** Nekrashevych ([arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1), p. 5) compares the contraction coefficients `eta_p`, which are algebra, with the moduli `theta_p`, which are geometry of the limit space. He proves `eta_p <= theta_p` and calls it "an interesting problem to determine for which groups the inequality (4) is in fact an equality". For `G`:
- `eta_p < 1` for all `p > log2 3 = 1.584...`, by item 6 of our page.
- `theta_p >= 1` for all `p` with `1 <= p < 2`. For `G` is not amenable, so the Ahlfors-regular conformal dimension of its limit space is at least 2 (Matte Bon, Nekrashevych and Zheng, [arXiv:2305.14545v4](https://arxiv.org/abs/2305.14545v4), Theorem 1.1), and this dimension is the infimum of all `p` with `theta_p < 1` (Theorem 1.3 of arXiv:2610.19260v1).
- The limit space has topological dimension 1 all the same (see our page).
- So `eta_p < theta_p` for all `p` between `log2 3` and 2. That the two can differ was known: the same page names Grigorchuk's group with `p = 1`. New is an example where the gap reaches up to 2: `theta_p < 1` for some `p < 2` forces a contracting group to be amenable, `eta_p < 1` for some `p < 2` does not. In the other direction, equality holds for all `p >= 1` for every virtually abelian contracting group, and for every virtually nilpotent one that is transitive on all levels: `flat-contracting-groups-have-equal-exponents`. There is also a table which shows that neither amenability nor growth decides the question.

**3. Bounded cohomology: decided by another group.** Kourovka 21.116 (Schesler). For `G` the second bounded cohomology is 0, because its elements do nothing far down along almost every word: `thin-self-wreathing-groups-have-no-bounded-h2`. In higher degrees we do not know; `first-bounded-degree-of-thin-groups-not-hausdorff` says what a nonzero class in degree 3 would look like. A branch group of another kind, in which a fixed group acts on all levels at once, is not boundedly acyclic: `branch-groups-need-not-be-boundedly-acyclic`.

**4. Not amenable, no free subgroup: yes, but not first.** Kionke and Schesler ([arXiv:2212.07165](https://arxiv.org/abs/2212.07165), Corollary 1.2) have a finitely generated branch group that is torsion and not amenable. The Notebook marks 15.14(b) as solved by it. What `G` adds: it is contracting, it acts on a regular tree, and it is given by a finite automaton.

**5. Exponential growth, no free subgroup: yes, but not first.** A finitely generated group that is not amenable has exponential growth. So `G` answers 5. An earlier answer is the Hanoi Towers group on three pegs. Grigorchuk and Šunić ([arXiv:0711.0068](https://arxiv.org/abs/0711.0068), introduction) call it a finitely generated branch group that is amenable, but "not even subexponentially" amenable. So it contains no `F_2`, and its growth is exponential.

**6. Spinal groups: no, and no also for the updated question.** In a *spinal group* a finite group changes the first letter, and a group `B` acts along one infinite word, the spine, and beside it changes only one letter. Petschick and Thillaisundaram ([arXiv:2201.03266v2](https://arxiv.org/abs/2201.03266v2), Theorem 1.3) have a finitely generated branch group that is isomorphic to no spinal group on the same tree, and to no weakly branch spinal group on any tree. (*Weakly branch*: transitive on every level, and behind every vertex some element acts there and nowhere else.) They replace the question by a new one: is every finitely generated branch group isomorphic to a branch group with *finitely many* spines? `G` says no to both: `branch-groups-need-not-be-polyspinal`. Call an infinite word *special* if some element fixes it, but moves words arbitrarily near it. With finitely many spines there are only countably many special words. In `G` every infinite word in the two repeating letters is special. That the argument answers the updated question was noticed by the reader of this list. About spinal and polyspinal groups that are not weakly branch nothing is decided for `G`, on any tree.

**7. Maximal subgroups: answered before, `G` not tested.** The Notebook: "No, not necessarily (I. V. Bondarenko, Arch. Math. (Basel), 95, no. 4 (2010), 301-308)". Whether `G` has a maximal subgroup of infinite index we do not know.

**8. Finitely presented branch groups: `G` is none.** `G` is isomorphic to `G wr_X Alt(5)`, and the Schur multiplier of `Alt(5)` is not 0. By `self-wreathing-groups-are-not-fp-infinity` such a group is not finitely presented: it retracts onto the wreath products of `n` copies of `Alt(5)` for all `n`, so its second homology is not finitely generated. It also follows from Theorem 4.7 of *Branch groups* (credited there to Bartholdi): a finitely generated contracting regular branch group is not finitely presented. The question stays open.

**9. Infinitely presented: `G` is, as expected.** The same slide as in 1 (p. 4): "Many are infinitely presented. (All except for some virtually nilpotent?)". Nekrashevych still writes in [arXiv:2304.11232](https://arxiv.org/abs/2304.11232): "The only known examples of faithfully acting finitely presented contracting groups are the virtually nilpotent ones". By 8 `G` is infinitely presented. So it fits the guess on the slide and does not test it.

**10. Conjugacy: not touched.** [arXiv:1010.1993](https://arxiv.org/abs/1010.1993), Question 1.2: "Is the conjugacy problem solvable in (i) all finitely generated, contracting, self-similar groups?" We did not try it for `G`, and we did not look whether it was answered since.

## One thing that costs nothing

*All L2-Betti numbers of `G` are 0.* This holds for every infinite group `G` that is isomorphic to `G wr_X Q` with `Q` finite and `X` finite with at least two letters. For let `n` be the smallest degree in which the L2-Betti number of `G` is not 0. As `G` is infinite, `n >= 1`. The product `G^X` has finite index in `G`, so its L2-Betti number in degree `n` is not 0 either. By the Künneth formula (with `0 . infinity = 0`) some product of `|X|` L2-Betti numbers of `G`, whose degrees add up to `n`, is not 0. Then each degree is at least `n`, so `|X| n <= n`, a contradiction. (Such arguments are well known; we claim nothing new here.) So these numbers do not see that `G` is not amenable.

**How sure is this.** The entries 1 to 6 and 8 rest on our pages, which were read by AI agents and by no human expert. One of these agents also read a draft of this list and found two errors in it (in 8 and 9, and a page number) and an earlier answer to 5. They are corrected here. It read the changed entries 3, 5, 6, 8, 9 and the summary again. The quotations were read in the texts on 16 December 2026. For "first answer" we used the Notebook and one or two web searches for each question, so an earlier answer may exist.
