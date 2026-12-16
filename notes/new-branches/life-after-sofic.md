# How do we study infinite groups that cannot be approximated?

Programme F, 2026-12-16. Main open question: `kernel-dimensions-pass-to-limits-of-groups`. Names in `code` are pages in `research/`.

## For a curious person

A group is a collection of moves that can be combined and undone. For a long time one method served for almost everything: replace the infinite group by a finite imitation, count there, and carry the answer back. In 2026 groups were found for which no finite imitation exists. The method is gone for them. What is left?

Think of weighing something you cannot take apart. An infinite group cannot be counted, but it can still be *weighed*. Every group, imitable or not, acts on its own space of square-summable functions, and there one can say "this part is one third of the whole". That scale needs no finite model. It is the best tool we have left, and it already does real work: this year it settled the old Kervaire–Laudenbach conjecture about equations, for all groups.

What is lost is arithmetic. A finite model consists of whole numbers, and whole numbers obey laws of their own: a whole number that is not zero is at least 1 in size. An infinite group need not obey such laws. Example: a finite square table of whole numbers can never turn a list of numbers, not all zero, into exactly half of itself. Over some infinite groups such a table exists; this is proved on the page `integral-matrices-can-have-eigenvalue-one-over-p`.

**So: an argument that only weighs, and weighs in a way that every infinite group allows, still works for all groups. An argument that needs whole numbers, or needs the group to look like finite tables, can break.**

## For an expert

**The test.** Every group has a finite von Neumann algebra with a faithful trace. So a theorem holds for all groups if it has a proof that works in *every* finite von Neumann algebra with a faithful trace, and not only in those that embed in an ultraproduct of matrix algebras. This can be checked line by line. It is a sufficient condition: a theorem that fails the test in its known proof may still be true for another reason.

A finite model supplies four different things. For each "theorem for sofic groups" ask which one its proof uses.

| A finite model gives | Has every group got it? |
|---|---|
| **Dimension**: a faithful trace, so ranks of matrices | Yes, from its von Neumann algebra |
| **Arithmetic**: an integer matrix has an integer determinant, so its size and its divisibility by `p` are linked | No. There is a trace over the real numbers, but none over `F_p`, and nothing links them |
| **Counting**: finitely many configurations | No |
| **Uniformity**: bounds that do not depend on the model | Unknown. This is the main question |

### The list, with the fate of each theorem

| Known for sofic groups | Uses | Today, for all groups |
|---|---|---|
| Nonsingular equations have solutions in a larger group (Kervaire–Laudenbach, Howie) | dimension | **True.** OpenAI, 24 September and 5 October 2026. The trace of the group's own algebra replaces the matrices |
| `ab = 1` implies `ba = 1` in characteristic 0 | dimension | **True.** Kaplansky |
| `ab = 1` implies `ba = 1` in characteristic `p` | dimension over `F_p` | **False.** OpenAI; Jaikin-Zapirain; Mghirbi–Douglas: `direct-finiteness-fails-in-every-positive-char` |
| Determinants of integral matrices are at least 1 (Lück) | arithmetic | **False.** OpenAI, 23 September 2026: `determinant-conjecture-counterexample-exists` |
| Eigenvalues of integral matrices are algebraic integers (Thom) | arithmetic | **False.** `integral-matrices-can-have-eigenvalue-one-over-p` |
| `L^2`-Betti numbers are seen by the homology of coverings (known for residually finite groups only, by Lück) | arithmetic, uniformity | **False** as a general rule: `vanishing-homology-in-all-covers-positive-l2-betti` |
| Injective cellular automata are surjective (Gottschalk) | counting | **False**, because direct finiteness fails in characteristic `p`. Not pursued further here |
| Bernoulli shifts have Rokhlin entropy equal to base entropy | counting | **False.** `tester-host-has-zero-rokhlin-entropy` |
| Bernoulli shifts of different base entropy differ | counting | **False.** Peter Burton, October 2026: `burton-group-has-all-bernoulli-shifts-isomorphic` |
| Eigenvalues are algebraic numbers; conjugate ones have equal multiplicity | arithmetic | **Open** |
| Kernel dimensions pass to limits of groups (Lück approximation) | arithmetic, for uniformity | **Open.** True when the limit is virtually locally indicable, whatever the approximants are (Jaikin-Zapirain and López-Álvarez), and at typical limits: `kernel-dims-converge-at-free-and-typical-groups` |

**Failure does not begin exactly at the sofic groups.** The Kun–Thom wreath products are not sofic (https://arxiv.org/abs/2608.06222). By proofs in this repository their group rings are nevertheless stably finite over every field (`kun-thom-wreath-stably-finite`) and they are surjunctive (`surjunctive-nonsofic-group-exists`). So each false theorem has its own class of groups for which it holds, and none of these classes is understood.

**Traces alone are not enough.** Matrices of all sizes satisfy trace inequalities that fail in some finite von Neumann algebras. A proof that uses such an inequality fails the test, although it speaks only about traces.

### The tools that remain

"2V" is Brin's group, "the lamp group" is the one in `lamp-rooms-group-has-no-matrix-imitation`. The statements that neither can be imitated are proposed proofs, reviewed only by AI agents. "Next" is a question, not a result.

| Tool | What it tells us today | Next |
|---|---|---|
| Its own algebra with a trace | The centre of the lamp group contains the sign change `c`, so its algebra splits into two halves of weight 1/2. The half with `c = -1` has no matrix models | Which numbers are weights of kernels over the lamp group? |
| What it acts on | 2V: every action on a cube complex, in particular on a tree, has bounded orbits (`brin-thompson-2v-has-property-fw`, a proposed proof) | A space on which 2V acts and which explains why copying is cheap there |
| What it contains | 2V contains every finitely generated right-angled Artin group (Salo, https://arxiv.org/abs/2103.06663) | Does it contain a finite-index subgroup of every braid group? (`braid-groups-virtually-embed-in-brin-thompson-2v`, open) |
| Its shadow (programme B): the largest quotient that can be imitated | 2V is simple, so its shadow is trivial. In the shadow of the lamp group the sign change `c` is gone | Is `c` the only thing that is lost? |
| Its neighbours: groups that agree with it on a finite piece | 2V is finitely presented and simple, so it has no neighbours except itself, and approximation holds there for a trivial reason | The same for the lamp group: do kernel dimensions converge to those of the lamp group? |
| Simpler infinite groups instead of finite ones (programme D) | Every group is imitated by itself, so the question is always "by which others?" | Can 2V be imitated by copies of the lamp group? |
| The price of copying (programme A) | It measures how cheaply one move can act in many places, the mechanism behind both groups | A price that decides which theorems of the list fail |

## Three open problems

1. **Do kernel dimensions pass to limits of all groups?** (`kernel-dimensions-pass-to-limits-of-groups`)
2. **Which numbers are eigenvalues of integral matrices over groups?** All algebraic numbers occur. Does a transcendental number occur? Dodziuk, Linnell, Mathai, Schick and Yates conjecture that it does not.
3. **Is there a torsion-free group with an integral matrix that has the eigenvalue 1/p?** The present construction needs elements of finite order.

## Who can use this

- *Topologists:* `L^2`-Betti numbers of a space can be positive although no covering has homology in that degree. A computation with finite coverings needs a hypothesis on the fundamental group.
- *Operator algebraists:* an integral matrix that is the identity modulo `p` can have a kernel. This gives a test: a group with such a matrix is not sofic.
- *People who compute spectra on infinite networks:* rounding arguments based on integer determinants are not safe on every Cayley graph.

## Attempts

- Breaking kernel dimensions with the eigenvalues `1/p^k`: see the section Attempts of `integral-matrices-can-have-eigenvalue-one-over-p`.
- Cellular automata with infinite alphabets: stopped by a safety filter on 2026-12-16, not continued.
