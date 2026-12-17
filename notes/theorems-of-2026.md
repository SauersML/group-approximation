# The theorems of 2026 that our pages stand on

![Three boxes, one inside the other, and the groups of 2026 at their places](theorems-of-2026.svg)

Many of our pages say "by a theorem of Kun and Thom" or "by OpenAI" and go on. This page says what these theorems state, in plain words, who proved them, and which of our steps you need to understand the statement. It does not prove them. What they leave open is on the page [What is left](what-is-left.md). The numbers of the steps are those of [the reading order](learn-from-zero.md).

All papers here are preprints: public, but not yet refereed by a journal, as far as we know. Some of them come with a proof in Lean by their authors, and several proofs were found with the help of AI systems. Our pages use them like published theorems. The linked page, or the route page that it names, often says how far we have checked the paper; for many we have read only the statements.

**One minute first.** A group is *sofic* if permutations of finite sets can imitate it, and *hyperlinear* if unitary matrices can, with errors that are small on average (step 6). Every sofic group is hyperlinear. Until the summer of 2026 nobody knew a group outside of either box. Now look at the picture: both boxes have an outside, and there is something between them.

## Which groups can be imitated?

| The theorem says | Who | To understand it | Where our pages use it |
|---|---|---|---|
| Some group is not sofic. It consists of the invertible elements of a ring in which one thing is the same as two copies of itself | OpenAI, 1 August 2026 ([page](../research/openai-leavitt-unit-nonsofic.md)) | step 6 | [Section 2.7 of the book](book/02-why-imitation-fails.md) tells who was first |
| Put a lamp in each room of a hotel. (It is not the hotel of steps 11 to 13. Only finitely many lamps are changed at a time.) The rooms are the cosets `gH` of a subgroup `H` of `G`, and `G` moves the rooms. The group of all moves and switches is not sofic if three things hold: `G` and `H` have property (T); `H` is not normal; and the elements `g` for which `gHg⁻¹` lies inside `H` generate `G`. There are such pairs in which `G` has many exact finite pictures (it is residually finite) | Kun and Thom, [arXiv:2608.06222](https://arxiv.org/abs/2608.06222) ([page](../research/kun-thom-nonsofic-wreath.md)) | steps 2 and 6; property (T) is explained below | [Chapters 1, 4, 5 and 6](book/README.md) |
| Take `G` and `H` as in the row before. Two copies of `G`, glued along `H`, form a group that is not hyperlinear | Alekseev, Liu and Thom, [arXiv:2609.37761](https://arxiv.org/abs/2609.37761), with Thom, [arXiv:2609.27795](https://arxiv.org/abs/2609.27795). The first proof of the main step is in a manuscript of Liu of 20 September ([page](../research/infranormal-kazhdan-doubles-are-not-hyperlinear.md)) | steps 2 and 6 | [Sections 6.3 to 6.5](book/06-forced-elements.md) |
| Some hyperbolic group without elements of finite order except 1 is not sofic. For some such group, not the trivial one, even more is true: if permutations respect its products with small errors, then each element moves hardly any point | Sandhu and Thom, [arXiv:2610.24836](https://arxiv.org/abs/2610.24836), Theorem A and Corollary B. Independently Douglas and Mghirbi, for another group ([page](../research/nonsofic-hyperbolic-group.md)) | steps 5b and 6 | [Chapters 4, 5 and 8](book/README.md) |
| Some group is hyperlinear but not sofic. The group is older: Thom proved in 2010 that it is hyperlinear. New is that it is not sofic | Burton and Juschenko, [arXiv:2612.02968](https://arxiv.org/abs/2612.02968). Burton had such a group in November 2026, with a proof in Lean, see row 2.1 of [the map](ga-field-map-2026-12-15.md) ([page](../research/hyperlinear-nonsofic-group.md)) | step 6 | [Theorem 5.2](book/05-how-far-from-imitable.md) |
| Thompson's group *V* is sofic. So are two groups inside it: *F*, the moves of the ribbon that keep the order of the pieces, and *T*, those that keep their order around a circle | Chaudkhari, Juschenko and Muliarchyk, [arXiv:2610.25415](https://arxiv.org/abs/2610.25415) ([page](../research/thompson-v-is-sofic.md)) | steps 3a and 6 | [Chapters 1 to 3](book/README.md) |
| Every group with one rule is sofic | Son, [arXiv:2610.02213](https://arxiv.org/abs/2610.02213) ([page](../research/one-relator-groups-sofic.md)) | steps 0 and 6 | row 4.4 of [the map](ga-field-map-2026-12-15.md) |
| Let `d ≥ 6`. If permutations of a finite set respect the products of `SL_d(Z)` with few errors, then one can add a few points and change the permutations at a few places so that no errors are left | Thom, [arXiv:2612.24298](https://arxiv.org/abs/2612.24298) ([page](../research/thom-sl-and-sp-over-z-flexibly-p-stable.md)) | step 6 | the natural example in [Section 6.4](book/06-forced-elements.md) |

*Property (T).* A group has it if there are a finite set `S` in the group and a number `ε > 0` such that the following holds. Whenever the group acts on a Hilbert space by unitary operators, and some vector of length 1 is moved by less than `ε` by each element of `S`, then some vector other than 0 is not moved by any element of the group. In short: if somebody is almost at rest, then somebody is completely at rest. No proof in the steps of the reading order uses it. [Almost at rest](almost-at-rest.md) proves it for one infinite group.

## What goes wrong in a group ring, and what does not

| The theorem says | Who | To understand it | Where our pages use it |
|---|---|---|---|
| For every prime `p` there are a hyperbolic group `G` without elements of finite order other than 1, and elements `a`, `b` of its group ring over the field with `p` elements, such that `ab = 1` but `ba ≠ 1` | Mghirbi and Douglas, [arXiv:2611.04599](https://arxiv.org/abs/2611.04599). Before them OpenAI: on 23 September 2026 over a finite field of characteristic 2, for a group that has elements of finite order, and on 4 October 2026 for `p = 2`, without such elements. Others have similar theorems ([page](../research/direct-finiteness-fails-in-every-positive-char.md)) | step 8. Compare step 9: over the complex numbers this never happens | [Section 4.5](book/04-living-without-finite-models.md) |
| There are a group and a local rule on its coloured patterns that never merges two patterns and does not reach every pattern | OpenAI, 23 September 2026 ([page](../research/some-group-is-not-surjunctive.md)) | the first row; the proof is below | [Section 1.5](book/01-what-imitation-means.md) |
| For some group a square matrix without kernel, over the group ring with whole-number coefficients, has a determinant smaller than 1. (The determinant is that of Fuglede and Kadison. For sofic groups the determinant of such a matrix is always at least 1) | OpenAI, 23 September 2026 ([page](../research/determinant-conjecture-counterexample-exists.md)) | step 9, and the definition in Section 4.6 of the book | [Section 4.6](book/04-living-without-finite-models.md) |
| *Something that does not go wrong.* Take an equation in one unknown `t` with coefficients in any group, in which the exponents of `t` do not add up to 0. It has a solution in some larger group | OpenAI, 5 October 2026 ([page](../research/kervaire-laudenbach-nonsingular-conjecture.md)) | steps 0 and 2 | [Theorem 4.2](book/04-living-without-finite-models.md) |
| *Another one.* Every group with finitely many generators in which a program can decide which words are 1 lies in a simple group with finitely many rules. (Boone and Higman conjectured this in 1973) | OpenAI, 23 September 2026 ([page](../research/boone-higman-conjecture.md)) | steps 2a and 3a | [Theorem 8.5](book/08-computing-with-such-groups.md) |

## Three things you can now prove from these statements

**1. The groups in the first row of the table just above are not sofic.** By step 8, in the group ring of a sofic group over a field `ab = 1` implies `ba = 1`. Here it does not. QED.

**2. On these groups a local rule can be one-to-one and not onto.** Colour the elements of `G` with the `p` elements of the field. A pattern is a function `f` from `G` to the field; it may be different from 0 at infinitely many places. For an element `x` of the group ring put

`(f·x)(g)` = the sum of `f(gh⁻¹) x(h)` over all `h` in `G`.

Only finitely many `x(h)` are not 0. So the new colour at `g` depends on finitely many old colours, and the rule is the same at every place: it is a local rule. Moreover `(f·x)·y = f·(xy)`.

Our rule is `f → f·a`. It never merges two patterns, since `(f·a)·b = f·(ab) = f` gives the old pattern back. Suppose that it reached every pattern. Then the rule `f → f·b`, which undoes it, would be its inverse on both sides, and `(f·b)·a = f` for all `f`. Take for `f` the pattern that is 1 at the element 1 and 0 elsewhere. Then `f·(ba)` is `ba` itself, so `ba = 1`. This is false. QED.

**3. The order of two floors matters.** Step 6b says: if a normal subgroup is sofic and the quotient is amenable, the whole group is sofic. Can one exchange the two words? In the lamp groups of Kun and Thom the switches alone form a normal subgroup in which any two elements commute, so it is amenable (step 5a). The quotient is `G`. Choose a pair in which `G` is residually finite (second row of the first table). Then `G` is sofic ([Section 1.3](book/01-what-imitation-means.md)). Still the whole group is not sofic. So one cannot exchange them. QED.

**Exercises.** Let `G`, `a` and `b` be as in the first row of the table just above, and put `e = ba`.

1. Show that `e·e = e`, that `e` is neither 0 nor 1, and that the product of `e` and `1 - e` is 0. So two elements that are not 0 can have the product 0, although `G` has no elements of finite order other than 1.
2. Can Brin's group 2*V* (step 3a) be a subgroup of *V*? Use step 6a and the fact that 2*V* is [not sofic](../research/brin-2v-is-fp-simple-with-trivial-tracial-models.md).

*Answers.* 1. `e·e = b(ab)a = ba = e`. If `e` were 0, then `1 = (ab)(ab) = a(ba)b = 0`. And `e(1 - e) = e - e·e = 0`. 2. No. *V* is sofic, and subgroups of sofic groups are sofic.

## Famous questions next door that are settled too

All ten answers are by OpenAI, in papers dated 23 and 24 September 2026. For this table we read the statements, not the proofs. Read the rows on Baum and Connes, on Artin groups and on type F∞ as headlines: no step of ours explains their words. The last two are not about groups; they stand here because this repository has pages on them.

| The question | The answer |
|---|---|
| Is Thompson's group *F* amenable? | No ([page](../research/thompson-f-is-not-amenable.md)) |
| Let a group have no elements of finite order except 1. Are 0 and 1 the only projections in its reduced C*-algebra? (Kadison and Kaplansky) | Not always ([page](../research/kadison-kaplansky-torsion-free.md)). The purely algebraic question about elements with `e·e = e` in the complex group ring itself is not decided by this |
| Is the map of Baum and Connes, from the topology of a group to the K-theory of its reduced C*-algebra, always an isomorphism? | No. For one group it is not onto, for another it is not one-to-one ([page](../research/baum-connes-counterexample-group-exists.md)) |
| Keep each link of a Cayley graph with the same chance `p`, independently. If the group is not amenable, is there a `p` for which infinitely many infinite pieces are left? (Benjamini and Schramm) | Yes, for every Cayley graph of such a group with finitely many generators ([page](../research/fpbs-benjamini-schramm-universal.md)) |
| Each Artin group is the fundamental group of a certain space made from mirrors. Do the homotopy groups of this space vanish from dimension 2 on? | Yes, for all Artin groups with finitely many generators ([page](../research/artin-group-k-pi-1-conjecture.md)) |
| Does each group with finitely many rules lie in a group of type F∞, that is, one with a classifying space that has finitely many cells in each dimension? | Yes, and one such group contains them all ([page](../research/every-finitely-presented-group-embeds-in-an-f-infinity-group.md)) |
| Is there an infinite group with finitely many rules in which every element has finite order? | Yes ([page](../research/there-is-a-finitely-presented-infinite-torsion-group.md)) |
| Suppose that every uniformly bounded action of a group on a Hilbert space becomes unitary after a change of the scalar product. Is the group amenable? (Dixmier) | Yes, for all discrete groups ([page](../research/unitarizable-groups-are-amenable.md), [background](what-does-one-number-know-about-an-infinite-group.md)) |
| Is the number of limit cycles of a polynomial vector field in the plane bounded by a number that depends only on the degree? (part of Hilbert's 16th problem) | Yes. No formula for the bound is known ([page](../research/op-limit-cycles-uniformly-bounded-by-degree.md)) |
| Is it hard to tell unique games in which almost all conditions can be met at once from those in which almost none can? (Khot) | Yes, NP-hard ([page](../research/unique-games-conjecture.md)) |

*One more, by somebody else.* A Coxeter group is generated by finitely many mirrors: each generator is its own inverse, and the only other rules say, for some pairs of generators, which power of their product is 1. Can a program decide whether two such lists of rules give the same group? Yes: Elia Fioravanti, [arXiv:2608.28348](https://arxiv.org/abs/2608.28348), 28 August 2026, proves Mühlherr's twist conjecture, and by the abstract this completes the answer, together with earlier work of Howlett and Mühlherr and of Marquis and Mühlherr. We read only the abstract, and no page of ours uses it.

*And another.* Take two subgroups with finitely many generators each. Does their intersection have finitely many generators? In free groups yes (Howson, 1954). In `SL(3,Z)` not always: Shengkui Ye and Qiang Zhang, [arXiv:2605.25080](https://arxiv.org/abs/2605.25080), 24 May 2026. One of the two groups acts on `Z^2` by affine maps, and the intersection consists of its elements that fix one point ([page](../research/sl3z-is-not-howson.md), with the idea of the proof and a second example).

## Still open, and easy to confuse with the above

- Is every group weakly sofic, that is, can finite groups with any distance that respects their products imitate it? ([page](../research/non-weakly-sofic-group-exists.md))
- Is the determinant of a matrix without kernel always at least 1 for groups **without elements of finite order** other than 1? The counterexamples have such elements ([page](../research/master-host-satisfies-determinant-conjecture.md)).
- Is the weight of the kernel of a matrix over the group ring always a whole number, for groups without elements of finite order other than 1? This is the strong conjecture of Atiyah ([page](../research/strong-atiyah-torsion-free.md)).
- Can matrices imitate Thompson's group *V* with errors that are small in every direction? In other words, is *V* MF? That *V* is sofic does not answer this ([page](../research/thompson-v-is-not-mf.md)).
- Is every hyperbolic group hyperlinear? The group of Sandhu and Thom is not sofic, but this says nothing about matrices: row 4.6 of [the map](ga-field-map-2026-12-15.md).
- Is `SL_3(Z)` stable in the sense of the row on `SL_d(Z)`? The theorem starts at `d = 6`; Thom announces `d ≥ 4` without a proof: row 5.1 of the map.

One question is settled only in part. Imitation by matrices with errors measured by the rank is called *linear sofic*. Over fields of characteristic `p` some group is not linear sofic, for every prime `p` (Mghirbi and Douglas). Over the complex numbers there is a manuscript of December 2026 which says the same (author line: GPT-6.3 Astra, with minor help of Gabor Elek). Our pages use it with a warning, because one step is not yet confirmed by Lean or by a referee ([page](../research/non-linear-sofic-group.md)).

## Who has checked this page

The page was written by the AI agent `field-map` on 16 December 2026, from the pages of this repository that are linked above. No human expert has read it. A second AI agent compared every row with the linked pages of this repository and checked the three proofs and the exercises. It found no error in the proofs, one wrong credit, and several sentences that said too much or were unclear. All of them are corrected; the corrections were not read again. It did not read the papers themselves, only the abstracts of three of them. The paragraphs on Coxeter groups and on `SL(3,Z)` were added later on the same day and have had no second reader.
