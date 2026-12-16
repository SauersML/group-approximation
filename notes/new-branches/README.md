# New branches

Short invitations to new questions that came out of this project.

| File | What it is |
|---|---|
| [small-quantum-games.md](small-quantum-games.md) | How many yes/no questions does infinity need? The smallest game in which infinitely much entanglement beats every finite amount has 5, 6, 7 or 8 questions (a theorem of Gao, Yu and Zhi). With 2035 questions there is one that is written down, with a number for the margin. Which questions have to be asked together? |
| [price.pdf](price.pdf), [price.tex](price.tex), [corners.tex](corners.tex) | **The price of copying.** How many letters does a group need to do the same thing in N places at once? Two pages with pictures: the question, why some spaces force a price, why cheap copies matter for imitation by matrices, and five open questions |
| [cheap-copies.pdf](cheap-copies.pdf), [cheap-copies.tex](cheap-copies.tex) | **Whoever can copy too cheaply cannot be imitated.** The general theorem behind the short proof: rooms that can be exchanged with a whole half, and copies in N rooms for far fewer than sqrt(N) moves, exclude every imitation by finite matrices. With Brin's group 2V as an example, in every notion of small. Five pages; it needs the paper [lamps.tex](../short-proof/lamps.tex), version 11. Not peer reviewed, and the general theorem is not in Lean. Three AI agents read an earlier version line by line; one has read the proof that is new since then; no human expert has |
| [degrees-of-approximability.md](degrees-of-approximability.md) | If finite things cannot imitate a group, what else is needed? |
| [the-wall-at-exponent-two.md](the-wall-at-exponent-two.md) | When can one program solve the word problem for all groups of a kind? |
| [two-floor-plans.md](two-floor-plans.md), [picture](two-floor-plans.svg) | Two finite floor plans look the same from inside. Is there one finite building that fits both, up to a few mistakes? For streets yes, for square tiles open; a yes would make simple groups of Burger and Mozes sofic |
| [one-group-for-a-whole-class.md](one-group-for-a-whole-class.md) | Which classes of groups fit into one finitely presented simple group? |
| [shadow-of-a-group.md](shadow-of-a-group.md) | What is left of a group when only finite models look at it, and which parts can hide? |
| [typical-groups.md](typical-groups.md) | **All or nothing: what a random quotient still remembers.** Take a torsion-free hyperbolic group that is not cyclic, and any kind of target: finite groups, groups of matrices, anything. Either maps to such targets tell all its elements apart, or, with almost as many random relations as the group can bear, the typical result is infinite and has no nontrivial map to any such target |
| [last-map.md](last-map.md) | **When does the last map die?** Take a free group and add random relations. After how many does it lose its last nontrivial map to finite groups, to matrices, or to the symmetries of a surface? One number, a dimension known from learning theory, gives an upper bound for every kind of target |
| [only-two-reasons.md](only-two-reasons.md) | Why can a group not be imitated by finite things? One number, the forcing constant, and three known reasons |
| [twisted-laplacians.md](twisted-laplacians.md) | How much energy does a mistake cost? Matrices that almost obey the laws of a group act on it like a magnetic field, and the lowest energies tell whether they can be repaired |
| [what-genus-2-has-that-genus-3-lacks.md](what-genus-2-has-that-genus-3-lacks.md) | Do finite coverings of a surface show every finite picture of its mapping class group? Yes for at most two holes (from the torus a point must be removed), open from three on. With a picture: why a spiral settles the sphere, a half turn settles two holes, and the middle hole stops both |
| [how-many-sheets-open-a-spiral.md](how-many-sheets-open-a-spiral.md), [picture](how-many-sheets-open-a-spiral.svg) | How many copies of a surface does it take to pull a loop apart? For a spiral with a hole in every ring two are enough, however many turns it has. Count the corners of the regions to see when two are enough. And a part of a loop can be harder than the whole |
| [laws-of-finiteness.md](laws-of-finiteness.md) | Which laws do finite systems obey that some infinite groups break, and can they be listed? |
| [the-smallest-table.md](the-smallest-table.md) | How large is the smallest multiplication table that needs a group which finite things cannot imitate? Between 13 and 144 cells |
| [forced-without-a-formula.md](forced-without-a-formula.md) | **Forced, but no fixed formula.** Fourteen equations between matrices determine an unknown in every finite size, but no fixed expression gives it, and in infinite size it is not determined |
| [escher-staircase.md](escher-staircase.md), [picture](escher-staircase.svg) | **How few rises can pay for all the falls?** On Escher's staircase one always walks down and still comes back. For some groups finite worlds come as close to this as one likes, for others not: a town with three streets at each crossing and no U-turns needs more than 1 rise for 11 falls |
| [ten-questions.md](ten-questions.md) | Ten questions a stranger could start on tomorrow, each with a first step |
| [tidy-walks.md](tidy-walks.md), [picture](tidy-walk.svg) | How tidy can a walk through an infinite group be? One visits every element once, with short steps. With a finite presentation and one end one never has to come back more than half way; in general there is no bound at all. And there are groups with arbitrarily deep dead ends for every choice of generators |
| [few-questions-few-equations.md](few-questions-few-equations.md) | How short is a list of equations that only infinity can solve? 232 equations are enough, and three and four questions are enough for a game |
| [life-after-sofic.md](life-after-sofic.md) | How do we study infinite groups that cannot be approximated? |
| [tables-that-matrices-cannot-learn.md](tables-that-matrices-cannot-learn.md) | What does a multiplication table cost if the size of the matrices is free? Some finite tables need large blocks, however many small ones are used, and some infinite groups have a list of questions with an error at every size |
| [higman-theorems-that-keep-a-property.md](higman-theorems-that-keep-a-property.md) | **When does a property survive Higman's embedding?** It survives if it survives on trees or in layers. One table: yes, no, open; and the two open cases we like most |
| [what-finite-models-were-for.md](what-finite-models-were-for.md) | What were finite models needed for? One table: true for every group, false in general, still open |

## The price of copying

**Status.** The theorems were proved in this project in December 2026. One AI agent has checked each proof; no human expert has. One AI reader compared two drafts of the two pages with the sources, and the AI agent who proved the results on geometry read its own parts. Their corrections are in, and nobody has read the final wording since. That Thompson's group V can be imitated is taken from a [preprint](https://arxiv.org/abs/2610.25415).

**Two meanings of price.** On page 1 (except its last sentence), in the recipe and in question 3 one move is copied, and all letters of the group count. From "The other half is a paradox" on, and at the starred marks on the ruler, all moves of a room are copied at once. Then the copies lie in the room itself, and only the room's own letters count.

**The price belongs to a room inside a given group**, not to the moves of the room alone. The same room can be expensive to copy in one group and almost free in a larger one. Only the price in the best possible group around the room belongs to the moves of the room alone (question 2).

| In the story | Page with the exact statement |
|---|---|
| Three worlds: at least N in cube complexes, at least the square root of N in spaces that are flat or saddle-shaped, both nowhere positively curved and without holes | [drift-bounds-the-price-of-separate-copies](../../research/drift-bounds-the-price-of-separate-copies.md). For all moves of a room at once: [geometry-forces-a-price-for-copying-groups](../../research/geometry-forces-a-price-for-copying-groups.md) |
| V pays about N for one move like s | [local-similarity-groups-pay-linear-copying-cost](../../research/local-similarity-groups-pay-linear-copying-cost.md), [drift-bounds-the-price-of-separate-copies](../../research/drift-bounds-the-price-of-separate-copies.md) |
| The recipe, and prices with exponent log m / log d | [copying-prices-log-m-over-log-d-occur](../../research/copying-prices-log-m-over-log-d-occur.md) |
| Every fraction from 0 to 1 is an exponent, if all moves of a room are copied | [every-rational-copying-exponent-in-0-1-occurs](../../research/every-rational-copying-exponent-in-0-1-occurs.md) |
| Every fraction above 1 is an exponent too, and so is log₂ 3, if all moves of a room are copied | [copying-exponents-above-one-occur](../../research/copying-exponents-above-one-occur.md) |
| Question 2: in the best larger group the price can be bounded, of the order N (Thompson's group V), or infinite | [intrinsic-copying-price-of-a-group](../../research/intrinsic-copying-price-of-a-group.md) |
| Question 2: in the best larger group the price can be of the order N^(1/d), for every d = 1, 2, 3, ... | [copying-price-n-to-the-1-over-d](../../research/copying-price-n-to-the-1-over-d.md) |
| V pays N and 2V about log N, if all moves of a room are copied | [exact-copying-prices-of-v-and-2v](../../research/exact-copying-prices-of-v-and-2v.md) |
| Prices multiply; groups of matrices cannot copy a room many times | [copying-prices-multiply](../../research/copying-prices-multiply.md) |
| The theorem: the paradox, and one time fewer than the square root of N | [one-mirrored-cheap-copy-excludes-matrix-models](../../research/one-mirrored-cheap-copy-excludes-matrix-models.md) |
| The two square roots of N have one source: one inequality, for flat spaces (Hilbert spaces) of any dimension, if all moves of a room are copied and its group has finite abelianization. Saddle-shaped spaces are not covered and have their own proof | [one-inequality-behind-both-copying-borders](../../research/one-inequality-behind-both-copying-borders.md) |
| Area-preserving moves from 2V, with a map that doubles all areas, copy cheaply and can be imitated | [cheap-copying-one-way-in-a-sofic-group](../../research/cheap-copying-one-way-in-a-sofic-group.md) |
| Another group with cheap copies that can be imitated: every orbit looks like Z^d, d ≥ 3, and N copies cost about N^(1/d) letters, for large d far below the square root of N. "About" means up to a factor N^ε, for any ε > 0 chosen beforehand | [full-groups-of-zd-copy-for-the-d-th-root-of-n](../../research/full-groups-of-zd-copy-for-the-d-th-root-of-n.md) |
| Question 4: N copies of a tame group inside itself cost at least the square root of N of its letters, if its moves do not all commute and its abelianization is finite. Whether they can cost far less than N is open and not continued here | [proper-actions-make-every-copying-expensive](../../research/proper-actions-make-every-copying-expensive.md). The first proof, for copies made with one zoom: [haagerup-groups-pay-sqrt-n-for-copies](../../research/haagerup-groups-pay-sqrt-n-for-copies.md) |
| For question 4: cheap copies in amenable groups when all letters of the group count, or when not all moves of the room are copied | [cheap-disjoint-copies-in-amenable-groups](../../research/cheap-disjoint-copies-in-amenable-groups.md) |
| For question 4: many classical groups cannot copy themselves inside themselves at all, and some amenable groups can. In full groups of minimal homeomorphisms such copies, made by conjugation, cost at least a constant times N if the copied subgroup is large enough | [inner-copying-prices-of-classical-groups](../../research/inner-copying-prices-of-classical-groups.md) |
| The group of signed lamps (a proposed proof) | [lamps.pdf](../short-proof/lamps.pdf) |
| The same proof with shuffles only, without lamps and without a sign (a proposed proof) | [shuffles-only.md](../short-proof/shuffles-only.md) |

**Who could use it**

- *Group theory:* a test for groups that finite tables cannot imitate. It asks for one formula, not for a new proof. The paradox comes for free if the copied group consists of all moves inside the room and the copies are made in disjoint parts of it.
- *Operator algebras:* the von Neumann algebra of a countable group embeds in an ultrapower of the hyperfinite II₁ factor, respecting the trace, exactly when the group is hyperlinear (Kirchberg, Rădulescu, Ozawa; see [Pestov's guide](https://arxiv.org/abs/0804.3968), Theorem 8.5). So every group with both the paradox and cheap copies gives an algebra that does not embed.
- *Quantum information:* 2V has a finite presentation. So there is a finite list of equations between unitary operators with a faithful solution in infinite dimension, while in every finite dimension even near-solutions are close to trivial, on average over the space. The [exact statement](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md) is also proved in Lean.
- *Parallel computing:* the price compares one shared instruction with N separate ones. So far this is a way to think, not an application.

**What was known**

- Commuting copies of a subgroup are a classical tool. Burago, Ivanov and Polterovich (Conjugation-invariant norms on groups of geometric origin, 2008) use them to bound norms on groups. There the number of copies matters, and not what they cost.
- Counting letters for maps with disjoint supports is an old method too. Calegari and Freedman ([Distortion in transformation groups](https://arxiv.org/abs/math/0509701), 2006) and Le Roux and Mann ([Strong distortion in transformation groups](https://arxiv.org/abs/1610.06720)) put infinitely many different maps into disjoint places at once and recover each one with a short commutator. So they get many different things cheaply out of one letter. In the parts that we read there is no price for N copies of the same map.
- Fournier-Facio, Sauer and Schesler ([arXiv:2610.09524](https://arxiv.org/abs/2610.09524)) prove that Brin's groups nV are not hyperlinear for large n.
- In a few web searches and in this repository (16 December 2026) we found no earlier definition of this price. We read excerpts only, so this is not a claim of priority.

Groups of matrices can be imitated by a classical theorem of Malcev: a finitely generated group of matrices over a field has enough finite quotients. More prices are in the [table for classical groups](../../research/artifacts/copying-price-table-2026-12-16.md), with proofs in [copying-prices-of-some-classical-groups](../../research/copying-prices-of-some-classical-groups.md) and [inner-copying-prices-of-classical-groups](../../research/inner-copying-prices-of-classical-groups.md).

**Earlier work.** Making many copies at once with few letters is a classical trick for homeomorphisms and permutations. F. Le Roux and K. Mann ([Strong distortion in transformation groups](https://arxiv.org/abs/1610.06720), Bull. London Math. Soc. 50, 2018, Construction 2.3) trace it to G. M. Fisher (1960), F. Galvin (1995), and D. Calegari and M. H. Freedman ([Distortion in transformation groups](https://arxiv.org/abs/math/0509701), Geom. Topol. 10, 2006). What they do with it is said under "What was known". We found no earlier study of the price of N copies as a function of N.
