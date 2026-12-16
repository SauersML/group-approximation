# Which classes of groups are safe?

Since the summer of 2026 we know groups that are not sofic, not hyperlinear, not MF. So for every well-known class of groups there is now a real question: are all its members fine, or does the class contain a bad one? This page is one table of answers, with a source for each, and then five open cells that sit close to the border.

*Sofic*: every finite piece of the group can be imitated by permutations of a finite set, up to a small share of errors. *Hyperlinear*: the same with unitary matrices and errors measured on average. *MF*: the same with unitary matrices and errors measured in the operator norm. Sofic groups are hyperlinear ([Pestov's guide](https://arxiv.org/abs/0804.3968)). MF neither follows from the other two nor implies them ([all combinations](../research/sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions.md)).

Checked on 16 December 2026. A second page sorts the properties by the reason for the answer and says where an obstacle is known: [what else can a group be that finite systems cannot imitate?](which-properties-can-a-bad-group-have.md)

## How to read the table

- **all**: every countable group in the class has the property.
- **some are not**: the class contains a group without it.
- **open**: the source says that the question is open.
- *no answer found*: we searched this repository, arXiv and the web, a few searches each, and found neither an answer nor a place that asks. It may be known.
- *not checked*: we did not look.

*LEF* means that every finite piece of the group embeds, with its products, in a finite group.

Links go to pages of this repository, which name the original authors, or to arXiv. Most of the results of 2026 are preprints. "Reviewed by AI agents" means that no human expert has read the proof yet.

## The table

### Safe in all three columns

| Class | sofic | hyperlinear | MF | Why |
|---|---|---|---|---|
| Amenable; so also nilpotent, solvable, elementary amenable, locally finite ([why](small-edges.md)) | all | all | all | Sofic: [Elek and Szabó](../research/elek-szabo-sofic-permanence.md). MF: [Tikuisis, White and Winter](../research/amenable-implies-operator-mf.md) |
| Residually finite, locally residually finite, LEF | all | all | all | [Finite quotients of finite pieces](../research/lef-implies-operator-mf.md) |
| Linear over a field | all | all | all | [Malcev](../research/finitely-generated-linear-groups-are-residually-finite.md): finitely generated ones are residually finite ([proof](shadow-mod-p.md)) |
| Residually nilpotent | all | all | all | [They are LEF](../research/residually-nilpotent-implies-lef.md) |
| Free-by-cyclic, the free kernel of any rank | all | all | all | Finitely generated ones are conjugacy separable, so residually finite: Dahmani, Hughes, Kudlinska and Touikan, [arXiv:2509.22346](https://arxiv.org/abs/2509.22346), preprint. For sofic, Elek and Szabó is enough |
| Fundamental groups of 3-manifolds | all | all | all | Compact ones are residually finite (Hempel, Thurston, Perelman), the rest locally so by Scott's core theorem: survey of Aschenbrenner, Friedl and Wilton, [arXiv:1205.0202](https://arxiv.org/abs/1205.0202), items C.4 and C.25 |
| Hyperbolic and acting properly and cocompactly on a CAT(0) cube complex | all | all | all | [Agol, Haglund and Wise](../research/hyperbolic-cubulated-groups-are-residually-finite.md): residually finite |

### Mixed or open

| Class | sofic | hyperlinear | MF |
|---|---|---|---|
| One-relator | all: [Son](../research/one-relator-groups-sofic.md), preprint | all: sofic | *no answer found* |
| Haagerup property | **open**: [Pestov, Question 9.5](../research/groups-with-the-haagerup-property-are-sofic.md) | **open**: same | **open**, already for [Thompson's V](../research/thompson-v-is-not-mf.md) |
| Exact | some are not: hyperbolic groups [are exact](../research/exact-groups-need-not-be-hyperlinear.md) | [some are not](../research/exact-groups-need-not-be-hyperlinear.md): wreath products of Kun and Thom, rests on preprints | [some are not](../research/sofic-non-mf-witness.md); the group is exact by [this page](../research/exact-stably-finite-non-mf-reduced-group-algebra.md) |
| Hyperbolic | some are not: [Sandhu and Thom](../research/torsion-free-nonsofic-hyperbolic-group.md), preprint | [**open**](../research/nonhyperlinear-hyperbolic-group.md) | [**open**](../research/non-mf-hyperbolic-group.md) |
| CAT(0) (acting properly and cocompactly) | some are not: same group; also [a closed 4-manifold](../research/closed-cat-minus-one-4-manifold-group-not-sofic.md), which rests on it | *no answer found* | *no answer found* |
| Automatic | some are not: same group | *no answer found* | *no answer found* |
| Artin | *no answer found* in general. Right-angled and spherical ones, so also braid groups, are linear, hence safe in all three columns ([Jankiewicz](https://arxiv.org/abs/2006.04717), introduction, with sources); the list of others known to be residually finite is short | *no answer found* in general | *no answer found* in general |
| Garside | *no answer found* | *no answer found* | *no answer found* |
| Cohomological dimension 1 (free groups) | all: residually finite | all | all |
| Cohomological dimension 2 | some are not: the group of Sandhu and Thom | *no answer found* | *no answer found* |
| Cohomological dimension at most 3 | [some are not](../research/fp-torsion-free-nonsofic-group-of-cd-at-most-three.md) | [some are not](../research/fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three.md) | *not checked* |
| Type F (a finite classifying space) | some are not: the group of Sandhu and Thom | *no answer found* | *no answer found* |
| Finitely presented | [some are not](../research/fp-simple-nonsofic-group.md) | [some are not](../research/binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear.md) | [some are not](../research/finitely-presented-sofic-non-mf.md) |
| Simple; also finitely presented and simple | [some are not](../research/fp-simple-nonsofic-group.md): the unit group of the binary Leavitt algebra over the field with two elements (OpenAI, preprint) | [some are not](../research/binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear.md): same group | [some are not](../research/binary-leavitt-all-ranks-full-mf-radical.md): same group |
| Property (T) | some are not: same group | some are not: same group | some are not: same group |
| Free-by-(residually finite) | [some are not](../research/fg-nonhyperlinear-free-abelian-by-rf-kazhdan.md) | [some are not](../research/fg-nonhyperlinear-free-abelian-by-rf-kazhdan.md): Zeng, preprint | *not checked* in general; all, if the group acts on a tree and the free kernel acts freely ([here](../research/free-generalized-wreath-over-residually-finite-group-is-mf.md)) |
| Finite exponent | [some are not](../research/ersoy-nonsofic-tarski-monsters.md): Ersoy, preprint | [**open**](../research/hyperlinear-fg-bounded-exponent-groups-are-finite.md), even whether every infinite finitely generated one fails | [**open**](../research/infinite-fg-bounded-exponent-groups-are-non-mf.md), same |
| No nonabelian free subgroup | [some are not](../research/ersoy-nonsofic-tarski-monsters.md): Ersoy, preprint; groups of finite exponent contain no free subgroup | *no answer found*; the copying criteria of this repository [cannot give one](../research/three-rooms-contain-a-free-group.md) | [some are not](../research/nested-group-nonamenable-without-free-subgroups.md) †, even a bi-orderable sofic one |
| Torsion-free | some are not: Fournier-Facio, [arXiv:2608.02025](https://arxiv.org/abs/2608.02025), preprint | [some are not](../research/fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three.md) | [some are not](../research/torsion-free-finitely-presented-non-mf.md) |
| Unique products | [some are not](../research/unique-product-non-sofic-group.md) † | [some are not](../research/left-orderable-group-that-is-not-hyperlinear.md) †: left-orderable groups have unique products | [some are not](../research/left-orderable-group-that-is-not-mf.md) †: same reason |
| Left-orderable; also finitely presented | [some are not](../research/fp-left-orderable-group-that-is-not-hyperlinear.md) † | [some are not](../research/fp-left-orderable-group-that-is-not-hyperlinear.md) † | [some are not](../research/left-orderable-group-that-is-not-mf.md) †‡ |
| Locally indicable; also finitely presented | [some are not](../research/fp-locally-indicable-group-that-is-not-hyperlinear.md) † | [some are not](../research/fp-locally-indicable-group-that-is-not-hyperlinear.md) † | [some are not](../research/locally-indicable-group-that-is-not-mf.md) †‡ |
| Without nontrivial subgroups with property (T) | some are not: the locally indicable ones above † | same † | same † |
| Bi-orderable | [**open**](../research/bi-orderable-group-that-is-not-mf.md) | **open**: same | [some are not](../research/bi-orderable-group-that-is-not-mf.md) †, even a sofic one; also [a finitely presented one](../research/fp-bi-orderable-group-that-is-not-mf.md) †, for which soficity is not known |

† From this repository, 16 December 2026: written proofs, reviewed by AI agents, not read by a human expert so far. The proofs for the MF column and those for finite presentations have had one AI reader each.

‡ The linked page gives a group that need not be finitely presented. A finitely presented one exists too, by part 3 of [Higman's theorem inside classes](../research/higman-theorem-for-classes-closed-under-extension.md): being MF can be seen on finite pieces of the group, [with a fixed distance between different elements](../research/countable-group-mf-conventions.md). This short step is written only here.

Remarks on the sources.

- *One group in five rows.* Theorem A of Sandhu and Thom, [arXiv:2610.24836](https://arxiv.org/abs/2610.24836), gives a finite 2-dimensional complex with a locally CAT(-1) metric whose fundamental group is hyperbolic, torsion-free and not sofic. The universal cover of the complex is contractible. So the same group answers the first column for hyperbolic, CAT(0), type F and dimension 2, and also for automatic: hyperbolic groups are automatic (Epstein and others, *Word Processing in Groups*; quoted in several pages of this repository, we did not open the book).
- *Property (T).* A group with property (T) is finitely generated and has no map onto the integers. A nontrivial finitely generated subgroup of a locally indicable group has one. So locally indicable groups contain no nontrivial group with property (T).
- *MF* here always means that the group itself embeds in the unitary group of a norm matrix corona. It does not mean that its reduced C*-algebra is MF.

## Five narrow open cells

An open cell is narrow if a slightly smaller class is safe and a slightly larger one is not, or if the neighbouring column is already decided.

### 1. Are all bi-orderable groups sofic, or at least hyperlinear?

*Above:* locally indicable groups can fail in all three columns, and every bi-orderable group is locally indicable. *Next column:* [not all bi-orderable groups are MF](../research/bi-orderable-group-that-is-not-mf.md). *Below:* residually torsion-free nilpotent groups are safe in all three columns, and they are bi-orderable (a standard fact; we did not open a source). [The germs at infinity of semialgebraic functions](../research/semialgebraic-germ-groups-are-sofic.md) are bi-orderable and sofic.

*What it would teach.* Torsion-free, unique products, left-orderable, locally indicable: each step up this ladder has been climbed this year, and none of these properties protects a group. An order that is respected from both sides is the last step. For the operator norm it does not protect a group either. For permutations, and for errors measured on average, we do not know. The bi-orderable group that is not MF is sofic, so it does not help here. The criterion behind the locally indicable examples [never applies to a bi-orderable group](../research/locally-indicable-group-that-is-not-hyperlinear.md). And a proof of "all" cannot go through finite or amenable quotients, since the Lodha–Moore group is finitely presented and bi-orderable, but [its finite pieces do not all embed in amenable groups](../research/lodha-moore-group-is-bi-orderable-and-not-lea.md).

### 2. Are all groups of cohomological dimension 2 hyperlinear?

*Below:* dimension 1 is safe. Torsion-free one-relator groups, the best-known groups of dimension at most 2, are sofic and so hyperlinear (preprint). *Above:* in dimension at most 3 there is a finitely presented torsion-free group that is not hyperlinear. *Next column:* in dimension 2 not all groups are sofic.

*What it would teach.* Whether the obstruction for matrices needs one dimension more than the one for permutations. The known example in dimension at most 3 glues two copies of a group along an infinite subgroup with property (T) that some element outside conjugates into itself. In torsion-free groups such a double [has dimension at least 3](../research/compressed-doubles-raise-cohomological-dimension.md) (written proof, not reviewed). So dimension 2 needs another construction, or it is safe.

### 3. Are all one-relator groups MF?

*Below:* one-relator groups that are free-by-cyclic are safe. *Above:* some finitely presented torsion-free groups are not MF. *Next columns:* one-relator groups are sofic, by a proof of this autumn (preprint).

*What it would teach.* That proof builds permutations with few errors. MF asks for matrices with no large error anywhere, and a few bad points already spoil that. So this is a clean test of whether "few errors" can be turned into "small errors" for the simplest presentations there are. One-relator groups with torsion are residually finite (Wise, as quoted by [Son](https://arxiv.org/abs/2610.02213)), so only the torsion-free ones are in question.

### 4. Are all groups with the Haagerup property sofic?

*Below:* amenable groups are safe. *Above:* a group with the Haagerup property has no infinite subgroup with property (T), and groups without such subgroups can fail.

*What it would teach.* Pestov asked this in 2008. The proofs for the first groups that are not sofic used infinite subgroups with property (T), so one could hope that their absence is what makes a group safe. The locally indicable examples end this hope. What is left is the stronger, geometric condition: a proper action on a Hilbert space by isometries. Either it gives finite models, or there is a bad group with such an action. We did not check whether the locally indicable examples have one; if they do, this cell and the next are answered.

### 5. Is every group with the Haagerup property MF? Is Thompson's group V?

*Below:* amenable groups are safe, by a deep theorem. *Above:* as in 4, now for MF. *Next column:* V itself [is sofic](../research/thompson-v-is-sofic.md) (preprint).

*What it would teach.* Here a single finitely presented group could give a "no". Take all lifts of Thompson's circle group T to the line. This group is either MF, or it has [no nontrivial map to any MF group at all](../research/lifted-thompson-t-mf-radical-dichotomy.md). In the second case T and V are not MF either, and V [has the Haagerup property](../research/thompson-v-has-haagerup-property.md). A "yes" for one of these groups would leave the question for the class open.

**Close behind.** *Finite exponent and hyperlinear*: if every finitely generated hyperlinear group of finite exponent were finite, then the infinite free Burnside groups would not be hyperlinear. *Hyperbolic and hyperlinear* is as narrow as the five above, and *finite exponent and MF* is similar; both are open and not discussed here.

## What this page does not claim

- No cell is a new theorem of this page, apart from the short step marked ‡. The table collects results of others and of other pages of this repository.
- *No answer found* is a statement about our search, not about the literature.
- "Narrow" is a judgement about neighbours in the table, not about difficulty.
