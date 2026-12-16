# Orders on a group, and what can imitate it

State of 16 December 2026. All pages named here are in `research/`. All results of our own are proved by hand by AI agents and read by fresh AI agents; no human expert has checked them, and they are not formalized.

**The question.** An order that respects multiplication forbids many tricks. The stronger the order, the tamer the group should be. Does some kind of order make sure that finite objects can imitate the group?

**The ladder.** Each condition implies the next one.

1. residually torsion-free nilpotent (free groups, surface groups, pure braid groups)
2. bi-orderable: an order that respects multiplication from both sides
3. locally indicable: every nontrivial finitely generated subgroup maps onto the integers
4. left-orderable: an order that respects multiplication from one side

**Three ways to imitate.** *Sofic*: permutations, with errors at few points. *Hyperlinear*: unitary matrices, with small average errors. *MF*: unitary matrices, with small largest error (operator norm). Sofic implies hyperlinear.

| Condition | sofic | hyperlinear | MF |
|---|---|---|---|
| residually torsion-free nilpotent | always | always | always (every finitely generated subgroup is residually finite) |
| bi-orderable | open | open | **can fail** |
| locally indicable | **can fail** | **can fail** | **can fail** |
| left-orderable | **can fail** | **can fail** | **can fail** |
| amenable, with any of these orders | always | always | always (Tikuisis, White, Winter) |

**The examples.**

| Page | Order | Generators and relations | What fails | What is known to work |
|---|---|---|---|---|
| `left-orderable-group-that-is-not-hyperlinear` | left | countable; also finitely generated and simple | sofic, hyperlinear | |
| `left-orderable-group-that-is-not-mf` | left | countable; also finitely generated and simple | all three | |
| `fp-left-orderable-group-that-is-not-hyperlinear` | left | finitely presented | sofic, hyperlinear | |
| `locally-indicable-group-that-is-not-hyperlinear` | locally indicable | finitely generated | sofic, hyperlinear | |
| `locally-indicable-group-that-is-not-mf` | locally indicable | finitely generated | all three | |
| `fp-locally-indicable-group-that-is-not-hyperlinear` | locally indicable | finitely presented | sofic, hyperlinear | |
| `bi-orderable-group-that-is-not-mf` | both sides | finitely generated | MF | sofic |
| `fp-bi-orderable-group-that-is-not-mf` | both sides | finitely presented | MF | open |

One finitely presented locally indicable group fails all three: the page `fp-locally-indicable-group-that-is-not-hyperlinear` has one that contains all finitely presented locally indicable groups. It is not hyperlinear, and it contains the group of the last row, so it is not MF.

**Bi-orderable groups that can be imitated.** Germs of semialgebraic functions, by permutations (`semialgebraic-germ-groups-are-sofic`). Growth rates definable with the exponential function, by matrices with small average errors (`exponential-germ-groups-are-hyperlinear`, `groups-asymptotic-to-translations-are-hyperlinear`).

**Why the last rung is different.** All proofs use a group that contains many commuting copies of itself.

- *Average errors.* The proofs use in addition an element that exchanges the inside of a copy with the outside, and whose square does nothing inside (`nonhyperlinear-by-copies-of-a-perfect-group`). In a bi-orderable group such an element does nothing itself. The page `locally-indicable-group-that-is-not-hyperlinear` has the short proof.
- *Operator norm.* It is enough to have elements that shrink the whole group into one copy (`cheap-copies-and-doubled-switch-are-not-mf`). A bi-orderable group can contain them.
- The second mechanism cannot give more than "not MF": the group of `bi-orderable-group-that-is-not-mf` has all of it, and it is sofic.

**A group ring without zero divisors does not help either.** For a bi-orderable group the group ring over every field embeds in a division ring (Malcev, Neumann). So this property does not imply MF.

**Open.**

1. Is every bi-orderable group hyperlinear? Is every one sofic?
2. Is there a finitely presented bi-orderable group that is sofic and not MF?
3. Is there a condition between 1 and 2 of the ladder that implies MF?
