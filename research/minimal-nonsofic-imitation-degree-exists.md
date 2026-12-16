---
rg: 2
id: minimal-nonsofic-imitation-degree-exists
kind: claim
root: true
title: "Some nonsofic group is minimal: everything it can imitate is either sofic or can imitate it back"
distinct_from:
  periodic-minimal-nonsofic-group-unbounded-exponent: "There every proper subgroup is finite, so the group is minimal for inclusion. Here minimal refers to the order of imitation, in which a group can lie below another without being a subgroup of it."
  approximation-classes-have-only-known-inclusions: "That compares named classes such as sofic, hyperlinear and linear sofic. This compares single groups with each other."
artifacts:
  - notes/new-branches/degrees-of-approximability.md
---

**OPEN.** Main question of the programme "degrees of approximability".

**In plain words.** Is there a simplest group that finite models cannot imitate: one that is not sofic, while every group strictly below it in the order of imitation is sofic?

**What an answer makes possible.** A yes would give a smallest reason for a group not to be sofic. A no would mean that below every nonsofic group there is an endless descending chain of others.

**The order.** `G <= H`, in words "`G` is below `H`", means that `G` can be imitated with finitely many copies of `H`: almost multiplicative maps from `G` to permutations with labels in `H`, in which every element other than 1 changes the target or the label at no less than a fixed share `c > 0` of the points. The largest possible share is `c(G|H)`. The exact definition is in `imitation-order-carries-the-sofic-radical`. For the trivial group `H`, `G <= H` says that `G` is sofic.

**Exact statement.** There is a nonsofic group `G` such that for every group `H` with `H <= G`, either `H` is sofic or `G <= H`.

**Known, so not asked.** There is a greatest degree (`top-imitation-degree-is-never-decidable`), and there are groups of which neither is below the other (`lamp-degrees-are-ordered-by-divisibility`).

**Other claims that belong here.** `imitation-order-carries-the-sofic-radical`, `copies-of-a-hyperbolic-group-are-logarithmically-apart`, `sofic-radical-does-not-determine-the-imitation-degree`, `imitation-degree-detects-sofic-actions`, `lamps-in-the-radical-keep-the-full-degree`, `lamp-groups-are-not-below-groups-with-central-radical`, `below-lamp-groups-the-radical-has-no-finite-classes`, `binary-lamp-degrees-of-all-pairs-are-directed`, `symplectic-covers-are-ordered-by-divisibility`, `graph-products-of-d-have-shares-zero-or-one-over-k`, `every-number-from-0-to-1-is-an-imitation-share`.

**The same question for the stronger relation.** For "below in one piece", which means `c(G|H) = 1`, a minimal nonsofic group exists if and only if the smallest obstructions to soficity stay bounded below some nonsofic group (`bounded-obstructions-give-minimal-nonsofic-groups`). That proof does not work for the relation `<=` of this claim.

**Sub-questions.** `nonsofic-group-strictly-below-binary-lamps`, `nonsofic-degrees-have-a-countable-base`, `binary-lamp-degree-does-not-depend-on-the-pair`, `some-share-of-finitely-presented-groups-is-irrational`. Answered: `some-imitation-share-is-irrational`, with yes; `imitation-degree-is-a-measure-equivalence-invariant`, with no.

**A separate question** is `approximation-classes-have-only-known-inclusions`, which compares classes of groups and not single groups.

**Who can use it.** Graph theory: `c(G|H) = 1` means, for finitely generated `G`, that the Cayley graph of `G` with its labels is a local limit of graphs on which `H` acts freely with finitely many orbits.
