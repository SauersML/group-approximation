---
rg: 2
id: non-weakly-sofic-group-exists
kind: claim
title: Some group is not weakly sofic
distinct_from:
  non-weakly-sofic-finitely-presented-reduction: that transfers a hypothetical non-weakly-sofic group to a finitely presented one; this is the existence statement itself.
  weakly-sofic-not-sofic: that separates weak soficity from soficity through a weakly sofic nonsofic group; this asks for a group outside the weakly sofic class.
  binary-leavitt-unit-group-is-weakly-sofic: that asks whether one explicit simple nonsofic group is weakly sofic; a negative answer there would establish this claim.
root: true
---

**OPEN.** There is a countable group that is not weakly sofic: it cannot be imitated by finite groups with bi-invariant distances, whatever finite groups and whatever distances one takes. This is Conjecture 4.5 of Glebsky and
Rivera, J. Algebra 320 (2008), with weak soficity as in their Definition 4.1. Nothing on this page is known to work.
It is equivalent to ask for one group that is not sofic, not hyperlinear, not MF, not linear sofic over any field and not weakly sofic: `gem-one-group-defeats-five-imitations`.

*Unread* below means: a proof is written down, and no review of it is on record. All reviews mentioned here are by AI agents, not by human experts. The labels are those of 2026-12-17.

## The same question in four forms

**1. Rank.** Some countable group embeds in no rank ultraproduct of groups `GL_n(F_q)` in which the characteristic of `F_q` tends to infinity.
- Page: `non-weakly-sofic-iff-no-large-char-rank-models`; the open statement is `non-large-characteristic-linear-sofic-group-exists`.
- It rests on a preprint (Mghirbi--Douglas, arXiv:2611.04599), which settles every fixed characteristic, on Theorem 4 of Nikolov--Schneider--Thom (arXiv:1703.06092), whose last step is only sketched in print, and on Schupp's embedding theorem.
  The equivalence with ranks over all finite fields, `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`, was repaired and reviewed on 2026-12-15.
- The group without rank models need not be the one that is not weakly sofic. The second one is a two-generator simple group that contains the first.

**2. Width.** There are words `r_1, ..., r_k` in a free group `F`, a word `w` outside the normal subgroup they generate, and one number `C`, such that in every finite group, for all values of the letters, `w` is a product of at most `C` conjugates of the
`r_i` and their inverses.
- Equivalent by Glebsky--Rivera, Theorem 4.3 and Corollaries 4.4 and 4.6: `glebsky-rivera-w-sofic-criterion`, `non-weakly-sofic-finitely-presented-reduction`, `research/artifacts/non-weakly-sofic-word-certificate.md`.
- No cleverer inequality between distances exists: `gem-every-distance-inequality-is-bounded-width` (reviewed).

**3. Halting.** There is a computable map from programs `M` to `(X, R, w)`, with `R` a finite set of words in the letters `X` and `w` a word, such that
- if `M` stops, then `w` is not `1` in `<X | R>`;
- if `M` runs forever, then for some `k`, which may depend on `M`, `w` is a product of at most `k` conjugates of elements of `R` and their inverses in every finite group, for all values of the letters.

Page: `gem-halting-width-gap`. The equivalence for finite groups is proved there (reviewed). It buys one thing: nobody has to say which program gives the bad group.

**4. No quotient.** Some group other than `1` has no weakly sofic quotient except `1`.
- *This is enough* for a trivial reason: a group is a quotient of itself.
- *Nothing is lost.* A countable group that is not weakly sofic embeds in a two-generator simple group (`countable-group-embeds-in-two-generator-simple-group`), which is then not weakly sofic and has no other quotient than itself and `1`.
- *What is new (2026-12-17).* One need not leave the group. Weakly sofic groups are closed under extensions (`gem-weakly-sofic-groups-closed-under-extensions`). So in every group `G` the part `D(G)` that dies in all imitations has no weakly sofic quotient
  except `1`, and `D(G)` is not `1` if `G` is not weakly sofic.
- *A test for candidates.* If `G` has a normal subgroup `N` such that `N` and `G/N` are weakly sofic, then `G` is weakly sofic. Central elements, sign flips and weakly sofic lamps over any action never help, nor do finitely many such layers. For rank models this is not known: there such layers may still matter.
- *What it rests on.* Three agents read the main step, `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`, and found no mistake. For a sofic quotient this step is
  complete and cites no deep theorem; there is a second, independent proof of that case, `gem-weakly-sofic-by-sofic-is-weakly-sofic` (reviewed). For all weakly sofic quotients, and so for the statement about `D(G)`, one also needs `every-weakly-sofic-group-is-in-class-s`, which uses the
  theorem of Nikolov and Segal and so the classification of finite simple groups.

**Fixed tests.** By `universal-local-approximation-fixed-two-generator-test-group` and `fixed-finite-relator-quotient-tests-local-permanence`, the claim holds iff one fixed two-generator finitely presented group is not weakly sofic, iff weak soficity is not closed
under quotients.

## Five roads, each with the sentence that is missing

### Road 1. One argument for all rulers
*Idea.* Let `H` be a subgroup of `G`, let `t` in `G` carry `H` to a smaller copy `tHt^-1` inside `H`, and let `z` in `G` commute with `tHt^-1` but not with `H`. In `n x n` matrices over any field, what commutes with `H` lies in what commutes with `tHt^-1`. These two spaces have
the same finite dimension, so they are equal, and `z` commutes with `H`: a contradiction. With errors in rank, two sentences are missing.

- **(a) Healing.** Let `H` be generated by three finite groups `A_1, A_2, A_3`. For every `d > 0` there is `e > 0` such that for all `n` and all finite fields of large characteristic: if the `A_i` act on `K^n`, the relations between them hold up to rank `e n`, and a
  matrix `x` commutes with every element of every `A_i` up to rank `e n`, then some matrix within rank `d n` of `x` commutes exactly with all three.
- **(b) Size.** Let several elements of `G`, not only one `t`, carry `H` to smaller copies inside `H`. For every `d > 0` there is `e > 0` such that in all rank models of `G` with error at most `e`, over these fields: if every matrix that commutes with `H` is within rank `e n` of one
  that commutes with `tHt^-1`, then every matrix that commutes with `tHt^-1` is within rank `d n` of one that commutes with `H`.

If (a) and (b) hold for one such `H` in `G`, then `G` should have no rank models in these characteristics, and form 1 gives the claim. The passage from models of `G` to exact actions of the `A_i` is not written out for ranks.

*What is known.*
- One finite group in place of three, of order prime to the characteristic: (a) holds with constant 2, `gem-averaging-for-rank-over-a-finite-group` (read by one other agent). For unitary matrices there is a short argument for three groups whose averages are nearly
  perpendicular (`notes/short-proof/one-stroke/cards/gem-bakery-3.md`).
- (a) is false for the integers in place of `H`: `gem-almost-commuting-is-not-near-commuting` (reviewed in part). So `H` has to be special.
- One mover `t` is not enough. If the normal subgroup generated by everything except the movers is sofic and the quotient by it is amenable, then `G` is sofic, so it has rank models, and (a) or (b) fails. What happens in (b): the size can grow a little from each piece of the space to
  the next, at small cost. So the movers have to generate a quotient that is not amenable. That is necessary; nobody has shown that it is enough.
- This road is about ranks only. For arbitrary bi-invariant distances the configuration `H, t, z` alone is never contradictory: `gem-glue-is-free-for-weak-soficity` (reviewed).

*First test.* `H` made of elementary 3 x 3 matrices over an `F_q`-algebra with `uv = 1` and `vu` not `1`, and rank models in characteristics other than that of `F_q`. Try to refute (a) there first.

### Road 2. Width
*Idea.* There are groups `K` and matrices `a, b` over `F_p[K]` with `ab = 1` and `ba` not `1` (`direct-finiteness-fails-in-every-positive-char`, a preprint). That `ab = 1` follows from finitely many coincidences between products, the rules. That `ba = 1` follows from any one of
finitely many lists of coincidences.

- **Missing.** For one such pair, with finitely many relations of `K` added to the rules if one likes, a number `C` such that in every finite group, for all values of the constants, all words of some list that gives `ba = 1` are products of at most `C` conjugates of rules and their
  inverses.

*What is known.* For given rules, such a bound exists exactly if `ba = 1` in every weakly sofic group whose constants satisfy them: `gem-one-sided-inverses-mod-p-and-bounded-width` (a second reader checked the argument in outline only). For permutations and for ranks in characteristic `p` an imitation of `K` is excluded.
*Where it is hard:* `PSL_N(q)` with `N` large and `q` prime to `p`. No argument is known there. The bound for all pairs at once is `weakly-sofic-group-algebras-are-stably-finite`. It is open, and
one explicit weakly sofic group might refute it (`clifford-cover-anti-half-skew-ring-not-directly-finite`, open).

### Road 3. Halting (resting since 2026-12-17)
- **Missing.** The computable map of form 3. The part that nobody has is damage of a fixed size: a wrong step of the program has to hurt at a fixed share of all places, in every finite group and for every distance.

*What is known.* If one wrong step among `T` costs only `1/T`, no `k` works. The frame, a mirror version and these tests are on `gem-halting-width-gap`. In the mirror version, where the bound is
needed for the programs that stop, a bound `k(M)` that can be computed from `M` is enough; it need not be the same for all `M` (a remark of the reviewer).

### Road 4. Codes: colourings in place of points
*Idea.* A finite group colours the free group `F` with finitely many colours. Join `w` to `w a z a^-1 q` for all `a` in `F` and all products `q` of at most `A` conjugates of relators and their inverses. If two joined words have the same colour, `z` costs at most `A` relators.

- **Missing.** A finitely presented group, a word `z` that is not `1` in it, and a number `A`, for which this graph on `F` cannot be coloured with finitely many colours.

*What is known.*
- Such a graph gives the claim: `chromatic-codes-kill-marks-in-every-bi-invariant-approximation`. The exact form, and why this may be harder than the claim itself, is on `gem-codes-ask-katznelsons-question-in-free-groups` (unread).
- Complete graphs and shift graphs do not occur: `gem-bounded-pigeonhole-gives-nothing` (reviewed, given a theorem of Sela); for `z` of finite order see also `gem-finite-order-marks-have-bounded-cliques` (unread). What is left are graphs with many colours and without these.
- Counting what points pass on to each other, by a rule that looks the same from every point, never works, by the mass transport principle: `gem-local-point-counts-balance-in-every-group` (unread).
- *The way to close the road:* a finite colouring for every such graph.

### Road 5. The opposite: every group is weakly sofic
- **Missing.** Every quotient of a weakly sofic group is weakly sofic. This is equivalent to "all groups are weakly sofic", and one fixed quotient of the free group of rank two decides it (see Fixed tests).

*First open cases.* The quotient by a central subgroup (`gem-central-quotients-of-weakly-sofic-groups`), and two weakly sofic groups glued along a finite subgroup.
*Test for a proof.* It has to fail when only permutations with the share of moved points, only finite solvable groups, or only ranks in one fixed characteristic are allowed, because in each of these cases some group is known to be left out (in the last one, given the preprint named in form 1).

## Routes that end here, and their open inputs

| route | open input |
|---|---|
| `non-weakly-sofic-group-from-non-finite-field-linear-sofic` | `non-finite-field-linear-sofic-group-exists` |
| `non-weakly-sofic-via-large-and-fixed-characteristic-witnesses` | `non-large-characteristic-linear-sofic-group-exists` |
| `gem-four-gears-give-a-non-weakly-sofic-group` | `gem-four-gears-in-large-matrices-collapse` (Higman's group) |
| `gem-non-weakly-sofic-from-rank-burnside` | `gem-burnside-for-rank-models-over-finite-fields` |
| `gem-non-weakly-sofic-from-stable-finiteness` | `weakly-sofic-group-algebras-are-stably-finite` |
| `gem-non-weakly-sofic-from-a-fixed-price` | `gem-fixed-price-in-every-compact-group` |
| `non-weakly-sofic-via-leavitt-chromatic-commutator-code` | `binary-leavitt-bounded-area-chromatic-code` |

One more route is dead: `non-weakly-sofic-group-from-simple-weak-sofic-rigidity`, see Attempts.

Concrete groups for which the question is open: the binary Leavitt unit group (`binary-leavitt-unit-group-is-weakly-sofic`), finitely presented, simple, Kazhdan and nonsofic; and the group of plain room shuffles in `gem-empty-hotel-decides-weak-soficity` (unread).

## Attempts

### Closed on 2026-12-17
- **Pigeonhole at bounded cost.** `gem-bounded-pigeonhole-gives-nothing` (reviewed; it cites a theorem of Sela, which was not checked again).
  - *Plan.* In an endless queue of words `x_1, x_2, ...` two have the same value in a finite group. If `x_i = x_j` always forced `z = 1` with at most `C` broken relators, one `C` for all pairs, then `z` would die in every imitation.
  - *Where it breaks.* If one bounded formula does this for all pairs of a long enough queue, then `z = 1` in the group already.
  - *What would revive it.* A queue that depends on the finite group and is not given by words, or an estimate that comes from the distance and not from counting relators.
- **Invariant lengths alone.** Three pages with proofs (reviewed) and one open question.
  - *Few lengths are no obstacle.* Some infinite sofic group has no invariant length except the multiples of the trivial one: `gem-rigid-norms-do-not-stop-imitation`.
  - *One error for all pairs* gives a contradiction in half a page, for every compact group with a bi-invariant distance that gives its topology. But an imitation has a small error only on a finite list of pairs: `gem-one-error-for-all-pairs-is-impossible`.
  - *A law of finite groups that free groups break* exists, by Nikolov and Segal. It gives no group, because the trivial length is allowed on every group, and so only relators can be forced to be short: `gem-free-group-length-beyond-finite-groups`.
  - *What is left* is a question: is some infinite finitely generated group with only two conjugacy classes weakly sofic? If not, this claim holds: `gem-fg-group-with-two-classes-is-imitable`.
- **Counting free choices** (unread; `notes/short-proof/one-stroke/cards/weak-willow-2.md`).
  - *Plan.* Let `A, A'` be finite groups with subgroups `B, B'` in `G`, and let `G *_B A` and `G *_B' A'` be isomorphic by a map that is the identity on `G`. Count in how many ways a rank model of `G` over `F_q` extends. For orders prime to `q` and finite subgroups that act almost
    freely, the number is about `q^(n^2 (1/|B| - 1/|A|))`. If the same number for `B', A'` is different, there is no model.
  - *Where it breaks.* The two numbers are equal for every group `G`. The derivations of `G *_B A` with values in its `l^2`-space that vanish on `G` are given by the vectors fixed by `B` modulo those fixed by `A`. So they have von Neumann dimension `1/|B| - 1/|A|`, and this depends only on the
    pair of `G *_B A` and `G`.
  - *What would revive it.* Finite groups of order divisible by `p` in characteristic `p`, or a count of something that is not a free choice.
- **Layers and glue.** Extensions never leave the class (form 4). A group glued from pieces is weakly sofic exactly if some weakly sofic group contains fitting copies of the pieces: `gem-glue-is-free-for-weak-soficity` (reviewed).

### Earlier
- **Certificates.** Howie's tuple, the one explicit candidate on record, fails at `A_5` (`howie-pro-p-tuple-fails-the-profinite-certificate-at-a5`). Bounded width over nilpotent groups is automatic for perfect presentations
  (`perfect-group-relator-width-over-nilpotent-groups`), so it carries no information.
- **Mechanisms used elsewhere in this graph.** None of the mechanisms listed on `weak-soficity-survives-every-corpus-obstruction` can work: each occurs inside a weakly sofic group.
- **Simple groups.**
  - *Dead.* "Every finitely generated simple weakly sofic group is sofic" would give the claim, but it is false, given a preprint of Kun and Thom (arXiv:2608.06222): `fg-simple-weakly-sofic-groups-are-sofic`, `fg-simple-weakly-sofic-nonsofic-group-exists`. For finitely presented
    groups it is not decided.
  - For finitely presented simple nonsofic groups the width certificate already holds over all symmetric, alternating, sporadic and nilpotent groups and over groups of Lie type of bounded rank (`simple-group-relator-width-in-finite-simple-targets`,
    `perfect-group-relator-width-over-nilpotent-groups`).
  - An infinite finitely presented simple group is weakly sofic iff it is linear sofic over finite fields (`fp-simple-weak-soficity-is-finite-field-linear-soficity`, two routes, one through `relator-width-bounded-by-almost-simple-quotients`; unreviewed when recorded on
    2026-09-13). The same holds for finitely generated simple groups (`fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`). So for a simple candidate, such as the binary Leavitt unit group or Thompson's `V`, every certificate over finite groups is a proof that it has no rank
    models over finite fields.
- **Splitting by characteristic** (unreviewed when recorded on 2026-09-17).
  - By `root-splits-into-large-and-fixed-characteristic-witnesses` the claim holds iff some group has no rank models in characteristic tending to infinity and some group is linear sofic in no fixed positive characteristic. The second part is settled, given the preprint named in form 1:
    `group-not-linear-sofic-in-any-positive-characteristic-exists`.
  - A group without models in large characteristic is linear sofic over `F_p` for finitely many `p` only, so for a given group of this kind the second part is needed at finitely many primes.
  - The first part has no certificate by Sylvester ranks or by stable finiteness (`c-linear-sofic-iff-bounded-dimension-large-characteristic`). For a group that is not linear sofic over the complex numbers it is a statement about models over `F_l` whose least dimension grows with `l`.
