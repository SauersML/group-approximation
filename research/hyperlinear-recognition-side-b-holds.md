---
rg: 2
id: hyperlinear-recognition-side-b-holds
kind: claim
title: No algorithm decides whether a finite presentation gives a hyperlinear group, and for two-generator recursive presentations the problem is Pi^0_2-complete
distinct_from:
  approximation-property-recognition-dichotomy: that proves that recognition is either trivial or this hard, depending on whether a nonhyperlinear group exists; this says which side holds.
  hyperlinear-recognition-undecidable: that is the undecidability alone, first obtained here from the Leavitt unit group; this gives all the consequences of side (B), from Brin's group 2V.
  hyperlinear-fp-recognition-is-pi2-complete: that is the open question of the exact level for finite presentations; this does not settle it.
  surjunctivity-of-fp-groups-is-undecidable: that is the same step for surjunctive groups, with a different counterexample.
---
**ESTABLISHED** by `hyperlinear-recognition-side-b-from-brin-2v`. The proof that `2V` is not hyperlinear has been refereed by an AI
agent, not by an outside expert, and is not formally verified.

In the notation of `approximation-property-recognition-dichotomy`:

1. Whether a finitely presented group is hyperlinear is undecidable. The set of finite presentations of hyperlinear groups is
   `Sigma^0_1`-hard, and lies in `Pi^0_2` but not in `Pi^0_1`.
2. The finite presentations of groups that are *not* hyperlinear are not recursively enumerable. So no sound format of finite,
   effectively checkable certificates covers all finitely presented nonhyperlinear groups.
3. For two-generator recursive presentations, and for pairs of words in Higman's universal finitely presented group (the pair
   stands for the subgroup it generates), hyperlinearity is `Pi^0_2`-complete.

**Not claimed.** Whether the finite presentations of hyperlinear groups are recursively enumerable, and whether item 3 also holds
for finite presentations (`hyperlinear-fp-recognition-is-pi2-complete`, open). So on finite presentations the exact level is open:
the set is known not to be `Pi^0_1`, and it is not known here whether it is `Sigma^0_1`.

**What is new.** Little. All three items already followed on main from `non-hyperlinear-group` and the dichotomy. This node states
them, with the witness `2V`. The proof that `2V` is not hyperlinear uses neither property (T) nor a preprint of 2026, although the group
has property (T) (`brin-2v-has-kazhdan-t`). Items 1 and 2 are corollaries. Hyperlinearity passes to subgroups, so one finitely presented
nonhyperlinear group makes it a Markov property, and the Adian--Rabin theorem applies. Rauzy (https://arxiv.org/abs/2111.01190v2,
Theorem 58) states that theorem in the form "`Sigma^0_1`-hard, and thus not co-semi-decidable", which gives item 2 and all of
item 1 except the upper bound. Nonhyperlinear groups were announced before this: J. Liu, *Nonhyperlinear groups exist*
(20 September 2026), and V. Alekseev, J. Liu and A. Thom (https://arxiv.org/abs/2609.37761), whose proofs are based on it. Such a
group gives a finitely presented one because the failure is an open condition on marked groups. Also,
F. Fournier-Facio, in the appendix to R. Sauer and E. Schesler (https://arxiv.org/abs/2610.09524v2, Theorem A.1), has the finitely
presented simple groups `nV` for large `n`. For item 3, Bilanovic, Chubb and Roven (https://arxiv.org/abs/1903.05143) proved that
every Markov property is `Pi^0_2`-hard for recursively presented groups; the step to two generators is in
`second-level-rice-theorem-for-local-approximation-properties`.

**The same questions for sofic and MF groups** (status on main, 2026-12-15).

| property | undecidable, and failures not r.e. | good presentations not r.e. | exact level, finite presentations |
|---|---|---|---|
| sofic | yes, machine-checked: `sofic-recognition-finite-presentations-arithmetical-position` | `sofic-fp-hard-for-every-finite-difference-level`, a written proof that has not been reviewed | open; in `Pi^0_2` |
| hyperlinear | yes, this node | open | open; in `Pi^0_2` |
| MF | yes, machine-checked: `mf-recognition-undecidable` | would follow from the next column | `Pi^0_2`-complete by `mf-recognition-finite-presentations-is-pi2-complete`, which has no file in `research-reviews` |

**Literature check, 2026-12-15.** Web search, newest first, for recognition of sofic, hyperlinear or MF groups, and a text search
of arXiv 2608.02025, 2609.37761v2, 2610.09524v2, 2610.42140, 2612.02968 and 2604.15843 for "undecidab", "Adian", "Markov propert",
"recursively enumerable", "no algorithm" and "arithmetical hierarchy". No source was found that states items 1 to 3 or the exact
level for finite presentations. T. Kania (https://arxiv.org/abs/2604.15843, Proposition 12.4) proves that the sofic groups form a
boldface `Pi^0_1`-complete set in the compact space of normal subgroups of the free group of countably infinite rank. That is a topological statement
about arbitrary quotients, not about finite presentations.
