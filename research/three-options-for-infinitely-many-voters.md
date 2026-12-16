---
rg: 2
id: three-options-for-infinitely-many-voters
kind: claim
title: Three options for infinitely many voters - on every group a fair rule that nearly always answers runs in circles, and the chance of a circle has no value; the way out by large majorities works exactly on amenable groups
artifacts: [research/artifacts/fair-votes/street.svg, research/artifacts/fair-votes/street.py]
---
![One step along the street turns a into b, b into c, c into a](artifacts/fair-votes/street.svg)

With two options, a fair rule for infinitely many voters can answer almost every vote (fair-votes-on-infinite-groups). What happens with three? Each voter ranks the options, and the yes-or-no rule is used for each pair: a beats b if the set of voters who put a before b wins. The old danger is Condorcet's circle: a beats b, b beats c, c beats a.

As before, the voters are the elements of a countably infinite group G. A **fair** rule is a non-empty family W of winning sets that never contains both A and its complement A', is closed under larger sets, and does not change when everybody moves (A -> gA). The **share** s(A) is the infimum of all c for which one can choose finitely many copies g_1 A,...,g_k A (repetitions allowed) such that every point of G lies in at most ck of them.

**Theorem 1 (Arrow's circle, on every group).** Let W be a fair rule that answers almost every yes-or-no vote, for example any fair rule with as few ties as possible. Let each voter choose one of the six rankings of three options by the roll of a die. Then the set of profiles on which W runs in a circle does not have probability 0, and it does not have probability 1. It is not measurable: both this set and the set of all other profiles meet every measurable set of positive probability.

How likely is a circle? For many voters and the majority rule the answer is about 8.8 percent. For the voters of an infinite group, and a fair rule that nearly always answers, the question has no answer: the probability does not exist.

So the choice is between silence and circles. With two options one can answer almost always. With three, no fair rule gives a ranking for almost every profile. This is the same for all groups.

**Theorem 2 (large majorities: amenable or nothing).** Let n >= 2 be the number of options. Call W *free of circles on n options* if no profile of rankings of n options gives a circle of any length.

- If G is amenable, there is a fair rule, free of circles on n options, under which every A wins whose opposition is small: s(A') < 1/n. Here 1/n cannot be replaced by any larger number.
- If G is not amenable, there is no δ > 0 such that some fair rule lets every A with s(A') < δ win, not even for n = 2. It is not even possible for all A whose opposition has share 0.

On an amenable group the rule is the well-known one: a beats b if more than the part 1 - 1/n of the voters prefer a, where the parts are measured by an invariant mean. For three options this means more than two thirds. On a group that is not amenable no bound on the share of the opposition, however small, makes a majority sure to win.

**So, what survives?** Of Arrow's theorem everything: no symmetry of the voters helps, and random voters do not help either. Of Condorcet's circle: it can be avoided by asking for large majorities, exactly where the voters can be averaged.

*The picture.* On a street the voters can stand so that the three rankings abc, bca, cab repeat. One step along the street has the same effect as renaming a to b, b to c, c to a. So no rule that treats all voters alike and all options alike can choose one of the three. For every pair exactly two thirds of the voters agree, and these three majorities form a circle. So two thirds must not be enough to win. This is why the bound is 1/n.

## What was known

- *Arrow's conditions for all profiles* lead to an ultrafilter of voters (Kirman and Sondermann 1972), and moving everybody by one step never keeps an ultrafilter. So the case "every profile" of Theorem 1 is an easy consequence. H. R. Mihara (Social Choice and Welfare 14, 1997) studies anonymity and neutrality in Arrow's theorem for infinitely many voters.
- *Large majorities.* For finitely many voters, J. Greenberg (Econometrica 47, 1979) proves that majorities larger than the part 1 - 1/n are exactly what guarantees an option that no other beats; for the absence of circles the bound is credited to Craven (1971) and to Ferejohn and Grether (1974) (credit seen in arXiv 1811.06739). The general principle is due to K. Nakamura (1979). The first part of Theorem 2 is the same argument with an invariant mean.
- *The second part of Theorem 2* uses the set of M. Kennedy, S. Raum and G. Salomon, see subadditive-density-forces-amenability.

New, as far as we found (six web searches on 2026-12-16, excerpts only): Theorem 1 for almost every profile, which rests on arrow-for-almost-every-profile, and the dichotomy of Theorem 2.

The half of Theorem 1 about the profiles without a circle, and the following remark, were found by the reader of this page and checked by its author.

**Remark (ties now depend on the rule).** For two options all fair rules with as few ties as possible have the same ties. For three options this is no longer so: on the integers there are two fair rules W_1 and W_2, each free of circles on three options and not extendable to a larger such rule, and a set A of period 15 that wins in W_1 and is a tie in W_2. See the end of the proof page.

## Open

- Which fair rules free of circles on three options are not extendable, for example on the integers? Is there a description of their ties?
