---
rg: 2
id: arrow-for-almost-every-profile
kind: claim
title: Arrow's theorem for almost every profile, with infinitely many voters and no measurability - a neutral pairwise rule that ranks three options for almost every random profile follows an ultrafilter of voters or its reverse
artifacts: [research/artifacts/fair-votes/six.py]
---
Every voter ranks three options. A yes-or-no rule is used for each pair: do we put a before b? Arrow's theorem says that if this always gives a ranking and respects unanimous votes, then one voter decides everything, or, with infinitely many voters, an ultrafilter of voters (Kirman and Sondermann, 1972). What if one asks for a ranking only for *almost every* profile, when each voter rolls a die to choose one of the six rankings? Then the exceptions could be as many as one likes, as long as they have probability 0, and the rule need not be measurable. We show that nothing is gained.

**Set-up.** V is a non-empty countable set of voters, finite or infinite. A *neutral yes-or-no rule* gives to some sets A of voters (those who say yes) an answer, yes or no, such that A and V \ A have opposite answers whenever one of them has an answer. On a profile of rankings of the options 1, 2, 3 the rule puts i before j if the set of voters who put i before j gets the answer yes. The rule *ranks* the profile if all three pairs get an answer and the answers do not run in a circle. "Almost every profile" refers to independent voters, each with the six rankings equally likely; "almost every set A" refers to independent fair coins. Nothing is assumed about measurability of the rule.

**Theorem.** Let a neutral yes-or-no rule rank almost every profile. Then there is exactly one ultrafilter u on V such that one of the following holds:

- for almost every A the answer is yes exactly if A is in u,
- for almost every A the answer is no exactly if A is in u.

**Corollary (symmetry).** Suppose that, in addition, the rule does not change under a permutation g of the voters: gA has the same answer as A, for every A. Then g keeps u, and the set of voters that g does not move belongs to u. In particular no such rule is unchanged under a permutation that moves every voter.

For finite V, "almost every" means "every", u is one voter, and the theorem is Arrow's theorem for neutral pairwise rules: one voter decides, or the reverse of that voter's ranking is taken. For infinite V the ultrafilter can be free. Then the set of all A with the answer yes is not measurable.

**Proposition (the other extreme).** No neutral yes-or-no rule runs in a circle on almost every profile.

**The second case is real.** For finite V it cannot occur if more support never hurts. For infinite V it can, even then. Number the voters, and let u be an ultrafilter that contains all sets of density 1. Let B win if B contains some set A of density 1/2 that is not in u. If B and its complement both won, there would be two disjoint such sets; their union has density 1, so it is in u, so one of them is in u, a contradiction. Almost every set has density 1/2, so almost every A wins exactly if it is not in u.

(The proposition and this example were found by the reader of this page and checked by its author.)

**What was known.** For finitely many voters much more is true: a neutral rule that ranks most profiles is close to one voter's ranking or its reverse (G. Kalai 2002); without neutrality there are further cases (E. Mossel, arXiv 0903.2574). For infinitely many voters and *all* profiles: Fishburn 1970, Kirman and Sondermann 1972; a recent account is B. Eastaugh, arXiv 2306.06471. We found the version for almost every profile without measurability nowhere (four web searches on 2026-12-16, excerpts only).

**Where it is used.** three-options-for-infinitely-many-voters: a fair rule for the voters of a group runs in circles.
