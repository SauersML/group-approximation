---
rg: 2
id: fair-votes-on-infinite-groups
kind: claim
title: A fair vote for infinitely many voters - among the fair rules with as few ties as possible there is one under which no minority ever wins exactly when the group of voters is amenable; otherwise each of them lets a vanishing minority win
artifacts: [research/artifacts/fair-votes/few_or_all.svg, research/artifacts/fair-votes/tree.py]
---
![The same yes-voters in the free group: hardly anybody, or almost everybody](artifacts/fair-votes/few_or_all.svg)

Infinitely many voters say yes or no. Nobody can count the votes. Can there still be a fair rule, and can it protect the majority?

**The set-up.** The voters are the elements of a countably infinite group G. If everybody moves by g, voter h stands at gh. A vote is the set A of those who say yes; A' = G \ A says no. A rule is a non-empty family W of *winning* sets: the answer is yes if A is in W, no if A' is in W, and otherwise there is no answer (a tie). The rule is **fair** if

- it never answers yes and no at once (yes and no are treated alike by the definition),
- more support never hurts: if A is in W and A is contained in B, then B is in W,
- it does not change when everybody moves: if A is in W, then gA is in W.

A fair rule is a **best** rule if no fair rule answers all its votes in the same way and answers more. By Zorn's lemma every fair rule can be extended to a best one.

**What is a minority?** Move the yes-voters to finitely many places g_1,...,g_k (repetitions allowed) and look at the copies g_1 A,...,g_k A. If every point of G lies in at most ck of the k copies, then the yes-voters are, seen from everywhere, at most the part c of all. The **share** s(A) is the infimum of these numbers c over all lists. For a finite group it is |A|/|G|. We call A a *minority* if s(A) < 1/2 and a *vanishing minority* if s(A) = 0.

**Theorem.** Let G be a countably infinite group.

1. *All best rules have the same ties.* A best rule gives no answer to the vote A exactly if some copy gA of the yes-voters fits into the no-voters and some copy hA' of the no-voters fits into the yes-voters.
2. *Some best rule protects the majority exactly if G is amenable.*
   - If G is amenable, some best rule never lets a minority win: every winner has s >= 1/2. The number 1/2 cannot be replaced by a larger one, for any best rule.
   - If G is not amenable, there is one single vote A that every best rule must answer although s(A) = 0 and s(A') = 0. So every best rule lets a vanishing minority win.
   - Not every best rule is good: on every countably infinite group some best rule lets a vanishing minority win.
   - The price of protection, for every G: among the fair rules under which no minority wins, those that answer as much as possible all have the same ties. A vote is a tie exactly if each of the two sides is a minority or has a copy that fits into the other side. If G is not amenable, these are more ties than in part 1.

So the largest share that a best rule can guarantee to all its winners is 1/2 for amenable groups and 0 for all others, and nothing in between occurs.

*The picture.* In the free group with generators a and b, let A be the words that begin with a, one of the four big branches of the tree. Moved by b, bb, bbb, ... the yes-voters never meet: they are a vanishing minority. Moved by a^(-1) they fill everything except one branch, and the missing branches of further copies never meet: the no-voters are a vanishing minority too. This vote itself is a tie (bA lies in A', and aba^(-1)A' lies in A). A change along a very thin set of voters turns it into a vote that must be answered.

## Votes by coin: here all groups are alike

Let every voter toss a fair coin, independently.

3. *A best rule answers almost every vote. A fair rule that is measurable answers almost none.* So no best rule is measurable, on any countably infinite group. The protecting rules of part 2 answer almost every vote too, also when G is not amenable.
4. *If the coin is not fair, a simple rule is enough.* Fix finite sets F_1, F_2, ... in G with |F_n| >= n, for example larger and larger balls. Let A win if for every g the fraction |gA ∩ F_n|/|F_n| has a lower limit greater than 1/2. This rule is fair and measurable, and if each voter says yes with probability p, it almost surely answers yes for p > 1/2 and no for p < 1/2. (By 3 it is never a best rule, because it is measurable.)

So random votes do not see the group. The worst votes do, and what they see is amenability.

## What was known

- *When there are no ties at all.* T. Banakh, V. Gavrylkiv and O. Nykyforchyn (arXiv 0802.1853, Theorem 3.2, statement seen in excerpts) prove that a fair rule without ties exists exactly if every element of G has finite odd order. Two voters who can change places, or an endless street, are enough to make a tie unavoidable. It also follows from part 1, see the proof page.
- *The ties.* Sets as in part 1 are called *pretwin* sets by Banakh and Gavrylkiv (arXiv 0811.0796, Definition 5.1), who study maximal linked families and show that amenable groups are "twinic" and the free group is not. Part 1 is contained in Section 16 of that paper (Claim 16.2 and the proof of Proposition 16.1, with the ideal {∅}); we give a short direct proof.
- *One set and its complement both vanishing.* This is a theorem of Kennedy, Raum and Salomon in another language, see subadditive-density-forces-amenability.
- *Infinite electorates.* M. Fey (2004) and Surekha and Bhaskara Rao (2010) study May's theorem for a countable set of voters with the density along 1, 2, 3, ... *Finite electorates with a transitive group:* Bartholdi, Hann-Caruthers, Josyula, Tamuz and Yariv (arXiv 1811.01227) show that a winning set can have about the square root of all votes, and never much fewer. (Excerpts only.)

We found no earlier version of part 2 (four web searches on 2026-12-16, excerpts only).

## Open

- Three options, with the yes-or-no rule used for each pair: answered in three-options-for-infinitely-many-voters. Every fair rule that nearly always answers runs in circles, and large majorities help exactly on amenable groups. Open are rules for three options that do not go pair by pair.
- Uncountable groups: the thin sets in the proof are built by counting the group.
