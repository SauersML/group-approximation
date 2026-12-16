---
rg: 2
id: three-options-for-infinitely-many-voters-proof
kind: route
title: Arrow's theorem for almost every profile and ergodicity for the circles; an invariant mean, a random colouring and a set with vanishing complement for the large majorities
target: three-options-for-infinitely-many-voters
requires: [arrow-for-almost-every-profile, fair-votes-on-infinite-groups, subadditive-density-forces-amenability]
artifacts: []
---
G is a countably infinite group, A' = G \ A, and

    s(A) = inf over lists g_1,...,g_k of sup over x of #{i : g_i x in A} / k.          (1)

## Theorem 1

A fair rule with as few ties as possible answers almost every vote: this is statement 3 of fair-votes-on-infinite-groups. Let W be any fair rule that answers almost every vote. For a random profile and a pair i, j of options, the set of voters who put i before j is a fair coin set. So for almost every profile all three pairs get an answer. Let C be the set of all profiles on which the answers run in a circle.

*C does not have probability 0.* Otherwise W ranks almost every profile. W is a neutral yes-or-no rule: A gets the answer yes if A is in W, and no if A' is in W. It does not change under A -> gA. Take any g other than 1. Moving by g moves every voter, since gh = h only for g = 1. This contradicts the corollary in arrow-for-almost-every-profile.

*C does not have probability 1.* This is the proposition in arrow-for-almost-every-profile.

*C and its complement meet every measurable set of positive probability.* Let M be a measurable set of profiles that contains C and has the smallest possible probability; there is one, as an intersection of countably many sets. Its probability is positive. Since W does not change when everybody moves, C is invariant under G, so the intersection of all gM, g in G, contains C, is invariant, and is contained in M. By the choice of M it has the same probability as M. The action of the infinite group G on the profiles, with independent voters, is ergodic. So this probability is 1. Hence every measurable set that contains C has probability 1, and a measurable set disjoint from C has probability 0. The complement of C is also invariant and does not have probability 0, so the same argument applies to it. If C were measurable, C and its complement would both have probability 1, which is impossible. ∎

## Circles and winners without a common voter

**Lemma (Nakamura).** Let W be a fair rule and n >= 2. W is free of circles on n options if and only if any n members of W (not necessarily different) have a common voter.

*Proof.* Suppose that on some profile x_1 beats x_2, x_2 beats x_3, ..., x_k beats x_1, with k <= n different options. The k winning sets have no common voter, since such a voter would put x_1 before x_2 before ... before x_1. Repeating one of them, we get n members without a common voter.

Conversely let B_1,...,B_n be in W without a common voter. For each voter v choose i with v not in B_i, and let v have the ranking i+1, i+2, ..., n, 1, ..., i, from best to worst. This voter puts j before j + 1 (with n + 1 read as 1) for every j other than i. So for every j the voters who put j before j + 1 include B_j, and they win. For n >= 3 this is a circle of length n. For n = 2 the sets of voters who put 1 before 2 and 2 before 1 would both win, which is impossible for a fair rule; so for n = 2 there are no such B_1, B_2, and there are no circles either. ∎

## Theorem 2, amenable groups

Let m be a left-invariant mean on G. Then m(A) <= s(A) for every A: if each x has at most ck of the points g_i x in A, then the sets g_i^(-1)A cover each point at most ck times, so k m(A) <= ck.

Let W be the family of all A with m(A) > 1 - 1/n. It is closed under larger sets and under A -> gA and contains G. It never contains A and A', since n >= 2. If B_1,...,B_n are in W, then the complements have m(B_i') < 1/n, so they do not cover G, and the B_i have a common voter. By the lemma W is free of circles on n options. If s(A') < 1/n, then m(A') < 1/n, so A is in W.

*The number 1/n is best possible.* This holds on every countably infinite group. Let c > 1/n, and suppose that W is a fair rule, free of circles on n options, such that every A with s(A') < c wins. Choose ε > 0 with 1/n + ε < c. Colour G at random with n colours, independently and with equal probability, and let A_1,...,A_n be the colour classes. Let K be a finite set in G with k elements. For x in G let E_x be the event that for some i more than (1/n + ε)k of the points gx, g in K, lie in A_i. By Hoeffding's inequality its probability is at most n exp(-2ε²k). E_x depends only on the colours on Kx, and Kx meets Ky for at most k² elements y. For large k we have e · n exp(-2ε²k) · (k² + 1) <= 1. By the Lovász local lemma and compactness there is a colouring for which no E_x occurs. By (1), used with the list of the elements of K, s(A_i) <= 1/n + ε < c for every i. So all complements A_i' win. But every voter has a colour, so A_1',...,A_n' have no common voter. This contradicts the lemma. ∎

## Theorem 2, groups that are not amenable

By subadditive-density-forces-amenability there is a set A with s(A) = 0 and s(A') = 0. If every set whose complement has share 0 wins, then A' wins because of s(A) = 0, and A wins because of s(A') = 0. This is impossible for a fair rule. ∎

## The remark on ties

Let F be the field with 16 elements and x in F with x^4 = x + 1, so that x generates the 15 nonzero elements. Let f be a nonzero linear map from F to the field with two elements. Put A = {k in Z : f(x^k) = 0} and B = -A. Both have period 15.

*Any three translates of A have a common element, and the same holds for B.* A translate A + g consists of the k with f(x^(-g) x^k) = 0. As g varies, y -> f(x^(-g) y) runs through all 15 nonzero linear maps. Three linear maps on a space of dimension 4 have a common nonzero zero x^k. For B change the sign.

So the supersets of the translates of A form a fair rule: a set and its complement cannot both contain translates of A, since these would be disjoint. By the lemma it is free of circles on three options. By Zorn's lemma it lies in a rule W_1 that is fair, free of circles on three options, and not extendable. In the same way B wins in such a rule W_2.

*A does not win in W_2.* As 1 + x + x^4 = 0, the numbers k with x^k in {1, x, x^4} are the common elements of two translates of A: the two-dimensional space {0, 1, x, x^4} is the set of common zeros of two linear maps. So two translates of B meet exactly in the numbers 0, 14, 11 modulo 15. Now x^14 = x^3 + 1 and x^11 = x^3 + x^2 + x, and 1, x^14, x^11 are linearly independent, since they are different and their sum is x^2 + x. So some linear map has the value 1 on all three. It belongs to a translate of A that contains none of the numbers 0, 14, 11 modulo 15. This translate and the two translates of B have no common element. As B wins in W_2, the lemma shows that A does not.

*The complement of A wins in no fair rule that is free of circles on three options.* Choose three nonzero linear maps with sum 0. They never have the value 1 at the same time. So three translates of the complement of A have no common element.

So A wins in W_1, and in W_2 neither A nor its complement wins. ∎
