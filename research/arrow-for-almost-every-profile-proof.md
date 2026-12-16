---
rg: 2
id: arrow-for-almost-every-profile-proof
kind: route
title: A profile is a set and a division of the voters into three parts; this makes the rule additive almost everywhere, and an additive rule without circles is an ultrafilter
target: arrow-for-almost-every-profile
requires: []
artifacts: [research/artifacts/fair-votes/six.py]
---
**Notation.** Sets of voters are added by symmetric difference, so they form a group in which A + A is empty, with the fair coin measure as its invariant probability measure. In particular A + X is a fair coin set if A is one and X is independent of A. V + A is the complement of A. Let χ(A) = 1 if the answer to A is yes, and 0 if it is no; χ has values in the field with two elements, and χ(V + A) = χ(A) + 1. A *third* is a random set that contains each voter with probability 1/3, independently. A *uniform m-colouring* gives each voter one of m colours, independently and with equal probability. "Almost surely" and "almost every" mean: outside some measurable set of probability 0. If a statement holds for almost every pair (x, y) in this sense, then for almost every x it holds for almost every y (Fubini); measurability of χ is not needed. Put

    T(A; X) = χ(A + X) + χ(A).

So T(A; X) = 1 means that changing A along X changes the answer.

## 1. Profiles as a set and three parts

Let A be a fair coin set and E = (E_1, E_2, E_3) an independent uniform 3-colouring, written as three parts of V. Put B_i = V + A + E_i. A voter v in E_i who lies in A lies in B_i but in no other B_j. A voter v in E_i who does not lie in A lies in the two other B_j but not in B_i. So each voter lies in one or two of the B_i, and the six possibilities are equally likely. Read B_1, B_2, B_3 as the sets of voters who put 1 before 2, 2 before 3, 3 before 1. The six possibilities are exactly the six rankings, so this is a random profile. That the rule ranks it says: χ(B_1), χ(B_2), χ(B_3) are defined and not all equal. As χ(B_i) = χ(A + E_i) + 1, we get for almost every (A, E):

    χ(A + E_1), χ(A + E_2), χ(A + E_3) are defined and not all equal.          (1)

In particular χ is defined for almost every set.

**Step 1.** For almost every (A, E): T(A; E_i) = 1 for exactly one i, and T(A + E_j; E_i) = T(A; E_i) for all i, j.

*Proof.* Let b_i = χ(A + E_i) and a = χ(A). By (1), two of the b_i are equal to some b, and the third, b_k, is b + 1. Use (1) also for A + E_k in the place of A; this is allowed for almost every (A, E), because (A + E_k, E) has the same distribution. The three values are χ(A) = a and, for each i other than k, with j the remaining index, χ(A + E_k + E_i) = χ(V + A + E_j) = b_j + 1 = b + 1. They are not all equal, so a = b. This is the first statement. For the second let i, j, l be different. Then T(A + E_j; E_i) = χ(A + E_j + E_i) + χ(A + E_j) = χ(A + E_l) + 1 + χ(A + E_j) = T(A; E_l) + T(A; E_j) + 1, which is T(A; E_i), since the three numbers T(A; E_1), T(A; E_2), T(A; E_3) have sum 1. For i = j both sides are χ(A) + χ(A + E_i). ∎

## 2. Six colours

Let c be a uniform 6-colouring, independent of A. For a set S of colours let V_S be the set of voters with a colour in S. A *pair* is a set of two colours.

**Step 2.** Almost surely T(A + V_Q; V_P) = T(A; V_P) for all pairs P and Q.

*Proof.* If the six colours are divided into three pairs P_1, P_2, P_3, then (V_{P_1}, V_{P_2}, V_{P_3}) is a uniform 3-colouring. For every S the set A + V_S is a fair coin set independent of c. So almost surely Step 1 holds for all bases A + V_S and all divisions into pairs at the same time. Fix such A and c. For a set S of colours let F_S be the set of pairs P with T(A + V_S; V_P) = 1. By Step 1:

(a) each of the 15 divisions into three pairs contains exactly one member of F_S;
(b) if P and Q are disjoint, then P is in F_(S+Q) exactly if P is in F_S. (Disjoint pairs lie in a common division.)

Two disjoint members of F_S would lie in a common division, against (a). So any two members of F_S meet. Each pair lies in 3 of the 15 divisions, so by (a) F_S has 15/3 = 5 members. Pairs that meet two by two either lie in a set of three colours, and then there are at most three, or have a common colour. So F_S consists of the five pairs that contain a certain colour i(S).

We show i(S + Q) = i(S) for every pair Q; this is Step 2. Let i = i(S).

If i is not in Q, let l be one of the three colours outside Q and different from i. The pair {i, l} is disjoint from Q and lies in F_S, so by (b) it lies in F_(S+Q). This holds for three colours l, so i(S + Q) = i.

Let i be in Q, say Q = {i, k}, and suppose that i' = i(S + Q) is not i. If i' were not in Q, the first case with S + Q in the place of S would give i(S) = i(S + Q + Q) = i', a contradiction. So i' = k. Let l be a colour outside Q. As {i, l} contains i(S), χ(A + V_{S + {i,l}}) = χ(A + V_S) + 1. As S + {i, l} = S + Q + {k, l} and {k, l} contains i(S + Q), the same value is χ(A + V_{S+Q}) + 1. And χ(A + V_{S+Q}) = χ(A + V_S) + 1, because Q contains i(S). So 1 = 0, a contradiction. ∎

(A program confirms this step: six.py finds all solutions of (1) for six colours; on each of the two parity classes of S there are 12, all of the form "constant + [i in S]".)

## 3. The change along Y does not depend on A

**Step 3.** Let A, B be fair coin sets and Y a third, all independent. Then almost surely T(A; Y) = T(B; Y).

*Proof.* Take a uniform 12-colouring independent of A, and put Y = V_{1,2,3,4} and D = V_{1,2,6,7,8,9}. Then D = V_{1,2,5,6} + V_{5,7,8,9}. Joining the colours to {1,2}, {3,4}, {5,6}, {7,8}, {9,10}, {11,12} gives a uniform 6-colouring in which Y and V_{1,2,5,6} each belong to a pair of the new colours. So Step 2 gives T(A + V_{1,2,5,6}; Y) = T(A; Y). Joining them to {1,2}, {3,4}, {5,7}, {8,9}, {6,10}, {11,12}, and using A + V_{1,2,5,6} in the place of A, gives T(A + D; Y) = T(A + V_{1,2,5,6}; Y). Together T(A + D; Y) = T(A; Y).

A voter in Y has one of the colours 1 to 4, and lies in D for two of them. A voter outside Y has one of the colours 5 to 12, and lies in D for four of them. So D is a fair coin set, independent of (A, Y).

It remains to pass from almost every (A, c) to almost every (A, B, Y). The colouring c can be made from (Y, D) and an independent R that gives each voter one of 1, 2, 3, 4 with equal probability: R chooses among the 2 or 4 colours that Y and D leave. So the statement holds for almost every (A, D, Y, R), and by Fubini there is a fixed R for which it holds for almost every (A, D, Y). The map (A, D, Y) -> (A, A + D, Y) is invertible and keeps the distribution. ∎

## 4. A homomorphism

Let H be the set of all sets X of voters for which there is a number φ(X) with χ(A + X) = χ(A) + φ(X) for almost every A. If X and X' are in H, then for almost every A we have χ(A + X + X') = χ(A + X) + φ(X') = χ(A) + φ(X) + φ(X'). So H is a group and φ is additive on H.

By Step 3 and Fubini, for almost every Y (a third) there is a B such that T(A; Y) = T(B; Y) for almost every A. So almost every third lies in H. In the same way,

    T(A; Y) = φ(Y) for almost every pair (A, Y), Y a third.          (2)

(Let M be a measurable set of full measure of triples (A, B, Y) with T(A; Y) = T(B; Y). For almost every (A, Y) the triple (A, B, Y) is in M for almost every B, and for almost every Y we have T(B; Y) = φ(Y) for almost every B.)

*H contains every set X.* Choose three random sets Y_1, Y_2, Y_3 as follows, independently for each voter v. If v is in X, put v into exactly one of them, each with probability 1/3. If v is not in X, then with probability 1/2 put v into none, and with probability 1/2 into two of them, each two equally likely. Then each Y_i is a third, since (1/2)(2/3) = 1/3, and Y_1 + Y_2 + Y_3 = X. Almost surely all three are in H, so X is in H.

So φ is an additive function on all sets of voters. As χ(V + A) = χ(A) + 1, we have φ(V) = 1.

## 5. The ultrafilter

**Step 4.** There are no disjoint X, Y with φ(X) = φ(Y) = 1.

*Proof.* Suppose there are. Let Z be the rest, V + X + Y. Then φ(Z) = 1 + 1 + 1 = 1. By Step 1 and (2), for almost every uniform 3-colouring E exactly one of φ(E_1), φ(E_2), φ(E_3) is 1.

Let c be a uniform 6-colouring. For each of the three sets X, Y, Z divide the six colours into a first, a second and a third pair, in any way, and give a voter in this set the colour 1, 2 or 3 according to the pair. For each of the finitely many choices this is a uniform 3-colouring. So almost surely exactly one φ(E_i) is 1 for all these choices at the same time. Fix such a c.

The six numbers φ(X ∩ V_{j}), j = 1,...,6, have the sum φ(X) = 1, so an odd number of them are 1, and an odd number are 0. Join the ones to pairs until a single one is left, and the zeros until a single zero is left, and join these two. So we have three pairs, exactly one with sum 1. Number them such that this is the first pair. Do the same for Y with the second pair, and for Z with the third. Then φ(E_i) = φ(E_i ∩ X) + φ(E_i ∩ Y) + φ(E_i ∩ Z) = 1 for each i = 1, 2, 3, a contradiction. ∎

Let u be the set of all X with φ(X) = 1. It contains V and not the empty set, and exactly one of X and V + X. If X is in u and X lies in X', then X' + X is disjoint from X, so φ(X' + X) = 0 by Step 4 and X' is in u. If X and X' are in u and X ∩ X' is not, then X \ X' and X' \ X both have φ = 1 and are disjoint, against Step 4. So u is an ultrafilter.

*The answers follow u or its reverse.* Take D = V_{1,2,5,6} + V_{5,7,8,9} as in Step 3. Both summands are thirds independent of A, and the second is independent of A + V_{1,2,5,6}. By (2), used twice, χ(A + D) + χ(A) = φ(V_{1,2,5,6}) + φ(V_{5,7,8,9}) = φ(D) almost surely. As in Step 3 this passes to almost every (A, D), and with B = A + D to almost every pair (A, B) of independent fair coin sets. So χ(A) + φ(A) = χ(B) + φ(B) for almost every (A, B), and by Fubini χ + φ is equal to a constant e for almost every A. If e = 0, the answer to A is yes exactly if A is in u, for almost every A; if e = 1, it is no exactly if A is in u.

*Only one u.* Let u' also have one of the two properties, and let φ'(X) = 1 if X is in u' and 0 if not. This function is additive, because u' is an ultrafilter. Then φ + φ' is constant on a set N of full measure. Every X is a sum A + (A + X) of two members of N, for almost every A. So (φ + φ')(X) = 0 for every X, and u' = u. ∎

## 6. Symmetry

Let g be a permutation of V such that gA has the same answer as A, for every A (or no answer, if A has none). The map A -> gA preserves the coin measure. For every X and almost every A we get φ(gX) = χ(gA + gX) + χ(gA) = χ(A + X) + χ(A) = φ(X). So gu = u.

Let M be the set of voters that g moves. It is a union of cycles of g, of length at least 2 or infinite. So M can be coloured with three colours such that v and gv always have different colours. If M were in u, one colour class K would be in u, and gK too. But gK and K are disjoint, a contradiction. So the set of voters that g does not move is in u. ∎

## 7. The proposition

Suppose that a neutral rule runs in a circle on almost every profile. In the notation of Section 1, for almost every (A, E) the three values χ(A + E_i) are defined and all equal to some b. The same holds for A + E_1 in the place of A. Its three values are χ(A) and, for i = 2 and j = 3, χ(A + E_1 + E_2) = χ(V + A + E_3) = b + 1. So χ(A) = b + 1, and

    χ(A + Y) = χ(A) + 1 for almost every fair coin set A and third Y, independent.          (3)

(E can be made from Y = E_1 and an independent fair coin for each voter, which divides the voters outside Y into E_2 and E_3. So, as in Step 3, Fubini gives fixed coins for which (3) holds for almost every (A, Y).)

Choose Y_1, Y_2, Y_3 as follows, independently for each voter and independently of A: with probability 1/2 the voter is in none of them, and with probability 1/2 in two of them, each two equally likely. Then each Y_i is a third and Y_3 = Y_1 + Y_2. The set A + Y_1 is a fair coin set independent of Y_2. So (3), used twice, gives χ(A + Y_3) = χ(A + Y_1) + 1 = χ(A), and (3) for Y_3 gives χ(A + Y_3) = χ(A) + 1, a contradiction. ∎
