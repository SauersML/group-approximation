---
rg: 2
id: fair-votes-on-infinite-groups-proof
kind: route
title: Ties by maximality, a thin change that forces an answer, an invariant mean on one side and a set with vanishing complement on the other
target: fair-votes-on-infinite-groups
requires: [subadditive-density-forces-amenability]
artifacts: []
---
G is a countably infinite group, A' = G \ A. A *fair family* W is non-empty, closed under supersets and under A -> gA, and never contains both A and A'. Such a family does not contain the empty set, since otherwise it would contain everything. It contains no two disjoint sets A, B, since B would lie in A'. The family {G} is fair. The union of a chain of fair families is fair, so by Zorn's lemma each fair family lies in a maximal one (a *best* rule).

As on the page of subadditive-density-forces-amenability,

    s(A) = inf over lists g_1,...,g_k of sup over x of #{i : g_i x in A} / k.          (1)

If B is contained in A, then s(B) <= s(A). Also s(gA) = s(A): replace each g_i in (1) by g g_i.

## 1. The ties

Call A a *tie set* if gA lies in A' and hA' lies in A for some g, h in G.

*A fair family contains neither A nor A' if A is a tie set.* If A is in W, so is gA, hence A'. If A' is in W, so is hA', hence A. Both are impossible.

*A maximal fair family W contains A or A' if A is not a tie set.* Suppose A is not in W. Let W* consist of W and all sets that contain some gA. It is closed under supersets and translation and larger than W, so by maximality it contains some B together with B'. They are not both in W. If B contains gA and B' contains hA, then gA and hA are disjoint, so g^(-1)hA lies in A'. Otherwise one of the two, call it B, is in W, and the other, B', contains some gA. Then B lies in gA', so gA' and A' are in W. In short, if A is not in W, then A' is in W or some copy of A lies in A'. In the same way, if A' is not in W, then A is in W or some copy of A' lies in A. So if neither is in W, then A is a tie set. ∎

*Rules that protect the majority.* Let W be maximal among the fair families all of whose members have s >= 1/2. (The family {G} is one, since s(G) = 1, and unions of chains are again of this kind.) Then W contains neither A nor A' exactly if (i) s(A) < 1/2 or some copy of A lies in A', and (ii) s(A') < 1/2 or some copy of A' lies in A. Suppose that A and A' are not in W, and form W* from A as above. By maximality W* is not fair, or it has a member with s < 1/2. In the first case some copy of A lies in A', as before. In the second case this member contains some gA, so s(A) = s(gA) < 1/2. This is (i), and (ii) follows in the same way. Conversely, let (i) and (ii) hold and suppose that A is in W. Then s(A) >= 1/2, so by (i) some gA lies in A', and A' is in W, a contradiction. If A' is in W, use (ii). ∎

*Consequence (Banakh, Gavrylkiv, Nykyforchyn).* There are no tie sets exactly if all elements of G have finite odd order. If g has even or infinite order, colour each coset <g>x alternately along x, gx, ggx, ...; the set A of one colour has gA = A'. Conversely let gA lie in A' and hA' in A, and let all orders be finite and odd. Then ghA' ⊆ gA ⊆ A'. As gh has finite order, both inclusions are equalities. So gA = A', hence gA' = A and ggA = A. As g has odd order, it is a power of gg, so gA = A, a contradiction.

## 2. Thin changes

Call a set S in G *thin* if S ∩ gS is finite for every g other than 1.

**Lemma 1.** For every set A there is a set B such that B is not a tie set, and A and B differ only inside a thin set S.

*Proof.* Let h_1, h_2, ... be all elements of G other than 1, each listed once. We choose points x_1, y_1, x_2, y_2, ... one after the other and let S consist of all x_n, h_n x_n, y_n, h_n y_n. When a pair u, h_n u (with u = x_n or u = y_n) is chosen, only finitely many points t have been chosen before. We choose u such that for v = u and v = h_n u and each earlier t, the element v t^(-1) is neither 1 nor one of h_1,...,h_n and their inverses. This excludes finitely many u. So all pairs are disjoint.

S is thin: let g = h_m, and let t and gt both lie in S. If they belong to the same pair, chosen at step n, then g is h_n or its inverse; this happens for at most two n, so for finitely many t. If they belong to different pairs, let the later one be chosen at step n. Then g or its inverse is a quotient v t^(-1) as above, so n < m by the choice. Again this leaves finitely many t.

Let B be the set A together with all x_n, h_n x_n and without all y_n, h_n y_n. For each n the point h_n x_n lies in B and in h_n B, and h_n y_n lies in B' and in h_n B'. So B meets each of its copies, and so does B'. Hence B is not a tie set. ∎

**Lemma 2.** If S is thin and B is contained in A ∪ S, then s(B) <= s(A).

*Proof.* Let ε > 0 and let g_1,...,g_k be a list such that for each x at most (s(A) + ε)k of the g_i x lie in A. Let T be the union of the sets g_i^(-1) S, so x lies in T if some g_i x lies in S.

*Claim.* For every N there are c_1,...,c_N in G such that each x has c_j x in T for at most two numbers j.

Given the claim, take the list of all g_i c_j. For each x, and each of the at most two j with c_j x in T, count all k products. For each other j, no g_i c_j x lies in S, so g_i c_j x lies in B only if it lies in A, which happens for at most (s(A) + ε)k numbers i. Together at most N(s(A) + ε)k + 2k of the Nk points g_i c_j x lie in B. So s(B) <= s(A) + ε + 2/N, for all ε and N.

*Proof of the claim.* First, for c in G the set T ∩ cT is the union of the sets g_a^(-1)S ∩ c g_b^(-1)S = g_a^(-1)(S ∩ g_a c g_b^(-1) S), which are finite unless c = g_a^(-1) g_b. So T ∩ cT is finite for all c outside a finite set Q.

Second, finitely many sets D_1,...,D_m of the form gSp (g, p in G) never cover G up to a finite set C. Note that D ∩ hD is finite for D = gSp and h other than 1, since it equals g(S ∩ g^(-1)hg S)p. Suppose D_1,...,D_m cover G \ C. Take m + 1 different elements e_0,...,e_m of G. For all but finitely many x, none of the e_a x lies in C. Then two of them, e_a x and e_b x, lie in the same D_i, so e_a x lies in the finite set D_i ∩ e_a e_b^(-1) D_i. So all but finitely many x lie in a finite set, and G is finite, a contradiction.

Now choose c_1,...,c_N one after the other. Let c_1,...,c_j be chosen such that the sets c_i^(-1) T (i <= j) have finite pairwise intersections, and let P be the finite union of these intersections. Choose c = c_(j+1) such that c_i c^(-1) is not in Q for i <= j, and cp is not in T for p in P. The first condition excludes finitely many c. The second says that c lies outside the union of the sets T p^(-1), p in P, which is a finite union of sets g_i^(-1) S p^(-1). By the second remark infinitely many c are left. For such a c the intersection of c_i^(-1)T and c^(-1)T, which is c_i^(-1)(T ∩ c_i c^(-1) T), is finite for i <= j, and c^(-1)T contains no point of P. So no point lies in three of the sets c_i^(-1)T. ∎

*A bad best rule on every G.* Let S be the set of all x_n, h_n x_n from the proof of Lemma 1. It is thin and meets each of its copies. So no two copies of S are disjoint, and the sets that contain some gS form a fair family. A maximal fair family that contains it has the winner S, and s(S) = 0 by Lemma 2, applied to the empty set in the place of A.

## 3. Amenable groups

Let m be a left-invariant mean on G. If at most ck of the sets g_1 A,...,g_k A contain any given x, then k m(A) = Σ m(g_i A) <= ck. So m(A) <= s(A) for every A.

*Some best rule has only winners with s >= 1/2.* The family of all A with m(A) > 1/2 is fair. Let W be a maximal fair family that contains it. If A is in W, then A' is not in W, so m(A') <= 1/2, so s(A) >= m(A) >= 1/2.

*No best rule can guarantee more.* This holds for every countably infinite G. Let ε > 0. Choose a finite set K in G with k elements, k large. Colour G by independent fair coins; let A be the set of points with heads. For x in G let E_x be the event that the number of g in K with gx in A differs from k/2 by more than εk. By Hoeffding's inequality its probability is at most 2 exp(-2ε²k). E_x depends only on the coins on Kx, and Kx meets Ky only if y lies in K^(-1)Kx, which has at most k² elements. For large k we have e · 2 exp(-2ε²k) · (k² + 1) <= 1. By the Lovász local lemma, any finitely many of the events E_x can be avoided at the same time, and by compactness of {0,1}^G all of them. For such an A, (1) gives s(A) <= 1/2 + ε and s(A') <= 1/2 + ε. Take B from Lemma 1. B lies in A ∪ S and B' in A' ∪ S, so by Lemma 2 also s(B) <= 1/2 + ε and s(B') <= 1/2 + ε. B is not a tie set, so by part 1 each best rule contains B or B'. So each best rule has a winner with s <= 1/2 + ε. ∎

## 4. Groups that are not amenable

By subadditive-density-forces-amenability there is a set A with s(A) = 0 and s(A') = 0. Take B from Lemma 1. As before, Lemma 2 gives s(B) = 0 and s(B') = 0, and B is not a tie set. By part 1 every best rule contains B or B'. So the vote B is a tie for every rule that protects the majority, but not for the best rules. ∎

## 5. Votes by coin

Let μ be the distribution of A if each voter says yes with probability 1/2, independently.

*Tie sets have probability 0.* Fix g in G. If g = 1, then gA lies in A' only for empty A. Let g be another element. There are infinitely many disjoint pairs {x, gx}. If x and gx are both in A, then gA meets A. Each pair lies in A with probability 1/4, independently. So gA lies in A' with probability 0. There are countably many g. With part 1, a best rule answers all votes outside a set of probability 0.

*Protecting rules.* Almost surely s(A) = 1 and s(A') = 1: for a given list g_1,...,g_k there are infinitely many disjoint sets {g_1 x,...,g_k x}, so almost surely one of them lies in A and one in A', and there are countably many lists. So by part 1 a maximal protecting rule, too, answers almost every vote.

*A measurable fair rule answers with probability 0.* Let W be fair and μ-measurable. W does not change under A -> gA. For an infinite group this action on {0,1}^G with μ is ergodic, so μ(W) is 0 or 1. The map A -> A' preserves μ and carries W to a family that is disjoint from W. So μ(W) <= 1/2, hence μ(W) = 0, and the votes with an answer have probability 2μ(W) = 0.

*A coin with p other than 1/2.* Let W be the family of all A such that for every g the lower limit of |gA ∩ F_n|/|F_n| is greater than 1/2. It is closed under supersets and translation, and Borel, because G is countable. It contains G. It never contains A and A', since the two parts add up to 1. Let p > 1/2. For fixed g the number |gA ∩ F_n| is a sum of |F_n| >= n independent coins. By Hoeffding's inequality it differs from p|F_n| by more than δ|F_n| with probability at most 2 exp(-2δ²n). These numbers have a finite sum, so by Borel and Cantelli |gA ∩ F_n|/|F_n| tends to p almost surely, for all of the countably many g at once. So A is in W almost surely. For p < 1/2 the same holds for A'. ∎
