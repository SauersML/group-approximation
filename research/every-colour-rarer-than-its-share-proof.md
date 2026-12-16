---
rg: 2
id: every-colour-rarer-than-its-share-proof
kind: route
title: A common lower bound for all windows would be a point mass on the boundary, which no large window allows; then random colours
target: every-colour-rarer-than-its-share
requires: []
artifacts: []
---
For a function p on G or on a space on which G acts, and a window F (a non-empty finite subset of G), write (p)_F(x) = (1/|F|) Σ_{f in F} p(fx). For the indicator function of A this is |A ∩ Fx|/|F|, since the elements fx, f in F, are different for x in G.

## Part 1

Let m be a left-invariant mean on G. For every window F we have m(A) = m of the function (1_A)_F, because x -> 1_A(fx) is the indicator function of f^(-1)A. So m(A) <= sup_x |A ∩ Fx|/|F|, and m(A) <= d(A). For a partition the numbers m(A_i) have the sum 1. ∎

## Part 2

Let G be a group that is not amenable. Then G is infinite.

**The boundary.** There is a compact Hausdorff space X with more than one point on which G acts by homeomorphisms such that

- every orbit is dense (the action is minimal), and
- for every Radon probability measure κ on X the weak* closure of the orbit Gκ contains a point mass (the action is strongly proximal).

This is a theorem of Furstenberg; see S. Glasner, *Proximal flows*, Lecture Notes in Mathematics 517, Chapter III. Every orbit is infinite: a finite orbit would be closed and dense, so X would be this orbit, and the uniform measure on X would be a fixed point of G which is not a point mass, against the second property.

Let P(X) be the weak* compact convex set of Radon probability measures on X. For a window F and m in P(X) let F·m = (1/|F|) Σ_{f in F} fm. So ∫ p d(F·m) = ∫ (p)_F dm for continuous p.

**Step 1.** For every ε > 0 there are windows F_1,...,F_n and continuous functions p_1,...,p_n >= 0 on X with p_1 + ... + p_n = 1 and s_1 + ... + s_n < ε, where s_i = max over x in X of (p_i)_{F_i}(x).

*Proof.* Suppose that this is false for some ε, where we may take ε < 1.

(a) *For any windows F_1,...,F_n there are m_1,...,m_n in P(X) and a measure λ >= 0 on X with total mass ε and λ <= F_i·m_i for every i.* Let D be the convex set of all p = (p_1,...,p_n) as above without the condition on the s_i. On D x P(X)^n consider the function Σ_i ∫ p_i d(F_i·m_i). It is affine in p, and affine and continuous in (m_1,...,m_n), which runs through a compact convex set. For fixed p its maximum over (m_1,...,m_n) is s_1 + ... + s_n >= ε. By the minimax theorem there are m_1,...,m_n such that Σ_i ∫ p_i dν_i >= ε for all p in D, where ν_i = F_i·m_i. Let λ' be the largest measure that is below all ν_i. With ν = ν_1 + ... + ν_n and densities h_i = dν_i/dν it is λ' = (min_i h_i) ν. Let B_i be the set of all points where h_i is the least of the densities, and i is the first index with this property. These Borel sets form a partition of X, and the total mass of λ' is Σ_i ν_i(B_i). Given δ > 0, choose compact sets C_i in B_i with ν(B_i \ C_i) < δ. The C_i are disjoint, so there is p in D with p_i = 1 on C_i for every i. Then Σ_i ∫ p_i dν_i differs from Σ_i ν_i(B_i) by at most 2nδ. So λ' has total mass at least ε, and a multiple λ of it has total mass ε.

(b) *There is one λ for all windows.* For a window F let Λ_F be the set of all measures λ >= 0 on X with total mass ε such that λ <= F·m for some m in P(X). It is convex and weak* compact, as the image of a compact set of pairs (λ, m). By (a) any finitely many of the sets Λ_F have a common element. So the intersection Λ of all Λ_F is not empty. It is convex and compact. It is invariant under G, since λ <= F·m gives gλ <= (gF)·m.

(c) *The contradiction.* Let λ be in Λ. As the action is strongly proximal, the closure of the orbit of λ/ε contains a point mass at some x in X. So the measure of mass ε at x belongs to Λ. Hence for every window F there is m in P(X) with

    ε <= (F·m)({x}) = (1/|F|) Σ_{f in F} m({f^(-1)x}).

The orbit of x is infinite. So there is a window F with more than 1/ε elements for which the points f^(-1)x, f in F, are different. Then the sum is at most 1 and the right-hand side is at most 1/|F| < ε, a contradiction. ∎

**Step 2 (large windows on G).** Fix ε > 0 and take F_i, p_i, s_i from Step 1. Fix a point x_0 of X and put q_i(g) = p_i(g x_0) for g in G. Then q_1 + ... + q_n = 1 on G and (q_i)_{F_i}(g) <= s_i for every g.

Let k be a natural number. Since G is infinite, we can choose a set K in G with k elements, one after the other, such that κ'κ^(-1) does not lie in any F_i^(-1)F_i for different κ, κ' in K. Then the products fκ with f in F_i and κ in K are all different: from fκ = f'κ' we get κ'κ^(-1) = f'^(-1)f, so κ = κ' and f = f'. So F_iK is a window with k|F_i| elements, and (q_i)_{F_iK}(g) is the average over κ in K of (q_i)_{F_i}(κg). So it is at most s_i as well.

**Step 3 (splitting).** Let M be a natural number and m_i = [s_i M/ε] + 1, where [ ] is the integral part. The sum of the m_i is at most M(s_1 + ... + s_n)/ε + n. As s_1 + ... + s_n < ε, this is at most M if M is large. Fix such an M and enlarge m_1 such that the sum is M. Then s_i/m_i < ε/M for every i. Choose η > 0 with s_i/m_i + η < ε/M for every i.

**Step 4 (random colours).** The colours are the M pairs (i, j) with 1 <= i <= n and 1 <= j <= m_i. Give each g in G a colour at random, independently for different g, the colour (i, j) with probability q_i(g)/m_i. For g in G let E_g be the event that for some colour (i, j) more than (s_i/m_i + η)|F_iK| elements of F_iK g have this colour. The expected number is at most (s_i/m_i)|F_iK| by Step 2. By Hoeffding's inequality the probability of E_g is at most M exp(-2η²k).

E_g depends only on the colours on Wg, where W is the union of the sets F_iK. It has at most ak elements, a = |F_1| + ... + |F_n|. The sets Wg and Wh meet only for h in W^(-1)Wg, that is, for at most a²k² elements h. The numbers M, η and a do not depend on k. So we can choose k with

    e · M exp(-2η²k) · (a²k² + 1) <= 1.

By the Lovász local lemma any finitely many of the events E_g can be avoided at the same time. The set of all colourings of G with M colours is compact, and avoiding E_g is a closed condition. So there is a colouring for which no E_g occurs. Let A_(i,j) be the set of elements with the colour (i, j). For every g we have |A_(i,j) ∩ F_iK g| <= (s_i/m_i + η)|F_iK|. So d(A_(i,j)) <= s_i/m_i + η < ε/M. These are M sets that form a partition of G. If empty cells are not wanted, give each of them one point of an infinite cell: this raises no other density, and a single point has density 0 in an infinite group. ∎

**Remark (what the windows without weights cost).** If the places in a window may have weights, two cells are enough for all ε, by the theorem of Kennedy, Raum and Salomon. A window with weights is a mixture of windows without weights, but there may be many of them in the mixture, and the bound for each single one gets worse by this number. Step 1 avoids the question by using many colours.
