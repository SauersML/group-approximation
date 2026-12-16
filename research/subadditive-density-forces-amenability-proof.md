---
rg: 2
id: subadditive-density-forces-amenability-proof
kind: route
title: Strongly completely syndetic means that the complement has share zero (minimax), then the theorem of Kennedy, Raum and Salomon
target: subadditive-density-forces-amenability
requires: []
artifacts: []
---
Notation as in the claim. Throughout, 0 < ε < 1. Since x in g_i A means g_i^(-1) x in A, and lists may be inverted,

    s(A) = inf over lists f_1,...,f_k of sup over x of #{i : f_i x in A} / k.          (1)

Lists with repetitions are the finitely supported probability measures with rational weights. Real weights can be approximated by rational ones, with a small error that does not depend on x, so they give the same infimum. With x = y^(-1) this is σ_R(A) = inf_μ sup_y μ(Ay).

**The cited theorem.** (Kennedy, Raum, Salomon, arXiv 2012.07276, Definition 3.17 and Theorem 7.5.) A set A in G is *strongly completely syndetic* if for every ε > 0 there is a finite set F in G such that for every non-empty finite multiset K in G there is f in F with |fK ∩ A| >= (1 - ε)|K|. A discrete group G is non-amenable if and only if there is a set A such that A and G \ A are both strongly completely syndetic.

**Lemma.** A is strongly completely syndetic if and only if s(G \ A) = 0.

*Proof.* Let A be strongly completely syndetic, let ε > 0 and take F as in the definition. For x in G let p(x) = {f in F : fx in A}. This is one of finitely many subsets of F; let P be the set of all p(x), x in G. Consider the game in which one player chooses f in F, the other p in P, and the first player wins if f lies in p. Let the second player mix the elements of P with rational weights. Choose for each p in P a point x with p(x) = p, and turn the weights into multiplicities; this gives a finite multiset K. By the definition some f in F wins with probability at least 1 - ε. By continuity this holds for real weights too. By the minimax theorem the first player has a mixed strategy μ on F with μ(p) >= 1 - ε for all p in P. That is, μ{f : fx in A} >= 1 - ε for every x in G, so μ{f : fx in G \ A} <= ε for every x. By (1), s(G \ A) <= ε.

Conversely, let s(G \ A) = 0 and ε > 0. By (1) there is a list f_1,...,f_k such that for each x at most εk of the points f_i x lie outside A. Let F be the set of its members and K a non-empty finite multiset. On average over i, at most ε|K| members of f_i K lie outside A. So some i has |f_i K ∩ A| >= (1 - ε)|K|. ∎

**Proof of the theorem.**

(1) ⇒ (2). Let m be a left-invariant mean. If each x lies in at most ck of the sets g_1 A,...,g_k A, then k m(A) = Σ m(g_i A) <= ck. So m(A) <= s(A) for every such m. That some m has m(A) = s(A) is Theorem 3.5 of Banakh's arXiv 1211.0717. (The supremum there is attained, because the left-invariant means form a weak* compact set.) With such an m for the set A ∪ B we get s(A ∪ B) = m(A ∪ B) <= m(A) + m(B) <= s(A) + s(B). This direction is due to Solecki.

(2) ⇒ (3). s(G) = 1, because each x lies in all copies of G. If s is subadditive, then s(A) + s(G \ A) >= 1 for every A.

(3) ⇒ (1). If G is not amenable, the cited theorem gives a set A such that A and G \ A are strongly completely syndetic. By the lemma, s(G \ A) = 0 and s(A) = 0. ∎
