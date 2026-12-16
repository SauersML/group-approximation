---
rg: 2
id: frankl-karpas-external-shadow-proof
kind: route
title: Kotlov's component theorem from a square-zero matrix in characteristic two, then one missing direction per component
target: frankl-karpas-external-shadow
requires: []
---
Identify subsets of [n] with the vertices of the cube Q_n. An edge in direction i joins A and A ∪ {i}, i not in A.

Step 1 (Kotlov's theorem). Let V be a set of more than 2^(n-1) vertices. Then some connected component of the induced subgraph Q_n[V] contains an edge in every direction 1, ..., n.

Proof. Let R = F_2[t, w_1, ..., w_n], a polynomial ring and so a domain. Let X_i be the 2^n by 2^n permutation matrix that exchanges A and A Δ {i}. Put M = t I + sum_i w_i X_i, a matrix over R. The X_i commute, X_i^2 = I, and the characteristic is two, so

    M^2 = (t^2 + sum_i w_i^2) I = s^2 I,   s = t + w_1 + ... + w_n.

Substitute t = w_1 + ... + w_n. Over the field F_2(w_1, ..., w_n) the matrix then satisfies M^2 = 0, so its image lies in its kernel and its rank is at most 2^(n-1). Hence every minor of size larger than 2^(n-1) vanishes after the substitution. The principal minor p = det M[V,V] lies in R and is such a minor. So p vanishes at t = w_1 + ... + w_n, and s, which is monic of degree one in t, divides p in R.

The entry of M at (A, B) is t if A = B, w_i if A and B are joined by an edge in direction i, and 0 otherwise. So M[V,V] is block diagonal along the components C_1, ..., C_q of Q_n[V], and p is the product of the p_C = det M[C,C]. The polynomial s has degree one, so it is irreducible, and it is prime because R is a unique factorisation domain. So s divides p_C for some component C. Now p_C is monic in t of degree |C|, so it is not zero. Write p_C = s q with q ≠ 0. For each i the degree in w_i is additive in a domain, so p_C has degree at least one in w_i. But p_C involves w_i only if C has an edge in direction i. So C has edges in all directions.

Step 2 (the family). Let T be the set of all A not in G with A minus {i} in G for some i in A. We may assume T is not empty.

(i) For A in T the element i is unique; call it c(A). If A minus {i} and A minus {j} were in G with i ≠ j, their union A would be in G.

(ii) Let A and B = A minus {k} both be in T, k in A. Then k ≠ c(A), since A minus {c(A)} is in G and B is not. We show c(B) = c(A). Put i = c(A) and j = c(B), and suppose i ≠ j. As k ≠ i, the element i is in B, and as i ≠ j it is in B minus {j}. Now A minus {i} and B minus {j} are both in G, and their union contains A minus {i} and i and is contained in A, so it equals A. So A is in G, a contradiction.

By (ii) the function c is constant on every component C of Q_n[T], and C has no edge in the direction c(C). So no component has edges in all n directions, and by Step 1, |T| <= 2^(n-1).
