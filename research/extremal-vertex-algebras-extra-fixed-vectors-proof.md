---
rg: 2
id: extremal-vertex-algebras-extra-fixed-vectors-proof
kind: route
title: "Proof: products of two vectors of weight a are injective up to weight 4a, and Cauchy-Schwarz for multiplicities"
target: extremal-vertex-algebras-extra-fixed-vectors
requires: []
---

Notation as on the page `extremal-vertex-algebras-extra-fixed-vectors`. J1, J3, J4, O'N, Ly, Ru are the six groups; J = q^-1 + 196884 q + ...

## Proof

**Lemma.** Let V be a simple self-dual VOA of CFT type with V_1 = 0, G a finite group of automorphisms, a >= 2. Then
        sum_{s = 0..4a} dim V_s^G >= (dim V_a)^2 / |G|.
*Proof.* Let phi map V_a (x) V_a to the sum of the V_s, 0 <= s <= 4a, with components u (x) v -> u_(2a-1-s) v. phi commutes with G. It is injective: let t = sum u_i (x) v_i be in the kernel.
For u', v' in V_a put f(z,w) = sum_i (v', Y(u',w) Y(u_i,z) v_i). The poles at z = 0, w = 0 and z = w have order at most 2a, and f is homogeneous of degree -2a; so
f = P(z,w) / (z^2a w^2a (z-w)^2a), P a homogeneous polynomial of degree 4a. Since sum_i Y(u_i,z) v_i = sum_s z^{s-2a} (component s of phi(t)), z^2a f(z,1) vanishes to order at least 4a+1 at z = 0. So P = 0 and f = 0.
In the region |z| > |w| the same function is sum_i (v', Y(u_i,z) Y(u',w) v_i). Its coefficient at w^{-2a} z^0 is sum_i B(u',v_i) (v',u_i), where u'_(2a-1) v = B(u',v) 1. As V_1 = 0, L_1 V_1 = 0, so V has an invariant form; it is non-degenerate on V_a.
So is B: as V_1 = 0, V_a is the direct sum of the L_{-1}^j Q_h, Q_h the quasi-primary vectors of weight h = a - j > 0, and B(u',v) = (-1)^a (S u', v), S = sum_m L_{-1}^m L_1^m / m!^2, which is the number
sum_m C(j,m) C(2h+j-1,m) = C(2h+2j-1, j), not 0, on L_{-1}^j Q_h. So t = 0.
G fixes 1 and omega, so it preserves the form, and V_a is self-dual as a G-module and dim (V_a (x) V_a)^G = sum m_r^2, where m_r is the multiplicity in V_a of the irreducible module r of G. Finally
(dim V_a)^2 = (sum m_r dim r)^2 <= (sum m_r^2) (sum (dim r)^2) = (sum m_r^2) |G|. QED

*The numbers.* If G does not act faithfully, take its image; this makes |G| smaller. The Virasoro vacuum module has no further relations, as c = 24k > 1. If G fixes only vectors of the Virasoro subalgebra in weights up to 4a, the left side is sum_s (p(s) - p(s-1)) = p(4a). So G fixes another vector of weight at most 4a as soon as (dim V_a)^2 > |J4| p(4a), |J4| < 8.7 * 10^19.
Let c(n) be the coefficients of J. ch V = q^-k (1 + ...) is a polynomial in J with polar part that of q^-k prod_{n>=2} (1-q^n)^-1. So ch V = sum_{m=0..k} p_m J_m, J_0 = 1, J_m = q^-m + O(q), p_m >= 0, p_k = 1. J_m = m T_m J has
coefficients sum_{d | (m,n)} (m/d) c(mn/d^2) >= m c(mn). So dim V_{n+k} >= k c(kn).
- k = 2, a = 5: 2 c(6) > 8.5 * 10^12.  k = 3, a = 5: 3 c(6) > 1.2 * 10^13.  Needed: sqrt(|J4| p(20)) < 2.4 * 10^11. Weight at most 20.
- k = 4, a = 6: 4 c(8) > 1.6 * 10^15.  k = 5, a = 6: 5 c(5) > 1.6 * 10^12.  Needed: sqrt(|J4| p(24)) < 3.8 * 10^11. Weight at most 24.
- k >= 6, a = k+1: dim V_a >= k c(k). With c(n) >= exp(4 pi sqrt n)/(2 sqrt2 n^{3/4}) (from c(n) = exp(4 pi sqrt n)/(sqrt2 n^{3/4}) (1 - 3/(32 pi sqrt n) + e_n), |e_n| <= 0.055/n: Brisebarre-Philibert, J. Ramanujan Math. Soc. 20 (2005) 255-282,
  as quoted by Jenkins-Pratt, arXiv 1408.1083, (1.3); original not opened) and p(n) <= exp(pi sqrt(2n/3)), log(k c(k)) - (1/2) log(|J4| p(4k+4)) is at least
  4 pi sqrt k + (1/4) log k - log(2 sqrt2) - 22.96 - pi sqrt(2(k+1)/3), which is more than 0.4 at k = 6 and increases with k. Weight at most 4k + 4.
(c(5) = 333202640600, c(6) = 4252023300096, c(8) = 401490886656000, p(20) = 627, p(24) = 1575.) QED
