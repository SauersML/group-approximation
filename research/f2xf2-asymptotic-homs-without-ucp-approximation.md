---
rg: 2
id: f2xf2-asymptotic-homs-without-ucp-approximation
kind: claim
title: F3 x F3 has operator-norm asymptotic homomorphisms into matrix algebras that are not close in Hilbert-Schmidt norm to any unital completely positive maps
distinct_from:
  f2xf2-full-cstar-algebra-fails-llp: that is the consequence for the local lifting property; this is the finite-dimensional statement about matrices, which is what stability arguments use.
---
Let x_1,x_2,x_3 and y_1,y_2,y_3 be the standard generators of the two factors of F_3 x F_3. There are matrix algebras N_k and unitaries a_{k,i}, b_{k,j} in N_k (1 <= i,j <= 3) such that

1. max_{i,j} || [a_{k,i}, b_{k,j}] || -> 0 in the operator norm, so that pi_k(g,h) = g(a_k) h(b_k) defines maps pi_k: F_3 x F_3 -> U(N_k) with || pi_k(uv) - pi_k(u) pi_k(v) || -> 0 for all u, v;
2. there is no sequence of unital completely positive maps phi_k: C*(F_3 x F_3) -> N_k with || phi_k(x_i) - a_{k,i} ||_2 -> 0 and || phi_k(y_j) - b_{k,j} ||_2 -> 0 for all i, j, where ||.||_2 is the normalised Hilbert-Schmidt norm.

**Trust.** This rests on an unrefereed preprint: A. Ioana, https://arxiv.org/abs/2611.36797 (27 November 2026), Proposition 4.1. Its abstract says that the result was obtained using ChatGPT.
