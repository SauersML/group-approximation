---
rg: 2
id: quantum-expander-pairs-in-every-dimension-citation
kind: route
title: Hastings's random quantum expanders in large dimension, and irreducible pairs in small dimension
target: quantum-expander-pairs-in-every-dimension
requires: []
---
Established by citation and an elementary remark. M. B. Hastings, *Random unitaries give quantum expanders*, Phys. Rev. A 76 (2007) 032315, https://arxiv.org/abs/0706.0556, main result in the Hermitian case: for even D >= 4 let U(1),...,U(D/2) be independent Haar unitaries in U(N) and U(s+D/2) = U(s)^*. Then for every e > 0 the probability that the second largest absolute value of an eigenvalue of E(M) = (1/D) sum_s U(s)^* M U(s) is within e of 2 (D-1)^(1/2)/D tends to 1 as N tends to infinity.

Take D = 4: the limit is 3^(1/2)/2 < 0.87. So there is m_0 such that for every m >= m_0 there are w_1, w_2 in U(m) for which E is self-adjoint on the space of matrices with trace zero and has norm at most 0.9 there. For tr y = 0 this gives

(1/4) ( 2||[w_1,y]||_2^2 + 2||[w_2,y]||_2^2 ) = 2 <y - E(y), y> >= 0.2 ||y||_2^2,

because ||[w,y]||_2^2 = 2||y||_2^2 - <w y w^*, y> - <w^* y w, y>. So the maximum in the claim is at least 0.4 ||y||_2.

For each of the finitely many m < m_0 choose w_1, w_2 in U(m) that generate M_m as an algebra (diagonal with distinct entries, and a cyclic permutation matrix). Their joint commutant is the scalars, so by compactness of the unit sphere of the trace-zero matrices the claim holds with some positive constant for that m. Take c to be the least of these finitely many constants and 0.4. For m = 1 the condition is empty.
