---
rg: 2
id: diagonal-projection-catches-almost-central-operators
kind: claim
title: If the heat flow killed on a diagonal projection decays, then a slightly larger diagonal projection of small trace has uniformly large overlap with every almost central operator, of whatever rank
---
Let tr be the normalised trace and ||x||_2 = tr(x*x)^(1/2) the normalised Hilbert-Schmidt norm on M_d, let T_1,...,T_n be unitaries in M_d, let (xi_i) be an orthonormal basis of C^d and let f be a projection that is diagonal in this basis. On M_d consider the positive operator

L x = sum_j ( 2x - T_j x T_j^* - T_j^* x T_j ) + f x + x f, and for t >= 0 put h_t = e^{-tL}(1).

**Claim.** There is an absolute constant c > 0 with the following property. Let K be a power of 2, let t >= 1, and suppose ||h_t||_2^2 <= c K^-2. Then there is a projection e >= f, diagonal in the basis (xi_i), with tr e <= tr f + 2/K, such that for every self-adjoint x in M_d

max_j ||[T_j,x]||_2 + ||x e||_2 >= k ||x||_2, where k = c / (n t K).

The constants do not depend on d. The statement is of interest for operators x supported on a subspace of very small dimension: averaging or random choices of e lose a factor log d there.
