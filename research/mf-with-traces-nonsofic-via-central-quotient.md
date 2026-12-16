---
rg: 2
id: mf-with-traces-nonsofic-via-central-quotient
kind: route
title: The dyadic de Cornulier--Thom group is a central quotient of a residually finite matrix group
target: finitely-presented-kazhdan-mf-with-traces-nonsofic-group
requires: [fc-central-quotients-of-rf-groups-are-mf-with-traces, dyadic-de-cornulier-thom-group-is-nonsofic, maximal-group-cstar-infinite-under-strict-compression]
---

- **MF with traces.** `K_0(Z[1/2])` is a countable group of matrices over `Z[1/2]`. A nonzero element of `Z[1/2]` is divisible by only finitely many odd primes, so reduction
  modulo odd primes shows that it is residually finite. The subgroup `z(Z)` is central. Apply the first requirement.
- **Not sofic.** This is the second requirement.
- **Finitely presented, with property (T).** `K_0(Z[1/2])` is the group `Gamma` of de Cornulier, arXiv:math/0502140v4, Definition 2.4, for `p = 2` and block sizes
  `(n_1, n_2, n_3, n_4) = (1, 3, 3, 1)`; his condition is `n_2, n_3 >= 3`. His subgroup `Z` is the center of `G(Z)`, which here is `z(Z)`. Property (T) of `Gamma/Z` is his Proposition 2.7. Finite presentation of
  `Gamma` is proved in his Section 3, with Abels' criterion in the corrected form of version 4, and `Gamma/Z` is then finitely presented because `Z` is cyclic. Thom, arXiv:0810.2180,
  Section 3.1, states both properties for this group.
- **The full C*-algebra is infinite.** In `K_0(Z[1/2])` let `L` be the group of matrices that have a block `B` in `SL_3(Z)` in rows and columns 5 to 7, a row `w` in `Z^3` in row 2, columns 5 to 7, and otherwise the entries of the identity matrix. Then `L` is isomorphic to
  `Z^3 x| SL_3(Z)`, which has property (T). Let `h = diag(1, 2, 1/2, 1, 1, 1, 1, 1)`. It commutes with the block `B` and multiplies `w` by `2`, so `h L h^-1` is a subgroup of index 8 in `L`. `L` meets
  the center only in `1`, so the same holds in `K`. The third requirement says that `C*(K)` is infinite; for `L` and `h` this is Eckhardt, arXiv:2608.28772, Theorem 3.1 with Example 3.2. MF algebras are stably finite, so `C*(K)` is not MF.
