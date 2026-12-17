---
rg: 2
id: simple-nonhyperlinear-group-with-finite-asdim-proof
kind: route
title: "Glue the torsion-free group without matrix models freely into a simple group"
target: simple-nonhyperlinear-group-with-finite-asdim
requires:
  - every-group-glues-freely-into-a-simple-group
  - fp-torsion-free-nonhyperlinear-bcc-group-exists
  - ollivier-wise-kazhdan-rips-construction
  - rips-doubles-satisfy-bc-with-coefficients
  - assembly-image-traces-are-integral-for-torsion-free-groups
---

**The group.** Let `P` be the second witness on the page `fp-torsion-free-nonhyperlinear-bcc-group-exists` (route `fp-torsion-free-nonhyperlinear-via-branching-pairs`). It is finitely presented, torsion-free, not hyperlinear, `cd P <= 3`, and it satisfies the Baum-Connes conjecture with coefficients. It is a double `P = E *_(A') E`, where `E` is the finite construction of Ollivier and Wise over a finitely presented group (`rips-doubles-satisfy-bc-with-coefficients`): its graphical `Gr'(1/6)` presentation is finite. So `E` is hyperbolic (`ollivier-wise-kazhdan-rips-construction`), and `asdim E` is finite (Gromov; J. Roe, Proc. Amer. Math. Soc. 133 (2005)). By Dranishnikov's inequality (https://arxiv.org/abs/0705.2546, Theorem 2.1) `asdim P <= asdim E + 1`.

Let `S = (P * F_2) *_C F_2` be the simple group that `every-group-glues-freely-into-a-simple-group` gives for the finitely generated group `P`.

**1.** Subgroups of hyperlinear groups are hyperlinear, and `S` contains `P`. So `S` is not hyperlinear. The kernel of a homomorphism from `S` to a hyperlinear group `H` is `1` or `S`. If it is `1`, then `S` is a subgroup of `H`, which is impossible.

**2.** By part 2 of the theorem, for the properties torsion-free and `cd <= 3`.

**3.** By part 2 of the theorem, for the property "finitely generated with `asdim <= n`", where `n = max(2, asdim P)`. A finitely generated group of finite asymptotic dimension has property A (N. Higson and J. Roe, J. reine angew. Math. 519 (2000)), so it is exact and embeds coarsely into Hilbert space (G. Yu, Invent. Math. 139 (2000)).

**4.** By part 2 of the theorem for the Baum-Connes conjecture with coefficients. So the assembly map for `S` is onto. `S` is torsion-free, so by `assembly-image-traces-are-integral-for-torsion-free-groups` the canonical trace has integer values on `K_0` of the reduced C*-algebra. The trace of a projection lies between 0 and 1, and the trace is faithful. So the only projections are 0 and 1. QED
