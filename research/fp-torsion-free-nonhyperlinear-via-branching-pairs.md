---
rg: 2
id: fp-torsion-free-nonhyperlinear-via-branching-pairs
kind: route
title: "The double of a torsion-free Rips cover of a finitely presented branching pair"
target: fp-torsion-free-nonhyperlinear-bcc-group-exists
requires:
  - doubles-over-branching-kazhdan-pairs-nonhyperlinear
  - kun-thom-commutant-is-that-of-the-laurent-group
  - ollivier-wise-kazhdan-rips-construction
  - rips-doubles-satisfy-bc-with-coefficients
  - assembly-image-traces-are-integral-for-torsion-free-groups
---

This route does not use `kazhdan-commutants-are-internal`, and it gives a second witness for the target.

**1. A finitely presented branching pair.** By the second required claim, with `q = 2` and `r = d = 3`, a Kun--Thom group contains a branching pair `(A_0, D_0)` with `A_0 = EL_3(F_2[x_1, x_2, x_3])` and `D_0 = EL_3(F_2[x_1, x_2^(-1), x_3])`. Both have property (T), and `D_0` is not contained in `A_0`. By the last part of the first required claim there is a finitely presented group `Q` with a branching pair `(A, D)` of groups with property (T), where `D` is not contained in `A`.

**2. The torsion-free cover.** The construction of Ollivier and Wise gives an exact sequence `1 -> K -> E -> Q -> 1` with `E` finitely presented, torsion-free, of cohomological dimension at most 2, and `K` with property (T). Let `A'`, `D'` be the preimages of `A`, `D` in `E`. As extensions of groups with property (T) by `K` they have property (T); so they are finitely generated. If `g'` in `E` maps to `g`, then `g'D'g'^(-1)` is the preimage of `gDg^(-1)`, and the same holds for `A'`. So lifts of `y, x_1, x_2` show that `(A', D')` is a branching pair in `E`, and `D'` is not contained in `A'`.

**3. The double.** Let `P = E *_(A') E`. By the first required claim `P` is not hyperlinear. It is finitely presented, since `E` is and `A'` is finitely generated. It acts on a tree whose vertex stabilizers are conjugates of the two copies of `E`; an element of finite order fixes a vertex, so `P` is torsion-free. The same action gives `cd P <= max(cd E, cd A' + 1) <= 3`. By `rips-doubles-satisfy-bc-with-coefficients`, applied to the subgroup `A` of `Q`, `P` satisfies the Baum--Connes conjecture with coefficients. By the last required claim the canonical trace on `K_0` of the reduced C*-algebra of `P` has integer values. The trace is faithful, so there are no projections in this algebra except 0 and 1. ∎
