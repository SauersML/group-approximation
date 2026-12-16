---
rg: 2
id: f2xf2-full-cstar-algebra-fails-llp
kind: claim
title: The full C*-algebra of every countable group containing F2 x F2 fails the local lifting property
distinct_from:
  simple-kazhdan-lef-group-c-star-fails-llp: that is one explicit simple Kazhdan group, by failure of residual finiteness; this covers all groups with a subgroup F2 x F2.
  f2xf2-asymptotic-homs-without-ucp-approximation: that is the statement about matrices from which this one follows.
---
Let G be a countable group that contains a subgroup isomorphic to F_2 x F_2 (equivalently, two elementwise commuting non-abelian free subgroups; they intersect trivially, because the intersection is central in both). Then the full group C*-algebra C*(G) does not have Kirchberg's local lifting property (LLP).

**Trust.** This rests on unrefereed preprints: A. Ioana, https://arxiv.org/abs/2611.36797 (27 November 2026), Theorem A, whose abstract says that the result was obtained using ChatGPT; independently J. Roydor, https://arxiv.org/abs/2611.31147, Theorem A, and Y. Ma, https://arxiv.org/abs/2612.03988, Corollary 2.

**Consequences for this graph.**

- For g >= 2 the lattice Sp_2g(Z) contains SL_2(Z) x SL_2(Z), so its full C*-algebra fails the LLP: `symplectic-lattice-full-cstar-algebras-fail-llp`.
- The mod-three twisted fibre of Sp_4(Z) fails it as well: `sp4-mod3-twisted-fibres-fail-llp`.
- The unit group of the binary Leavitt algebra over F_2 contains F_2 x F_2 (`leavitt-llp-permanence-fence`), so it fails the LLP too.
- The plan "a group that is Kazhdan, not residually finite and has the LLP is not hyperlinear" (`llp-non-rf-kazhdan-group-is-non-hyperlinear`) remains valid as an implication, but a candidate must not contain F_2 x F_2. This excludes Deligne's central extensions of Sp_2g(Z), g >= 2: the preimages of two elementwise commuting free groups have commutators in the centre, and after passing to the kernels of the resulting homomorphisms to the finite centre (or, for the infinite cyclic centre, to commutator subgroups) they contain lifts that commute elementwise. It does not by itself exclude lattices in which commuting free subgroups do not occur.
- It answers Fournier-Facio and Willett's Question 1.6 (arXiv 2603.18456v2) negatively, for the local lifting property.
