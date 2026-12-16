---
rg: 2
id: rf-frobenius-stable-kazhdan-group-without-t2
kind: claim
title: For g at least 3 the integral symplectic similitude group GSp_2g(Z) is residually finite, finitely presented, Kazhdan and Frobenius stable, but does not have property (T_2)
distinct_from:
  blsw-real-lattice-frobenius-stability: that gives Frobenius stable lattices in connected groups; this is an index-two overgroup of the lattice Sp_2g(Z). It lies in a disconnected group, and it does not have (T_2).
  fournier-facio-universal-frobenius-stable-t-embedding: those groups are stable because they have no nontrivial Frobenius-approximable quotient, so they are not residually finite; this one is residually finite.
---
**Statement.** Let `g >= 3`, let `J` be the standard symplectic form on `Z^(2g)`, and let

    Gamma = GSp_2g(Z) = { A in GL_2g(Z) : A^T J A = eps(A) J,  eps(A) in {1,-1} }.

1. `Gamma` is finitely presented and residually finite, and has Kazhdan's property (T).
2. `Gamma` is Frobenius stable: every asymptotic homomorphism to unitary groups `U(d_n)`,
   measured in the unnormalized Frobenius norm, is pointwise close to a sequence of
   homomorphisms.
3. `H^2(Gamma; C_eps)` is not zero, where `C_eps` is the one-dimensional unitary
   representation given by the nontrivial character `eps : Gamma -> {1,-1}`.

The representation `C_eps` has no nonzero invariant vector. So `Gamma` does not have
property (T_2), already in degree 2 and with one-dimensional coefficients.

**A second example, without (T).** The free product `Sp_2g(Z) * Z/2` with `g >= 3` is also
finitely presented, residually finite and Frobenius stable. Its second cohomology is not zero
in the sign character of `Z/2`, extended by the trivial map on `Sp_2g(Z)`.

**Conventions** (Bader--Sauer). A group has `[T_n]` if `H^i(Gamma; V) = 0` for every unitary
representation `V` and `1 <= i <= n`. It has `(T_n)` if this holds for every `V` without
nonzero invariant vectors.

**The question it answers.** F. Fournier-Facio, *Stability, approximable quotients, and higher
property (T)*, arXiv:2512.09180v2 (8 June 2026), Question E: "Does there exist a (finitely
presented) *residually finite* Frobenius stable group that does not have (T_2)?" The answer is
yes. We found no earlier answer in arXiv, Semantic Scholar, OpenAlex and web searches on
2026-12-15.

**About the reading of the question.** Property `(T_2)` contains `(T_1)`, which is (T). Nontrivial
free groups are residually finite and Frobenius stable and do not have (T), so with this definition
they already lack `(T_2)`. The paper also describes `(T_2)` in words as the vanishing of second
cohomology in unitary representations without invariant vectors. With that description free
groups are not an answer. The group `Gamma` answers the question in both readings.

**Limits.** The subgroup `Sp_2g(Z)` of index 2 does have `(T_2)` (Bader--Sauer). So `Gamma` has
`(T_2)` virtually, and this is not an example in which every subgroup of finite index lacks `(T_2)`.
There is no conflict with the vanishing theorems of Bader--Sauer: they concern lattices in
connected groups, and `Gamma` is a lattice in the group of real `A` with
`A^T J A = J` or `-J`, which is not connected.
`z-one-half-is-frobenius-stable-with-nonzero-h2` is an elementary example in degree 2 that is not
finitely generated.
