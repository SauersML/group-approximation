---
rg: 2
id: hyperbolic-factors-kill-compression-witnesses
kind: claim
title: "The compression and branching obstructions to hyperlinearity hold automatically in every matrix algebra over the von Neumann algebra of a hyperbolic group"
distinct_from:
  hyperbolic-local-embedding-kills-compression-certificates: "That excludes the witnesses as groups that embed locally into hyperbolic groups; this excludes them as groups of unitary matrices over the group ring or the von Neumann algebra of a hyperbolic group, where commuting relations need not come from the group."
  expander-matching-mechanism-has-no-hyperbolic-instance: "That is about Kazhdan subgroups of a hyperbolic group; this is about Kazhdan groups of unitaries over its von Neumann algebra."
  solid-algebras-normalize-kazhdan-commutants: "That is the general theorem for solid algebras; this is the instance for hyperbolic groups and its meaning for the nonhyperlinearity question."
---

Let `Gamma` be a word-hyperbolic group, `k >= 1`, `q` a nonzero projection in `M_k(L(Gamma))`, and `N = q M_k(L(Gamma)) q`. For
`q = 1`, `U(N)` contains every group of unitary `k x k` matrices over `C[Gamma]`.

## Statement

1. **Compression.** Let `L` be a group, `H <= L` a countable subgroup with property (T), `t in L` with `t H t^-1 <= H`, and
   `c in C_L(H)`. Then every homomorphism `rho : L -> U(N)` satisfies `[rho(t c t^-1), rho(h)] = 1` for all `h in H`. If
   `t c t^-1` does not centralize `H` in `L`, then `rho` is not injective. If moreover `L` is simple, `rho` is trivial.
2. **Doubles.** Let `H <= G` with `H` countable with property (T), and let `t in G` with `t H t^-1 < H` strictly. Then no
   homomorphism `G *_H G -> U(N)` is injective. All of them kill one fixed nontrivial element. This covers every
   non-hyperlinear double of Alekseev--Liu--Thom, arXiv:2609.37761v2, Corollary C.
3. **Branching pairs.** Let `A` and `D` be countable Kazhdan subgroups of a group `L` that commute elementwise. Suppose that
   for some `x_1, x_2, y in L` we have `x D x^-1 <= A` for `x in {x_1, x_2, x_1^-1 x_2}` and `y A y^-1 <= D`. Then `rho(A)` and
   `rho(D)` are abelian for every homomorphism `rho : L -> U(N)`.

The element used in item 2 is, up to inversion, the one in Thom, arXiv:2609.27795, proof of Theorem 1.3. A subgroup `H` is
**infranormal** in `G` if `{ t in G : t H t^-1 <= H }` generates `G`.

## What this means for `nonhyperlinear-hyperbolic-group`

A countable group `Gamma` is hyperlinear exactly when `L(Gamma)` embeds in a tracial ultraproduct of matrix algebras (Ozawa,
*About the QWEP conjecture*, 2004, Proposition 7.1). So a proof that a hyperbolic group is not hyperlinear must use a property
of matrix ultraproducts that `L(Gamma)` violates; Douglas--Mghirbi (cited below) make this point too. Two natural candidates come from the results of autumn 2026.

- **From non-hyperlinear groups: compression.** If `G` and `H` are Kazhdan and `H` is infranormal in `G`, then for every homomorphism
  `rho` of `G` to the unitary group of a matrix ultraproduct, `rho(G)` normalizes the commutant of `rho(H)` (Thom, arXiv:2609.27795,
  Theorem 1.2, with Alekseev--Liu--Thom, Theorem B). The proof of
  non-hyperlinearity needs a group in which this fails. A hyperbolic group has too few commuting elements to
  be such a group (`hyperbolic-local-embedding-kills-compression-certificates`). One could still hope to find such a group among the
  unitary matrices over `L(Gamma)`, just as the proofs that some hyperbolic groups are nonsofic use matrices over the group ring
  and not only group elements. Items 1 and 2 exclude that. Item 3 does the same for the related criterion
  `branching-kazhdan-pairs-are-not-hyperlinear` (see also `branching-kazhdan-pairs-are-not-mf` and `branching-pair-hypotheses-are-sharp`):
  a branching pair of Kazhdan groups has abelian image in the unitaries over `L(Gamma)`, and in particular in `Gamma`. In fact `L(Gamma)` obeys a stronger rule than matrix ultraproducts do: a single compression suffices,
  and `G` need not be Kazhdan. In matrix ultraproducts that stronger rule is false (see `solid-algebras-normalize-kazhdan-commutants`).
- **From nonsofic hyperbolic groups: rank.** That proof uses three things that are not available for unitary matrices: a finite field, integer
  matrices (or bounded denominators), and the fact that a small error is an error of small rank. Douglas--Mghirbi, *Non-soficity of OpenAI's
  torsion-free hyperbolic group* (version 1.2.1, November 2026, https://finite.works/papers/non-sofic-v1.2.1.pdf), Section 5, say this
  for OpenAI's group `G`. Their Proposition 5.2 shows that `L(G)` satisfies the trace and factorization steps exactly and the rank
  inequality of the certificate with the opposite sign. So such an argument would need a proof of that inequality for approximate
  unitary matrices. None is known. This part is theirs, not ours.

So the compression obstruction for Kazhdan `H` cannot be fed with exact relations between unitaries over one `L(Gamma)`, and the rank
obstruction has no unitary version so far. This does not show that hyperbolic groups are hyperlinear.

## What is left open

The claim is about exact homomorphisms into matrices over one `L(Gamma)`. Let `H < G` both be Kazhdan, with `H` infranormal and not
normal in `G`. An injective homomorphism of `G *_H G` into either of the following would still give a hyperbolic group that is not
hyperlinear. Neither is excluded here.

- The unitary group of a tracial ultraproduct of algebras `M_(k_n)(L(Gamma_n))` with `Gamma_n` hyperbolic.
- The unitary group of `M_k(L(Gamma_1 x Gamma_2))` with `Gamma_1`, `Gamma_2` hyperbolic. This algebra is not solid if both groups are
  infinite and one is non-elementary. Direct products of hyperlinear groups are hyperlinear.

Not Lean-verified.
