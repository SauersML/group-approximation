---
rg: 2
id: fp-rf-apapa-groups-satisfy-boone-higman
kind: claim
title: Finitely presented residually finite groups in the variety A_p^2 A embed in finitely presented simple groups
distinct_from:
  fp-residually-finite-boone-higman: that is Problem 5.3(12), every finitely presented residually finite group; this restricts to groups lying in the product variety A_p^2 A (elementary abelian p-groups by elementary abelian p-groups by abelian), a strictly smaller class.
  fp-metabelian-groups-satisfy-boone-higman: that is the metabelian variety A^2, whose finitely generated members have easy word problems; this is the next product variety, A_p^2 A, which already contains finitely presented residually finite groups with arbitrarily hard word problems.
  boone-higman-conjecture: that quantifies over all finitely generated groups with solvable word problem; this only over finitely presented residually finite groups in A_p^2 A.
artifacts:
  - research/artifacts/bh-complex-wp-apapa-reduction-2026-09-13.md
---

**ESTABLISHED (2026-12-15)** by the route `fp-rf-apapa-bh-from-fp-rf-boone-higman`. It is a consequence of the Boone--Higman
theorem. It uses OpenAI's proof of the Boone--Higman conjecture (`boone-higman-conjecture`). The text below was written
while this was open. It still matters for explicit or smaller hosts and for limits on particular methods.

Let `p` be a prime and let `A_p^2 A` be the product variety of
groups `G` with a normal series `1 <= T <= N <= G` where `T` and `N/T` are
abelian of exponent `p` and `G/N` is abelian. Every finitely presented
residually finite group in `A_p^2 A` embeds in a finitely presented simple
group.

## Why this class

- It is a special case of `fp-residually-finite-boone-higman`, by
  `fp-rf-apapa-bh-from-fp-rf-boone-higman`.
- It is the first rung above the metabelian case where Boone--Higman carries
  complexity. Kharlampovich--Myasnikov--Sapir (arXiv:1204.6506v5, §1.6, read
  from the PDF text 2026-09-13) say of their construction: "our group is a split
  extension of an elementary Abelian group of prime exponent by a metabelian
  group. Since every metabelian group has easy word problem and is residually
  finite, we can concentrate only on the elementary Abelian subgroup". So a
  Boone--Higman theorem for metabelian inputs, such as
  `fp-metabelian-groups-satisfy-boone-higman`, never forces a hard simple host.
- Their Theorem 4.19 (same source, pp. 26--27, verbatim): "For every recursive
  function f there exists a finitely presented residually finite group G from
  A2p A ∩ ZN3 A such that ρG (n) > f (n) for all n. In addition, we can assume
  that the word problem in G is as hard as the membership problem for any
  prescribed recursive set of natural numbers."
- By `complex-fp-simple-groups-from-apapa-rf-boone-higman`, this claim implies
  the OPEN root `fp-simple-groups-with-arbitrarily-complex-word-problem`. The
  root is the only complexity consequence of Boone--Higman recorded here, so this
  class is where a counterexample from word-problem complexity alone would have
  to live, and a proof for this class would remove that possibility.

## What is known about the class

- The hard examples are split extensions `T ⋊ (H_1^(H_2) ⋊ H_2)` with `T` and
  `H_1^(H_2)` elementary abelian of exponent `p` and `H_2` abelian (§4.1 of the
  source, Lemmas 4.4 and 4.5). The quotient `H_1^(H_2) ⋊ H_2` is finitely
  generated metabelian, so it lies in B_A by
  `fp-metabelian-groups-satisfy-boone-higman`. All the difficulty sits in the
  exponent-`p` module `T`, with generators indexed by configurations of a Minsky
  machine (for the exact basis see `kms-group-with-stop-relations-simulates-all-words`;
  Lemma 4.14 of the paper we could not follow in full).
- No hard group in this class is known to embed in a finitely presented simple
  group, a finitely presented self-similar group, or a group with a type (A)
  action. The quasi-linear route of the metabelian case cannot reach them: every
  finitely generated linear group has a logspace word problem, so their hosts
  share one recursive bound (`complexity-bounded-host-classes-are-not-universal`).

## Attempts

1. **Translation virtual endomorphism on the configuration module.** For a
   faithful self-similar action, and then Zaremsky's theorem
   (`fp-self-similar-groups-embed-in-fp-simple-groups`), it would suffice to find
   a finite-index subgroup `Q_1` and a homomorphism `Q_1 -> G` with trivial core.
   The natural candidate shifts every counter of a configuration down by a
   constant on the finite-index normal subgroup `T(V_R)` of Lemma 4.15 and fixes
   the metabelian letters. Minsky add and subtract commands commute with that
   shift, but zero tests do not, and in the construction the zero-status bits are
   carried by the `A`-letters (relations G5 and G8). So the map is not a
   homomorphism. *Dies as stated.* Machines whose zero tests are invisible to the
   shift were not examined.
2. **Module into finite lamps over a type (A) actor.** Finite lamps over a type (A)
   actor stay of type (A) (`bh-type-a-class-closed-under-permutational-lamp-wreaths`),
   so it would suffice to put `M` in an actor and `T` in the lamps. *Dies for
   abelian lamps:* by `kms-configuration-modules-avoid-abelian-lamp-bases`, every
   embedding of `G(MM_k)` into an abelian-lamp permutational wreath product sends
   each `x(q_j)` outside the base. The reason is that `a'_1` acts as `a_1 - 1` on
   the configuration submodule while the `a_1`-orbit of `x(q_j)` spans an
   infinite-dimensional space (`invertible-difference-modules-are-not-permutation-submodules`).
   Nonabelian finite lamps and non-base placements were not examined.
3. **Nonabelian finite lamps and finitary placements.** *Dead* (2026-09-13).
   - By `kms-configuration-letters-avoid-finite-orbit-placements`, take any action of an
     overgroup of `G(MM_k)` in which the `<a_1, a'_1>`-submodule `V` generated by
     `x(q_j)` acts faithfully. Then `V` has an infinite orbit, or `x(q_j)` moves points in
     infinitely many `V`-orbits.
   - So `x(q_j)` is never a finitary permutation. It never lies in the base of
     `B wr_Omega Q` for a finite lamp group `B`, abelian or not.
   - The lemma, `finite-orbit-actions-carry-no-invertible-difference-module`, is sharp.
     `<x(q_j), a_1, a'_1>` is Baumslag's group `F_p[t^(±1), (t-1)^(-1)] x| Z^2`, which has
     faithful actions satisfying either finiteness hypothesis alone and already lies in
     `B_A`.
   - What remains are placements where `V` has infinite orbits or infinite orbit
     support: translations, or germs.
4. **The natural affine actor.** *Dead* (2026-09-13).
   - `G(MM_k) = T x| H` maps onto `T_1 x| M` with `M <= Aut(T_1)`, by KMS Lemmas 4.10 and 4.11
     (corrected 16 December 2026: this map is not an isomorphism).
   - The letter automorphisms never shorten words. So the spans `U_n` over words with at
     least `n` a-letters, together with all machine words, are `M`-invariant and strictly
     decreasing.
   - So `M` has infinitely many orbits on `T_1`, and `H` on `T`, and the affine action is not of type (A)
     (`kms-natural-affine-actor-has-infinitely-many-orbits`).
   - Any affine host needs a module with finitely many submodules. Every surviving
     placement is a hard host, so it needs `type-a-actors-with-arbitrarily-hard-word-problem`.
   - Artifact: `research/artifacts/solve-bh-kms-lamps-2026-09-13.md`.
5. **Translations over commutative algebras.** *Dead for the hard members* (2026-09-13).
   - By `commutative-algebra-affine-groups-have-polynomial-word-problem`, every finitely
     generated subgroup of `S x| Aut_R(S)` has polynomial-time word problem. Here `R` is
     any finitely generated commutative algebra over a finite field and `S` any
     finitely generated `R`-module. This covers rings with nilpotents and torsion
     modules, which are not linear over a field.
   - So the class shares the bound `2^n`. By `kms-groups-avoid-commutative-algebra-affine-hosts`,
     some finitely presented residually finite group in `A_p^2 A` embeds in no such
     host: not in `GL_n(R)`, and not in the self-similar hosts `R^N x| E_N(R)` of the
     positive-characteristic linear case.
   - What survives:
     - affine or linear groups over non-commutative algebras carrying the Minsky
       semigroup. `T_1` is a module over the operator algebra generated by right
       multiplications `ρ_d`, the `A`-content projections and `ψ`, and this algebra is
       not commutative.
     - infinite-state self-similar groups;
     - germ placements outside the rational class.
     Any finitely presented type (A) or self-similar host among these settles
     `type-a-actors-with-arbitrarily-hard-word-problem` or
     `fp-self-similar-groups-with-arbitrarily-hard-word-problem`.
   - Artifact: `research/artifacts/solve-kms-self-similar-affine-2026-09-13.md`.
