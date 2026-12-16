---
rg: 2
id: hnn-over-noncongruence-kernel-is-nonsofic
kind: claim
title: Flexible stability of SL_6(Z) gives finitely presented nonsofic groups with central kernel of order 2, 4 or 6 and residually finite quotient
distinct_from:
  explicit-z7-extension-nonsofic-if-sl9-stable: that is one example over SL_9(Z[1/2]), whose stability is not known; this is the general criterion and an example over SL_6(Z), whose flexible stability is a theorem of Thom.
---

**Criterion.** Let `Q` be a countable group that is flexibly stable in permutations, `M` a subgroup, `A` a finite abelian group and `chi : M -> A` a nontrivial homomorphism with kernel `M_0`. Suppose that `M_0` has property (T) and that

(D) `M_0 K = M K` for every normal subgroup `K` of finite index in `Q`.

Then the group

`E = < Q x A, z | z a z^(-1) = a for a in A,  z m z^(-1) = m chi(m) for m in M >`

is nonsofic. Moreover `A` embeds in `E` as a central subgroup, and if `Q` is residually finite and `M` is closed in the profinite topology of `Q`, then `E/A` is residually finite.

**Example.** Let `F` be an imaginary quadratic field with ring of integers `O` and group of roots of unity `mu(F)`, of order `w = 2`, `4` or `6`. Let `Q = SL_6(Z)`, containing `SL_3(O)` through `O^3 = Z^6`. The congruence kernel of `SL_3(O)` is isomorphic to `mu(F)` (Bass, Milnor and Serre 1967). It gives a congruence subgroup `M` of `SL_3(O)` and a homomorphism from `M` onto a cyclic group `A` of order `w` whose
kernel is not a congruence subgroup and satisfies (D). So `E` is a finitely presented nonsofic group with central subgroup `A` of order `w` and residually finite quotient.

**Flexibly stable** means: for every sequence of maps `s_n : Q -> Sym(X_n)`, `X_n` finite, that is asymptotically multiplicative in the normalized Hamming distance, there are finite sets `Y_n` containing `X_n` with `|Y_n|/|X_n| -> 1` and actions of `Q` on `Y_n` that agree asymptotically, at every element of `Q`, with `s_n` extended by the identity.

**Trust.** The example uses the flexible stability of `SL(d,Z)` for `d >= 6`: Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), Theorem A(i). The criterion does not.

**Comparison.** Thom's paper gives nonsofic central extensions `E_g/mZ` of `Sp(2g,Z)`, `g >= 5`, `m >= 3`, using Deligne's theorem and an extension of the stability proof to the covering group. The example here uses only the statement of his Theorem A(i), and the finite kernel comes from the failure of the congruence subgroup property for `SL_3(O)`. His Corollary B gives nonsofic groups from
Theorem A(i) and the amalgams of Bowen and Burton (https://arxiv.org/abs/1906.02172); there no finite kernel with sofic quotient is given.
