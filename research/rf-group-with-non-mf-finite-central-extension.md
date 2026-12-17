---
rg: 2
id: rf-group-with-non-mf-finite-central-extension
kind: claim
title: "A residually finite group can have a central extension by a group of order two that is sofic but not MF"
distinct_from:
  mf-passes-down-but-not-up-along-finite-kernels: "There the quotient is MF but not residually finite, and the case of a residually finite quotient was left open; it is settled here. Lemma C here shows that the argument used there cannot work over a residually finite quotient."
  deligne-sp2g-covers-mf-radical-is-2z-at-genus-three: "That is the open statement for the covers of Sp(2g,Z). Here the residually finite group is built for the purpose; nothing is said about lattices."
  central-quotients-of-residually-finite-groups-are-mf: "That says that quotients of residually finite groups by central subgroups are MF. Here the central subgroup is the kernel, and the quotient is residually finite."
  deligne-cover-compression-defects-are-trivial: "That is the conclusion of Lemma C for the Deligne covers. Here it is for all finite central extensions of residually finite groups, together with a way around it."
---

*MF* means: the group embeds in the unitary group of some *norm corona* `prod_n M_(d_n)(C) / directsum_n M_(d_n)(C)`, bounded sequences of matrices modulo sequences whose operator norm tends to `0`.

**In plain words.** A residually finite group is the best kind of group for finite pictures: every element other than `1` survives in some finite quotient. Double such a group by one central sign. Can matrices always imitate the double with small mistakes in the operator norm? No.

**Theorem A (a criterion).** Let `G` be a countable group with subgroups `P` and `S` that have Kazhdan's property (T), and let `t` be in `G` with `t P t^(-1) <= P`. Suppose that `t P t^(-1)` normalizes `S`. Let `b` in `G` commute with `S`, let `p` be in `P`, `s'` in `p S p^(-1)`, and suppose that `c = s' b s'^(-1) b^(-1)` is central in `G` and has order 2. Then every homomorphism from `G` to the unitary group of a norm corona maps `c` to `1`. So `G` is not MF.

**Theorem B (an example).** There is a finitely generated residually finite group `Q` and a central extension

`1 -> Z/2 -> G -> Q -> 1`

such that `G` is sofic and satisfies the hypotheses of Theorem A with `c` the generator of `Z/2`. So `G` is not MF.

**Consequences.**

- `G` and `Q x Z/2` have the same unlabelled Cayley graph for suitable finite generating sets. The second group is residually finite, the first is not even MF. They are quasi-isometric, measure equivalent and commensurable up to finite kernels.
- `<c>` is exactly the set of elements that every homomorphism from `G` to the unitary group of a norm corona maps to `1`, because `Q` is residually finite and so MF.
- Finite central extensions of residually finite groups are not always MF. So MF for such an extension needs a hypothesis on the extension, and not only on the quotient.

**The group.** Let `A` be the ring of polynomials with integer coefficients in the powers `x^r`, `r >= 0` in `Z[1/2]`, and `sigma` its automorphism `x -> x^2`. Let `V = EL_3(A) x| <t>`, where `t` acts by `sigma`. Then `P = EL_3(Z[x])` has property (T), and `t P t^(-1) = EL_3(Z[x^2])`. Let `x` act on `B = Z[2^(1/2), 2^(1/4), ...]` as multiplication by the square root of 2. Then `x^2` acts as 2, and so `t P t^(-1)` preserves `Z^3` in `B^3`, but `P` does not.

Let `Gamma` be the group of the matrices in `SL_3(Z)` with first row `(1,0,0)` modulo 2. It acts on a second factor `Z^3`, and we put `S = (Z^3 tensor Z^3) x| Gamma` and `S_B = (B^3 tensor Z^3) x| Gamma`. So `S <= S_B`, `S` has property (T), and `t P t^(-1)` normalizes `S`. The group `Q` contains `V`, `S_B`, and an involution `b` that commutes with `S_B`. In `G` it commutes with `S_B` only up to a sign: `b s b^(-1) = s c^(chi(s))`, where `chi` maps `(beta_1, beta_2, beta_3) tensor (v_1, v_2, v_3)` to `lambda(beta_1) v_1` modulo 2, and `lambda(beta)` is the coefficient of the square root of 2 in `beta`. This sign is trivial on `S`, but not on `p S p^(-1)` for `p = e_12(x)`.

**Why finite quotients do not see the sign.** In a finite quotient of `G` the groups `P` and `t P t^(-1)` have the same number of elements, so they have the same image. So `P` normalizes the image of `S`. So `b`, which commutes with `S`, commutes with the image of `p S p^(-1)` too, and the sign is `1`. For example, the finite quotients of `Q` that we use replace the square root of 2 by an integer modulo a prime.

**Why matrices do not see it either.** All matrices that commute with `S` form an algebra. It is preserved by `t P t^(-1)`. In a space of finite dimension the vectors fixed by `P` and by `t P t^(-1)` are the same, also up to small errors, and we apply this to the *projection onto this algebra*, as one vector. So the algebra is preserved by `P` too, up to a small part of its dimension. But multiplication by `b` maps the algebra to itself, and it maps the image of the algebra under `p` to a space perpendicular to that image. An algebra and its image under `p` that are almost equal cannot behave so differently.

**Lemma C (why one step is not enough).** Let `G` be a central extension of a residually finite group by a finite group, `P` a finitely generated subgroup of `G`, and `t P t^(-1) <= P`. Then every element of `G` that commutes with `t P t^(-1)` commutes with `P`.

So the usual argument, with one Kazhdan group `P` and an element that commutes with `t P t^(-1)` and not with `P`, never applies here. This is why Theorem A uses a second Kazhdan group.

**A test.** Quotients of residually finite groups by central subgroups are MF (J. Carrion, M. Dadarlat and C. Eckhardt, https://arxiv.org/abs/1210.4050, Theorem 2.17). So in such a quotient the hypotheses of Theorem A must force `c = 1`. They do, and Section 6 of the proof shows it directly, without matrices.

**What was known.**

- *Groups that are not MF.* The first one is due to Sauers. A written proof and a complete Lean proof that such groups exist have been public in this repository since 13 August 2026; a Lean proof was registered at Palomar on 24 August 2026 (dates and links: `finitely-presented-sofic-non-mf`). C. Eckhardt, https://arxiv.org/abs/2608.28772, Theorem 4.3, gave examples on 28 August 2026. The manuscript of this repository, "Non-MF groups" (`non_mf_groups_exist.tex`; cited in the appendix of https://arxiv.org/abs/2610.09524), has had other main examples since 24 August than on 13 August; what follows is about its present text. The manuscript has a sofic group that is not MF (Theorem B, Propositions 5.3 and 5.4), and soficity is proved there as here. That group is also a central extension by a group of order two, but its quotient is one of Eckhardt's wreath products, which is not MF. New here is that the quotient is residually finite. By Lemma C the criterion of that manuscript (Theorem 2.8) says nothing about our `G`.
- *The step used twice in Theorem A*, "a Kazhdan group and a smaller conjugate have the same fixed vectors in a finite C*-algebra", is Theorem 2.4 of the manuscript and Theorem 3.1 of Eckhardt's paper.
- *Deligne's extensions* are the classical finite central extensions of residually finite groups that are not residually finite. B. Bachner, A. Dogon and A. Lubotzky, https://arxiv.org/abs/2508.17392 (version 3), show that the `l`-adic ones are not MF if a conjecture on stability holds (Proposition 1.5 and Conjecture 1.8 there). The conjecture says nothing about the finite covers of `Sp(2g,Z)`, `g >= 3`, whose second cohomology with complex coefficients is not `0`. We know of no unconditional proof for any of them.
- *Other norms.* For the Schatten norms with `p < infinity` there are such examples among central extensions of lattices, see the end of the appendix of https://arxiv.org/abs/2610.09524. The operator norm is not claimed there.

Eleven web searches on 16 December 2026 (four by the author, seven by the reader) and the titles in this repository gave no earlier example, and no earlier use of the projection onto a commutant as one vector. No priority is claimed.

**Open.** Is there a finitely presented example? What about the covers of `Sp(2g,Z)`? Is there such an extension that is not hyperlinear? (`G` is sofic.)

**Status.** Written proof by an AI agent, read by one AI reader, who recomputed every step of Sections 1 to 5 and found no error. The repairs of the text that the reader proposed, and Section 6, whose argument is the reader's, were written afterwards and have not been read again. No human expert and no proof assistant has checked it.
