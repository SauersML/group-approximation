---
rg: 2
id: abelianized-cover-locally-indicable-iff-no-perfect
kind: claim
title: F/[R,R] is locally indicable exactly when F/R has no nontrivial finitely generated perfect subgroup; for infinite free Burnside groups F/R it is not left-orderable
distinct_from:
  free-abelianized-cover-is-torsion-free: that is Higman's lemma, that F/[R,R] has no torsion, for every F/R; here the question is when F/[R,R] has the stronger properties of being locally indicable or left-orderable, and the answer depends on F/R
  abelianized-cover-commutator-is-finitely-generated-perfect: that treats finitely presented groups without nontrivial maps to MF groups; step 2 below is the same fact for every finitely generated perfect group, and it is used here for a criterion on orders
  left-orderable-groups-with-a-law-are-locally-indicable: that is the theorem on laws, which is used here for the statements on left orders
---

*16 December 2026. Written by one AI agent. A second reader is asked for; until there is a review, please treat the proof as unread.*

`F` is a free group of any rank, `R` a normal subgroup, `G = F/R`, and `R' = [R,R]`. The group `F/R'` is torsion-free (Higman). A group is *locally indicable* if every finitely generated subgroup other than 1 maps onto `Z`. A group `P` is *perfect* if `P = [P,P]`.

**Theorem.** These are equivalent:

1. `F/[R,R]` is locally indicable;
2. no finitely generated subgroup of `F/R` other than 1 is perfect;
3. no finitely generated subgroup of `F/[R,R]` other than 1 is perfect.

So the answer depends only on the group `F/R`, not on the presentation.

**Corollary 1 (left orders).** Let `F/R` satisfy a law, or let it be amenable. Then `F/[R,R]` is left-orderable if and only if no finitely generated subgroup of `F/R` other than 1 is perfect.

**Corollary 2 (finite exponent).** Let `F/R` have finite exponent. Then `F/[R,R]` is left-orderable if and only if `F/R` is locally soluble.

**Corollary 3 (Burnside groups).** Let the free Burnside group `B(2,n) = F_2/N` be infinite, for example `n >= 665` odd. Then `F_2/[N,N]` is torsion-free and satisfies the law `[x^n, y^n] = 1`, but it is not left-orderable. It has no faithful action by orientation-preserving homeomorphisms on the line.

**Corollary 4 (finite groups).** Let `F/R` be finite. Then `F/[R,R]` is left-orderable if and only if `F/R` is soluble.

**Corollary 5.** The theorem also holds with the derived subgroups `R^(k)`, `k >= 1`, in place of `[R,R]`: all groups `F/R^(k)` are locally indicable, or none is.

**Corollary 6 (amenability).** These are equivalent:

- (i) there is a left-orderable group with a law that is not amenable;
- (ii) there is a group with a law that is not amenable and in which no finitely generated subgroup other than 1 is perfect.

For example, a residually soluble group with a law that is not amenable would give a left-orderable one. In (ii) torsion is allowed. Whether a finitely generated residually finite group with a law must be amenable is Problem 20.42 of the Kourovka Notebook (de Cornulier, Mann and Thom; [arXiv:1401.0300](https://arxiv.org/abs/1401.0300), seen in an excerpt). A counterexample there with soluble finite quotients would be of the kind (ii); one with perfect subgroups would not.

In the case of Corollary 4 with `F/R = A_5` and `F` of rank 2, the group `[F,F]/[R,R]` is a finitely generated perfect torsion-free group with a free abelian subgroup of rank 59 and index 60.

## Who asked

A. Navas, *Groups, orders, and laws*, Groups Geom. Dyn. 8 (2014), 863-882, [arXiv:1405.0912](https://arxiv.org/abs/1405.0912), Question (ii): for the free Burnside group `B(n) = F_2/N`, does `F_2/[N,N]` embed into `Homeo_+(R)`? Corollary 3 says no.

*Searched on 16 December 2026:* web searches with excerpts, our own graph, and a list of titles of results of OpenAI. We found no earlier answer and no earlier form of the theorem. Not read: the papers that cite Navas, one by one, and most of the book of Deroin, Navas and Rivas ([arXiv:1408.5805](https://arxiv.org/abs/1408.5805)).

*Finite `F/R`.* One direction of Corollary 4 is close to a known theorem. S. Kionke and J. Raimbault, *On geometric aspects of diffuse groups*, Doc. Math. 21 (2016), [arXiv:1411.6449](https://arxiv.org/abs/1411.6449), Theorem 3.5, show that a torsion-free crystallographic group with insoluble holonomy group is not diffuse, so not left-orderable (we saw the statement as quoted in [arXiv:1703.04972](https://arxiv.org/abs/1703.04972)). For soluble holonomy groups both cases occur among all torsion-free crystallographic groups; that `F/[R,R]` is always on the good side is what we did not find.

## Proof of the theorem

**Step 1: 2 implies 1.** Let `H` be a finitely generated subgroup of `F/R'` that does not map onto `Z`. Let `Q` be its image in `F/R`, and `E` the preimage of `Q` in `F`. Then `R <= E`, `E` is free, and `H <= E/R'`.

- `R' <= E'`, so there is a map `E/R' -> E/E'`. The group `E/E'` is free abelian. The image of `H` in it is finitely generated, free abelian, and not infinite, so it is 1. Hence `H <= E'/R'`.
- So the image `Q` of `H` lies in the image of `E'`, which is `[Q,Q]`. Thus `Q` is perfect, and finitely generated. By 2, `Q = 1`.
- So `H` lies in `R/R'`, which is free abelian. As `H` does not map onto `Z`, `H = 1`. QED

*Where the map onto `Z` comes from.* If `Q` is not perfect, `Q` itself may have only finite cyclic quotients, and none of them has to lift to a map of `H` onto `Z` in a general extension. Here it does, for this reason: the map `H -> Q -> Q/[Q,Q]` is onto, and it factors as `H -> E/E' -> Q/[Q,Q]`. So the image of `H` in `E/E'` is not 1, and `E/E'` has no torsion because `E` is free. Nothing was assumed on `Q` (finite or infinite) or on `H` (it may be much smaller than `E/R'`).

**Step 2: a perfect subgroup below gives one above.** *Let `E` be a free group of finite rank `r`, `S` a normal subgroup, and `Q = E/S` perfect and not 1. Then `P = E'/S'` is perfect, finitely generated, and not 1.*

*Not 1.* `Q` is perfect, so `E = E'S`, and `P` maps onto `Q`.

*Perfect.* Let `W = E/(E''S')`. The image `A` of `E'` is abelian and normal, and `A = W'`. The image `C` of `S` is abelian and normal. Since `E = E'S`, `W = AC`. A product of two abelian normal subgroups is nilpotent (Fitting). So `W/C` is nilpotent, and as a quotient of `Q` it is perfect. Hence `W = C` is abelian, and `A = W' = 1`. This says `E' = E''S'`, so `P = P'`.

*Finitely generated.* Let `B = E/S'`, `V = S/S'` (abelian), and `A = P ∩ V`. Then `B/V = Q` and `PV = B`.

- Choose a finitely generated subgroup `P_0` of `P` that maps onto `Q`, and let `A_0 = P_0 ∩ V`. It is normalized by `P_0` and centralized by `V`, so it is normal in `B = P_0 V`. In `B/A_0` the group `P_0/A_0` is a complement of `V/A_0`: the extension splits, `B/A_0 = (V/A_0) ⋊ Q`.
- `B` is finitely generated, so `V/A_0` is a finitely generated `ZQ`-module: if `b_i = v_i q_i` are generators, the `v_i` generate the module.
- `V/A = PV/P = B/P = E/E' = Z^r`, with trivial action of `Q`. The trivial module `Z` is finitely presented over `ZQ`, because the augmentation ideal of a finitely generated group is a finitely generated left ideal. So the kernel `A/A_0` of the map from `V/A_0` onto `Z^r` is a finitely generated module.
- `P = P_0 A`. So `P` is generated by `P_0` and finitely many elements of `A`. QED

**Step 3: 3 implies 2.** Let `Q` be a perfect finitely generated subgroup of `F/R`, not 1, and `E_1` its preimage in `F`, with a basis `X`. Finitely many elements of `X` already generate `Q` modulo `R`; let `E` be the subgroup generated by them, and `S = E ∩ R`, so `E/S = Q`.

- *`E/S'` embeds in `F/R'`.* Send every other `x` in `X` to an element of `E` with the same image in `Q`. This gives a retraction `p: E_1 -> E` over `Q`, so `p(R) <= S`. If `y` is in `E ∩ R'`, then `y = p(y)` is in `S'`.
- By step 2, `E'/S'` is a finitely generated perfect subgroup of `F/R'`, not 1. This contradicts 3. QED

**Step 4: 1 implies 3.** A perfect group does not map onto `Z`. QED

## Proof of the corollaries

**Corollary 1.** Locally indicable groups are left-orderable (Burns and Hale, 1972). For the converse:

- If `F/R` satisfies the law `w(x_1, ..., x_k)`, then the values of `w` in `F/R'` lie in the abelian group `R/R'`. So `F/R'` satisfies the law `[w(x_1, ..., x_k), w(y_1, ..., y_k)]`. A left-orderable group with a law is locally indicable: [left-orderable-groups-with-a-law-are-locally-indicable](left-orderable-groups-with-a-law-are-locally-indicable.md).
- If `F/R` is amenable, so is `F/R'`. A left-orderable amenable group is locally indicable (Witte Morris, 2006).

Now apply the theorem.

**Corollary 2.** Let `G = F/R` have exponent `n`, so it satisfies a law. A nontrivial finitely generated perfect group is not soluble; so if `G` is locally soluble, 2 holds and `F/R'` is left-orderable. Let now 2 hold, and let `Q` be a finitely generated subgroup of `G`.

- *`Q` is finite.* By Zelmanov's theorem (the restricted Burnside problem, with the reductions of Hall and Higman) the finite quotients of `Q` have bounded order. So the intersection `K` of all subgroups of finite index of `Q` has finite index in `Q`, and it is finitely generated. `K/K'` is a finitely generated abelian group of exponent `n`, so it is finite. So `K'` has finite index in `Q`, and `K' = K`. By 2, `K = 1`, and `Q` is finite.
- A finite group in which only the trivial subgroup is perfect is soluble. QED

**Corollary 3.** `B(2,n)` is finitely generated, infinite, and of finite exponent. A finitely generated soluble group of finite exponent is finite. So `B(2,n)` is not locally soluble, and Corollary 2 applies. For odd `n >= 665` it is infinite by Adyan. A countable group is left-orderable if and only if it acts faithfully on the line by orientation-preserving homeomorphisms. QED

More precisely: with `K` as above, `F_2/[N,N]` contains a finitely generated perfect group other than 1 that satisfies a law, and by the theorem on laws such a group has no nontrivial action on the line or on the circle at all.

**Corollary 4** is the case of a finite group in Corollary 2.

**Corollary 5.** `F/R''` is the group `F/[S,S]` with `S = R'`. By the theorem for `S` it is locally indicable if and only if `F/R'` has no nontrivial finitely generated perfect subgroup, that is, by the theorem for `R`, if and only if `F/R'` is locally indicable. Go on by induction.

**Corollary 6.** A group as in (i) is locally indicable by the theorem on laws, so it has the property in (ii). If `G = F/R` is as in (ii), then `F/R'` satisfies a law and is left-orderable by Corollary 1. It maps onto `G`, so it is not amenable. In a residually soluble group a finitely generated perfect subgroup has only trivial images in the soluble quotients, so it is 1. QED

## What it does not say

- **Without a law or amenability** the two properties are different. There are finitely generated perfect left-orderable groups `G` (Bergman, 1991). For them `F/[R,R]` is left-orderable, as an extension of an abelian torsion-free group by a left-orderable group, but it is not locally indicable.
- **Other torsion-free groups that are abelian by finite.** The theorem is about `F/[R,R]` and its subgroups only. See the next section.

## Why the group of Hantzsche and Wendt does not occur

The group `Γ` of Hantzsche and Wendt is torsion-free, an extension of `Z^3` by `(Z/2)^2`, and it does not map onto `Z`. So "`F/R` is not perfect" cannot be enough for torsion-free extensions in general. Two reasons why `Γ` is in no group `F/[R,R]`:

**Lemma A.** *Let `H != 1` be a finitely generated subgroup of some `F/[R,R]` that does not map onto `Z`. Then the image of `H` in `F/R` is perfect and not 1. In particular `H` is not soluble.*

This is step 1. As `Γ` is soluble, it is in no `F/[R,R]`, whatever `F/R` is.

**Lemma B (the order of the extension class).** *Let `E` be free of finite rank `r`, `S` normal in `E`, and `Q = E/S` finite. Let `H` be a subgroup of `E/S'` that maps onto `Q`, and `M = H ∩ S/S'`. Then the class `c` in `H^2(Q; M)` of the extension `H` of `Q` by `M` has order `|Q|`.*

*Proof.*

- Let `V = S/S'`, and let `u` in `H^2(Q; V)` be the class of `E/S'`. By Magnus there are exact sequences `0 -> V -> ZQ^r -> I -> 0` and `0 -> I -> ZQ -> Z -> 0` with the augmentation ideal `I`. Free modules of the finite group `Q` have no cohomology in positive degrees, also not in Tate's degree 0. So `H^2(Q; V) = H^1(Q; I) = Ĥ^0(Q; Z) = Z/|Q|`.
- *`u` is a generator.* Let `v` be a class in `H^2(Q; V)`, given by an extension of `Q` by `V`. As `E` is free, the map `E -> Q` lifts to this extension. The lift maps `S` to `V`, so it gives a module map `f: V -> V` with `f_*(u) = v`. An endomorphism of a cyclic group is a multiplication by an integer, so `v` is a multiple of `u`. This holds for all `v`.
- The inclusion `M -> V` maps `c` to `u`, because `H` is in `E/S'` over `Q`. So the order of `c` is a multiple of `|Q|`. And `|Q|` kills `H^2(Q; M)`. QED

*For `Γ`* the module is `M = Z_1 ⊕ Z_2 ⊕ Z_3`, where `Q = (Z/2)^2` acts on `Z_i` by the `i`-th nontrivial sign. For each `i` choose a subgroup `J` of order 2 that acts on `Z_i` by `-1`. Then `H^2(J; Z_i) = 0`, and restriction to `J` followed by transfer is multiplication by 2 on `H^2(Q; Z_i)`. So `2 c = 0`, while Lemma B asks for order 4.

Lemma B is only a second explanation, for finite `Q`. The theorem does not use it. Lemma A does not use the class, and it holds for finite and infinite `Q`.

## Uses

- With `F/R` of exponent 4 and infinite rank: groups with a law and an order that are not virtually soluble, [ordered-group-with-a-law-not-virtually-soluble](ordered-group-with-a-law-not-virtually-soluble.md). There it is also shown that `F/R''` has a two-sided order if `F/R` is locally finite and locally soluble.
- A supply of torsion-free groups with a law that are not left-orderable, as soon as `F/R` has a law and a perfect finitely generated subgroup.
