---
rg: 2
id: doubles-with-free-or-surface-completion
kind: claim
title: A double of a finitely generated free group F along a finitely generated subgroup H has projective profinite completion only if H is a free factor of F, and it has the completion of the group of a closed surface of negative Euler characteristic only if H is cyclic and the double is that surface group
distinct_from:
  varieties-with-free-etale-group-map-to-curves: that is Remeslennikov's question for fundamental groups of smooth varieties; this is the question for doubles of free groups.
---

**Setting.** `F` is a free group of finite rank and `H` a finitely generated subgroup. The double is `Γ = F *_H F`, two copies of `F` amalgamated along the identity of `H`. More generally, let `T` be a finite tree with a finitely generated subgroup `H_e` of `F` for every edge `e`, and let `Γ_T` be the group obtained from one copy `F_v` of `F` for every vertex `v` by identifying, for every edge `e` between `v` and `v'`, the two copies of `H_e` in `F_v` and `F_{v'}` by the identity. A profinite group is *projective* if every continuous homomorphism from it to a finite group `M` lifts to every finite group that maps onto `M`; free profinite groups are projective.

**Statement.**

1. If the profinite completion of `Γ_T` is projective, then every `H_e` is a free factor of `F`, and `Γ_T` is a free group. In particular, if `F *_H F` has the same finite quotients as a free group, then it is free and `H` is a free factor of `F`.
2. If the profinite completion of `F *_H F` is isomorphic to that of the fundamental group `S` of a closed surface of negative Euler characteristic, orientable or not, then `H` is infinite cyclic and `F *_H F` is isomorphic to `S`.

**The question behind it.** I. Morales, *On the profinite rigidity of free and surface groups*, Math. Ann. 390 (2024), https://arxiv.org/abs/2211.12390, Question 1.4: let `F` be a finitely generated free group and `H` a finitely generated malnormal subgroup, and let `Γ = F *_H F`, which is hyperbolic and virtually compact special. Is it true that `Γ` is isomorphic to `S` if it has the profinite completion of `S`, where `S` is a free group or a surface group? The answer is yes, for all finitely generated `H`, malnormal or not.

**This was answered in print before this page.** D. Wang, *On groups profinitely isomorphic to free groups*, https://arxiv.org/abs/2612.20686 (version 1, 13 December 2026), Theorem B: for every finitely generated `H`, if `F *_H F` has the profinite completion of a free group of finite rank, then `H` is a free factor and the double is that free group; if it has the completion of the group of a closed hyperbolic surface, then `H` is infinite cyclic and the double is that group. Our page is of 16 December. What we do not find there is item 1 for a completion that is only projective, and for finite trees of copies of `F`.

In our terms: for `S` free the answer is item 1. For `S` the group of a closed surface of negative Euler characteristic it is item 2, and it also follows from the earlier theorem of Jaikin-Zapirain and Morales quoted below; what item 2 adds is that `H` is cyclic. If `S` is the group of a torus or a Klein bottle, then `Γ`, which is residually finite, would be virtually abelian; so `F` has rank at most one, and the only case that is not free is `<x,y | x^2 = y^2>`, the group of the Klein bottle.

**What was known.**
- Jaikin-Zapirain and Morales, *Prosolvable rigidity of surface groups*, https://arxiv.org/abs/2312.12293, Theorem B (Theorem C4 in Morales's thesis, Oxford 2025): a finitely generated residually finite group of cohomological dimension two with vanishing second `L^2`-Betti number and the finite quotients of a surface group `S` is isomorphic to `S`. This applies to `Γ`: the amalgam is efficient, so `Γ` is good, the second Betti numbers of its subgroups of finite index are at most one, and the second `L^2`-Betti number is `0` by Lück's approximation theorem. So the surface half of Question 1.4 follows from their theorem. They say that the analogue for free groups remains open.
- For cyclic `H`, and for a free group or the group of an orientable surface as `S`, the rigidity statement is in Morales's paper (Corollary D and Theorems 11.1 and 11.2); for hyperbolic `Γ` it is due to Wilton. 
- If the group `F *_H F` itself is free of the expected rank, then `H` is a free factor: Jaikin-Zapirain, *The finite and solvable genus of finitely generated free and surface groups*, Proposition 5.2. 
- That `H` is a free factor of `F` if its closure is a free factor of the completion of `F` follows from a theorem of Puder and Parzanchevski (https://arxiv.org/abs/1202.3269, Theorem 1.4: a measure preserving subgroup is a free factor); see also Garrido and Jaikin-Zapirain (https://arxiv.org/abs/2207.00912). If the completion of the double is free, and not only projective, then their theorem also gives item 1; see the remark after step 3 of the proof, which is a second and shorter proof in this case. For cyclic `H` this counting argument is in Section 5.4 of the paper of Jaikin-Zapirain just quoted.

The searches of 2026-12-15 missed the paper of Wang; it was found on 2026-12-16 by nov-2.

**What does not follow.** Nothing is said about amalgams `A *_H B` in which the two embeddings of `H` are not related by an isomorphism of `A` and `B`. The proof uses the retraction of the double onto `F`. In particular the case of one-relator groups stays open.

## Attempts

**Amalgams of two different free groups.** Let `Γ = A *_H B` with `A`, `B` free and `H` finitely generated and malnormal. Consider the statement that a hyperbolic virtually special group with projective completion is free if it is torsion-free. By the hierarchy of Wise it comes down to such amalgams and the matching HNN extensions: if a vertex group is not free, then one can pass to it, because quasiconvex subgroups carry the full profinite topology and closed subgroups of projective groups are projective. What is needed is a finite `Γ`-module `V` such that `H^1(A,V) + H^1(B,V)` does not map onto `H^1(H,V)`. For each of `A` and `B` alone, the lemma in step 2 of the proof gives such modules. The step that breaks is the gluing: a finite `A`-module and a finite `B`-module that agree on a common `H`-submodule have to be enlarged until they agree as `H`-modules. In characteristic `p` the restrictions to `H` are not semisimple, and the parts outside the common submodule need not match. It would be enough to find such modules whose restriction to a finite quotient of `H` is the common submodule plus a free module.

**Subgroups of one free group.** If `A` and `B` are subgroups of a free group `E` that both contain `H`, then `A *_H B` maps to `E`, and the proof gives that the map from `H^1(A,V) + H^1(B,V)` to `H^1(H,V)` is onto for all finite `E`-modules `V`. For `A = B` this suffices. For `A != B` it was not possible to conclude that `A *_H B` is free. The kernel of the map to `E` is a free group whose first homology with coefficients in `F_p` is then a projective module over `F_p[E]`, and this alone does not give a free factor.
