---
rg: 2
id: every-group-in-product-of-two-normal-free-subgroups-proof
kind: route
title: In the free product of Q with a free group, compare the retraction that kills the free generators with one that maps them onto generators of Q
target: every-group-in-product-of-two-normal-free-subgroups
requires: []
---
**The two kernels are free.** Let `ρ : P -> Q` be a homomorphism that is the identity on `Q`. By the theorem of Kurosh, its kernel `N` is a free product of a free group, of groups `N ∩ gQg^{-1}` and of groups `N ∩ gFg^{-1}`.
The first intersections are trivial, because `ρ` is injective on `gQg^{-1}`. The second are subgroups of a free group, so they are free. Hence `N` is free.

**They generate `P`.** `N_1` contains `t_i`, and so `F`. `N_2` contains `t_i s_i^{-1}`. So the normal subgroup `N_1 N_2` contains `s_i = (t_i s_i^{-1})^{-1} t_i` for every `i`. As `Q` is the normal closure of the `s_i`, it contains `Q`. Hence `N_1 N_2 = P`.

**Finiteness.** If `Q` is finitely generated, take finitely many generators for the `s_i`; then `P` is finitely generated, and it is finitely presented if `Q` is. If `Q` is simple, every `s ≠ 1` has normal closure `Q`, and one generator `t` is enough.

**The corollary.**
- (3) implies (0), (1) and (2): in (2) take the whole group.
- (1) implies (0), because free groups have `C`.
- (0) implies (3): let `Q` be a group, and let `P`, `N_1`, `N_2` be as in the theorem, for the family of all elements of `Q`. Then `P = N_1 N_2` has `C`, and so does its subgroup `Q`.
- (2) implies (3): a normal subgroup of `P` that has `C` and contains all others contains `N_1` and `N_2`, so it is `P`. Hence `P` has `C`, and so does `Q`. ∎

**Remark (bases).** `N_1` is free on the elements `g t_i g^{-1}`, and `N_2` on the elements `g t_i s_i^{-1} g^{-1}`, for `g ∈ Q` and `i ∈ I`. The automorphism of `P` that is the identity on `Q` and sends `t_i` to `t_i s_i^{-1}` maps `N_1` onto `N_2`.

**Source.** The embedding is a theorem of Hall and Hartley, quoted in 1965 by Baumslag, Kovács and Neumann; the exact words are on the page of the claim. Eight web searches on 2026-12-16 did not find it. The reviewer `ga-harvest` found it, in the scan of the 1965 paper in the archive of the Australian National University.
