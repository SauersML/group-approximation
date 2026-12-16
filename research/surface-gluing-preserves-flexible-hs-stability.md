---
rg: 2
id: surface-gluing-preserves-flexible-hs-stability
kind: claim
title: Gluing a surface of genus at least 2 along its boundary to any element of a flexibly Hilbert-Schmidt stable group gives a flexibly Hilbert-Schmidt stable group
distinct_from:
  surface-groups-are-flexibly-hs-stable: that is the case where the group glued on is trivial; this keeps an arbitrary flexibly stable group and an arbitrary element of it.
---
**Definition.** A finitely generated group G is *flexibly HS-stable* if for all maps s_n: G -> U(d_n) with ||s_n(xy) - s_n(x)s_n(y)||_2 -> 0 for all x, y in G there are D_n >= d_n with D_n/d_n -> 1 and homomorphisms r_n: G -> U(D_n) with ||p_n r_n(x) p_n - s_n(x)||_2 -> 0 for all x, where p_n is the projection of C^D_n onto C^d_n and ||.||_2 is the Hilbert-Schmidt norm normalised by d_n.

**Theorem.** Let H be a finitely generated flexibly HS-stable group, v any element of H (the identity and elements of finite order are allowed), and g >= 2. Then

G = < H, a_1,b_1,...,a_g,b_g | [a_1,b_1]...[a_g,b_g] v = 1 >

is flexibly HS-stable.

**Corollaries.** The following groups are flexibly HS-stable.

1. G as above with H a free product of finitely many finitely generated flexibly HS-stable groups; for instance finite groups, Z, or finitely generated amenable HS-stable groups.
2. The group obtained by gluing a compact orientable surface of genus g >= 2 with n >= 1 boundary circles to H along arbitrary elements v_1,...,v_n of H (one for each boundary circle). This can be repeated any finite number of times.
3. The orbifold fundamental group of every closed orientable 2-orbifold of genus at least 2 with cone points. These are the cocompact Fuchsian groups of genus at least 2.
4. The fundamental group of the closed non-orientable surface N_k (the connected sum of k projective planes) for k >= 5.
5. The one-relator groups < a_1,b_1,a_2,b_2,x_1,...,x_r | [a_1,b_1][a_2,b_2] u >, where u is any word in x_1,...,x_r.

**Status.** Written proof, checked line by line by one independent reviewing agent and tested against known facts by a second one (`research/artifacts/ga-stability/surface-gluing-barrier-report-2026-12-15.md`). Not refereed outside this project and not formalised.

**What it says about soficity.** Nothing new, and it cannot by itself lead to a non-hyperlinear group. A finitely generated hyperlinear group that is flexibly HS-stable is residually finite, so the theorem predicts that G is residually finite when H is hyperlinear and flexibly HS-stable. The report just cited proves this directly: for every finitely generated group H and every v, G is residually finite if and only if H is, with no assumption on stability. H embeds in G in all cases (G is the amalgam of H and F_2g over an infinite cyclic group if v has infinite order, the amalgam of H and a cocompact Fuchsian group over a finite cyclic group if v has finite order m >= 2, and a free product if v = 1).

**Gluing other surfaces along cyclic subgroups can destroy stability.** For a disc, F_2 / << r >> can be BS(2,3); for an annulus, BS(2,3) is an HNN extension of Z; for a Moebius band one can take < BS(1,2), x | x^2 = a >. These groups are hyperlinear and not residually finite, so they are not flexibly HS-stable. The proof uses a surface of genus at least 2 in an essential way. The condition in Corollary 5 that u does not involve the handle letters cannot simply be dropped either.

**Literature (checked 2026-12-15).** Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, prove *very* flexible stability (no bound on D_n/d_n) for groups of manifolds of dimension at most 3, limit groups, virtually free-by-cyclic groups and many one-relator groups; this covers Corollaries 3 and 4 and part of 5 in the weaker sense. Gerasimova and Shchepin, https://arxiv.org/abs/2305.08720, treat amalgams over finite subgroups. We found no earlier result with D_n/d_n -> 1 for the groups in Corollaries 3 to 5 with at least one handle relation.

**What it does not say.** Nothing about strict stability (D_n = d_n), rates, or gluing surfaces of genus 0 or 1 to a group H. The closed 2-orbifolds missing here, among them the non-orientable surfaces N_3 and N_4, genus 0 and 1 with cone points, and orbifolds with mirrors, are treated in `two-orbifold-groups-are-flexibly-hs-stable`, except the triangle groups and their relatives.
