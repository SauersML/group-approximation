---
rg: 2
id: hyperbolic-one-relator-groups-are-virtually-special
kind: claim
title: "Every hyperbolic one-relator group is virtually compact special, and so is every hyperbolic ascending HNN extension of a finitely generated free group (OpenAI)"
---
**ESTABLISHED (literature import)** by `hyperbolic-one-relator-virtually-special-via-openai`. The theorem is due to
OpenAI, [*Virtual compact specialness of hyperbolic one-relator groups*](https://github.com/openai/math/tree/main/preprints/Virtual-compact-specialness-of-hyperbolic-one-relator-groups-September-25-2026), 25 September 2026.

**Statement.**
1. Let `X` be finite, `r` a word in the free group `F(X)`, and suppose that `G = F(X)/<<r>>` is word-hyperbolic. Then a
   finite-index subgroup of `G` is the fundamental group of a finite connected nonpositively curved cube complex that has a
   cubical local isometry to the Salvetti complex of a right-angled Artin group.
2. Let `F` be a finitely generated free group and `phi : F -> F` injective. If `<F, t | t^-1 f t = phi(f)>` is word-hyperbolic,
   then it is virtually compact special.
3. (With Kielak and Linton.) The groups in 1 and 2 are virtually free-by-cyclic: a finite-index subgroup `H` has a free normal
   subgroup `K`, possibly of infinite rank, with `H/K` isomorphic to a subgroup of `Z`. Moreover `H` embeds in a group
   `F_d x| Z` with `d` finite.

**What it gives us.**
- Hyperbolic one-relator groups are linear over `Z` and residually finite, and their quasiconvex subgroups are closed in the
  profinite topology (their Sections 18.1 and 18.2). For one-relator groups with torsion this was known (Wise).
- By `virtually-compact-special-groups-undistorted-in-2v` all of them embed quasi-isometrically in one finitely presented simple
  group, Brin's `2V`. Compare `one-relator-groups-satisfy-boone-higman`.
- Soficity of all one-relator groups is already on main (`one-relator-groups-sofic`, through Son's preprint). The new
  information is about finite quotients.
- Our certificates for single short relators, for example `row29-one-relator-group-is-hyperbolic-and-virtually-special`, are
  special cases as soon as hyperbolicity is known.

**Not said.** Nothing about one-relator groups that are not hyperbolic; some of them are not residually finite, for example
`BS(2,3)`.
