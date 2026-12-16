---
rg: 2
id: stable-hurewicz-image-of-the-sphere-at-two
kind: claim
title: "The mod-2 Hurewicz image of the infinite loop space of spheres consists of the Hopf and Kervaire classes only (OpenAI)"
---
**ESTABLISHED (literature import)** by `stable-hurewicz-image-of-the-sphere-at-two-via-openai`. The theorem is due to
OpenAI, [*The Stable Hurewicz Image of the Sphere at Two*](https://github.com/openai/math/tree/main/preprints/The-Stable-Hurewicz-Image-of-the-Sphere-at-Two-September-25-2026), 25 September 2026.

**In plain words.** A map from a sphere into a space gives a homology class of the space. For the space that collects all stable maps
between spheres, one asks which homology classes arise in this way. Only the famous ones do: those of the three Hopf maps and of
the manifolds with Kervaire invariant one.

**Statement.** Let `Q_0 S^0` be the component of the base point in the infinite loop space of the sphere spectrum, and
`h_d` the mod-2 Hurewicz map from the stable stem `pi_d` to `H_d(Q_0 S^0; F_2)`.
1. *Curtis's conjecture.* The images of all `h_d`, `d > 0`, together are spanned by those of the Hopf classes in degrees `1`, `3`, `7` and of the
   Kervaire classes `theta_j` in degrees `2^(j+1) - 2`, `j >= 1`, as far as these exist.
2. With the theorem of Hill, Hopkins and Ravenel: `h_d = 0` for every `d > 0` other than `1, 2, 3, 6, 7, 14, 30, 62, 126`.
3. *Eccles's conjecture for spheres.* For `n > 0` each nonzero spherical class in the mod-2 homology of `Q S^n` is the bottom class or
   comes from a Hopf class.

**History, as told in the paper.** Curtis proposed the description; Wellington found a gap in the proposed proof. Eccles and Zare had
restrictions on squares and excluded higher iterated squares. The existence of `theta_6` in degree `126` is a result of Lin, Wang and Xu
(preprint); it is not needed here. The Hopf classes are identified by the theorem of Adams and the Kervaire classes by that of Browder;
the proof also uses a lifting theorem of Kuhn.

**What it gives us.** No page here depends on it yet.

**Not said.** Eccles's conjecture is about more general spaces; only spheres are treated. The list of degrees in part 2 is an upper
bound; the paper does not assert that `h_d` is nonzero in each of them.
