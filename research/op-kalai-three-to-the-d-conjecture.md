---
rg: 2
id: op-kalai-three-to-the-d-conjecture
kind: claim
title: Kalai's 3^d conjecture: every centrally symmetric polytope of dimension d has at least 3^d nonempty faces
root: true
---
**Statement.** Let `P ⊂ R^d` be a convex polytope with interior points and `P = -P`. Then `P` has at least `3^d` nonempty faces, `P` itself counted.

This is Conjecture A in G. Kalai, *The number of faces of centrally-symmetric polytopes*, Graphs and Combinatorics 5 (1989), 389–391. The cube has exactly `3^d` faces: one for each word of length `d` in the signs `-, 0, +`. So do all Hanner polytopes (built from segments by products and polars).

**Open** for `d >= 6`. For `d = 5` there are two manuscripts with proofs, see the table; we have not checked them. In every dimension there are more than `(107/50)^d` faces (Wu–Peng, see the table). Literature checked 2026-12-16.

| class | dimension | source |
|---|---|---|
| all | `d <= 4` | Sanyal–Werner–Ziegler, https://arxiv.org/abs/0708.3661 (Discrete Comput. Geom. 41, 2009); a proof by hand is in [[op-kalai-up-to-dimension-four]] |
| all | `d = 5` | claimed: K. Kitamura, manuscript of October 2026 with a Lean proof, https://github.com/KitaKen1/kalai-three-pow-five; a second proof by P. Wu and Q. Peng, version 2.0.0 of 16 December 2026, https://doi.org/10.5281/zenodo.25255614, Theorem 1, and there a third one from the flag bound, Theorem 2. Not checked by us |
| all, with the weaker bound `(107/50)^d` | all | P. Wu and Q. Peng, version 1.1.0 of 15 December 2026, https://doi.org/10.5281/zenodo.25229470, Theorem 1; not checked by us |
| central hyperplane sections of Hanner polytopes, and their projections along a line | all | P. Wu and Q. Peng, version 1.1.0 of 29 November 2026, https://doi.org/10.5281/zenodo.24647765, Theorem 1.1 and Corollary 1.2; for the cube Kitamura, Lemma 4.1 of the manuscript above. By the same paper the case of the cube gives the bound for all `P` with at most `2d + 2` facets or vertices |
| simplicial, and by polarity simple | all | Stanley, Graphs Combin. 3 (1987), 55–66, as cited by Chambers–Portnoy |
| Hansen polytopes of split graphs | all | Freij–Henze–Schmitt–Ziegler, https://arxiv.org/abs/1201.5790 |
| `d` pairwise perpendicular mirrors | all | Chambers–Portnoy, https://arxiv.org/abs/2211.09215; Sanyal–Winter, https://arxiv.org/abs/2308.02909 |
| locally anti-blocking, with equality (central symmetry not needed) | all | Sanyal–Winter, https://arxiv.org/abs/2308.02909 |
| mirrors, at any angles, with only the centre in common | all | [[op-kalai-mirror-polytopes]] (proved here; no earlier result found for reflection groups without `-1`) |
| invariant under all permutations of the coordinates | all | [[op-kalai-permutation-polytopes]] (proved here; no earlier result found) |
| invariant under a reflection group that acts irreducibly on a hyperplane | all | [[op-kalai-mirror-axis]] (proved here; no earlier result found) |
| at least `d - 4` pairwise perpendicular mirrors | all | [[op-kalai-a-mirror-is-worth-a-dimension]] (proved here from the case `d <= 4`; no earlier statement found). If the bound for `d = 5` is accepted, then `d - 5` mirrors are enough, and in dimension 6 one mirror |
| one mirror, or one centrally symmetric facet, or one facet with at least 81 faces | `d = 5` | [[op-kalai-a-mirror-is-worth-a-dimension]] (proved here from the case `d = 4`; no earlier statement found) |
| mirrors with exactly a line in common, in several groups around this line; one case with four groups or more is excepted, and there at least `2·3^{d-1}` faces | all | [[op-kalai-common-line]] (proved here; no earlier result found) |

**What a smallest counterexample looks like.** It has no mirror, and neither it nor its polar body has a centrally symmetric facet; every facet has fewer than `3^{d-1}` faces, and every vertex lies in fewer than `3^{d-1}` proper faces. A mirror is worth exactly one dimension: the bound for all `P` of dimension `d` with a mirror is equivalent to the bound for all `P` of dimension `d - 1`. See [[op-kalai-a-mirror-is-worth-a-dimension]].

**Exactly `3^d`.** For `d <= 4` only the Hanner polytopes have exactly `3^d` faces: [[op-kalai-equality-up-to-dimension-four]] (proved here; no earlier answer found for `d = 4`). In every dimension this is known for `d` perpendicular mirrors (Sanyal–Winter). With one mirror the question goes down by one dimension, as the bound does; so it is settled for all `P` with at least `d - 4` perpendicular mirrors, and in dimension 5 with one mirror: [[op-kalai-equality-with-a-mirror]] (proved here; no earlier answer found).

**More than `3^d`.** For an irreducible group of mirrors the exact least number of faces is in [[op-fewest-faces-with-given-mirrors]]. For centrally symmetric polytopes in dimension at least 2 it is `3^d` only for the types `B_d`, `D_d` and `A_3`. For several groups of mirrors around an axis see [[op-fewest-faces-around-an-axis]]: two threefold groups force 267 faces in dimension 5, not 243, and `3^d` is attained only if at most one group needs the axis for itself.

**Stronger statements that fail.** Kalai's Conjectures B and C in the same paper compare finer face numbers with those of Hanner polytopes. B is false from `d = 5` on and C from `d = 4` on (Sanyal–Werner–Ziegler).

**The flag version** asks for at least `2^d d!` complete flags. By Winter, https://arxiv.org/abs/2610.09990, it follows from Mahler's conjecture for centrally symmetric bodies: `vol(P)·vol(P°) <= 2^d N(P)/(d!)^2` for the number `N(P)` of complete flags. OpenAI has announced a proof of Mahler's conjecture with its equality cases ([[op-mahler-symmetric]]). The equality cases carry over in one line: if `N(P) = 2^d d!`, then `vol(P)·vol(P°) = 4^d/d!`, so `P` is a Hanner polytope; and Hanner polytopes have exactly `2^d d!` flags, since `N(A × B) = C(a+b,a) N(A) N(B)` for the dimensions `a, b`. From flags to faces: in dimension 5, `3840` flags imply at least 243 faces (Wu–Peng, https://doi.org/10.5281/zenodo.25255614, Theorem 2), and in high dimensions they quote from a further manuscript of theirs a bound `2^d exp(cd/log d)` (https://doi.org/10.5281/zenodo.25229470, Section 1). No way from flags to `3^d` is known to us, and `f(P) >= 3^d M(P)^α` with the normalised volume product `M` fails for every fixed `α > 0` in high dimensions (https://doi.org/10.5281/zenodo.25255614, Theorem 3).

**Only the growth rate matters.** If `f(P) >= 3^{d - o(d)}` holds for all `P`, then the conjecture follows: the product `P^N` has `f(P)^N` faces and dimension `dN`, so `f(P) >= 3^{d - o(dN)/N}`, and `N` can go to infinity.

## Attempts

1. **Induction by a central section.** *Where it breaks:* a central section can have more than a third of the faces. Sanyal's example in dimension 3, in the TeX source of https://arxiv.org/abs/2308.02909, has 31 faces and a section by a mirror with 13, and `3·13 > 31`. *What repairs it:* add the two ends. The faces that meet the highest face above the mirror but not the lowest one are at least 9, and `9 + 13 + 9 = 31`. This works for every face with a centre ([[op-kalai-a-mirror-is-worth-a-dimension]]) and settles the step from `d - 1` to `d` if there is a mirror. *Where it breaks without a mirror:* the ends can be too small, if every face `F` with a centre has `f(F)·f(P/F) < 3^{d-1}`; here `f(P/F)` is the number of proper faces that contain `F`.
2. **One face for each cone of a mirror arrangement.** This is [[op-kalai-mirror-polytopes]]. If the mirrors have a line in common, the nearest point `x` and the normal `y` can have opposite signs along this line. This is overcome in [[op-kalai-permutation-polytopes]], [[op-kalai-mirror-axis]] and, for several groups of mirrors around the line, in [[op-kalai-common-line]]: faces that are missing over one cone are found over a neighbouring one. *Where it breaks:* for four groups of mirrors without `-1`, one of type `A_n` with `n >= 5` and a second one of type `A_n` (`n >= 3`) or `D_n` (`n` odd), only two of the three faces are found. If the mirrors have a plane or more in common, the bound follows from [[op-kalai-a-mirror-is-worth-a-dimension]] when at least `d - 4` of them are pairwise perpendicular. Not covered is, for instance, one group of type `A_6` around a plane. *What would revive it:* for the four groups, see the attempts in [[op-kalai-common-line]].
