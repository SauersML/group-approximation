---
rg: 2
id: free-groups-are-not-good-for-disk-embedding
kind: claim
title: "The free group on two generators is not good in the sense of Freedman and Quinn, and neither is any group that contains it (OpenAI)"
distinct_from:
  good-groups-have-no-persistent-finite-cohomology: "there good means good in the sense of Serre, a condition on profinite cohomology; here it is the condition of Freedman and Quinn on discs in four-manifolds. The two have nothing to do with each other; free groups are good in the sense of Serre."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A boundary-only obstruction to four-dimensional disk embedding*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-boundary-only-obstruction-to-four-dimensional-disk-embedding-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1 and Corollaries 1.2 and 1.3.

**Statement.**

1. There are a compact connected oriented smooth four-manifold `M` with boundary and finitely many immersed discs in `M` with disjoint embedded boundary circles in `∂M`, together with framed spheres `g_i` that are algebraically dual to the discs `f_i`: the equivariant intersection numbers are `λ(f_i, g_j) = δ_ij` and `λ(g_i, g_j) = 0`, and the reduced self-intersection numbers of the `g_i` vanish.
   These are the algebraic hypotheses of the disc embedding theorem. Nevertheless the circles do not bound disjoint locally flat discs in `M`.
2. A group `π` is *good* (Freedman and Quinn; here in the form of Powell, Ray and Teichner) if for every disc-like capped grope of height 1.5 and every homomorphism from its fundamental group to `π` there is an immersed disc in the
   four-dimensional thickening of the grope, with the same framed boundary, whose double point loops all go to the identity of `π`. The disc embedding theorem holds for four-manifolds with good fundamental group. No group that contains a
   nonabelian free group is good.
3. Topological surgery in dimension four and the five-dimensional s-cobordism theorem cannot both hold for all fundamental groups.

**The question it answers.** The disc embedding conjecture for four-manifolds without a hypothesis on the group, and the question whether free groups are good. Both answers are no. Groups of subexponential growth are good (Freedman and Teichner; Krushkal and Quinn).

**What it gives us.** Subgroups, quotients, extensions and increasing unions of good groups are good. So the class of good groups lies between two classes: the groups that these operations make out of groups of subexponential growth, and the groups without
nonabelian free subgroups. Which groups are good is now a question about groups without nonabelian free subgroups. For a closed four-manifold whose group contains a nonabelian free group, topological surgery and the s-cobordism theorem cannot be quoted from
the theorem on good groups.

**What it leaves open.** Which of the two statements in part 3 fails; for surgery there is a report that it fails for nonabelian free groups, `four-dimensional-surgery-fails-for-free-groups`, which does not follow from the theorem here. Whether disc embedding fails in some four-manifold whose fundamental group is itself a nonabelian free group: the paper says that it does not identify the group of `M` in part 1. Which groups without nonabelian free subgroups are good; for all amenable groups there is a report that they are, `amenable-groups-are-good-in-dimension-four`.
