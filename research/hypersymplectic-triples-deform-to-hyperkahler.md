---
rg: 2
id: hypersymplectic-triples-deform-to-hyperkahler
kind: claim
title: Every normalized hypersymplectic triple on a closed connected oriented four-manifold deforms to a hyperkähler triple with the same cohomology classes (OpenAI)
distinct_from:
  taming-implies-compatible-on-four-manifolds: that is about one symplectic form and an almost complex structure; this is about three closed forms.
---

**ESTABLISHED (literature import)** by `hypersymplectic-triples-deform-to-hyperkahler-citation`. The result is OpenAI's, not ours.

A *hypersymplectic structure* on an oriented four-manifold `X` is a triple of closed two-forms `w_1, w_2, w_3` such that at every point
`c_1 w_1 + c_2 w_2 + c_3 w_3` has positive square for all real `c_1, c_2, c_3` that are not all zero.

**Theorem.** Let `X` be closed, connected, oriented and smooth, with a smooth hypersymplectic structure such that the integral of `w_i ^ w_j` is 1 for `i = j` and 0
otherwise. Then there is a smooth path of hypersymplectic structures that starts at the given one, keeps the three cohomology classes,
and ends at a triple of parallel self-dual forms of a hyperkähler metric.

The condition on the integrals can always be reached by a constant linear change of the three forms.

**Corollary.** `X` is diffeomorphic to the four-torus or to the K3 manifold.

**What it gives us.**

*The fundamental group of a closed connected four-manifold with a hypersymplectic structure is trivial or `Z^4`* (from the corollary). So such structures do not lead to new groups,
in contrast to symplectic structures: by Gompf
([Annals of Mathematics 142 (1995)](https://annals.math.princeton.edu/1995/142-3/p04)) every finitely presented group is the fundamental group of a closed symplectic
four-manifold.

**What it does not say.** Nothing on the convergence of the hypersymplectic flow of Fine and Yao; the path is made in another way. Nothing in higher dimensions.

Source: OpenAI, *Deforming hypersymplectic four-manifolds to hyperkähler triples*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Deforming-hypersymplectic-four-manifolds-to-hyperkahler-triples-October-7-2026
