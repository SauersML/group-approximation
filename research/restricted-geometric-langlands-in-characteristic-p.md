---
rg: 2
id: restricted-geometric-langlands-in-characteristic-p
kind: claim
title: "The restricted geometric Langlands equivalence holds for curves in characteristic p, under conditions on p and the group (OpenAI)"
---
**ESTABLISHED (literature import)** by `restricted-geometric-langlands-in-char-p-via-openai`. The theorem is due to
OpenAI, [*The Restricted Geometric Langlands Equivalence in Positive Characteristic*](https://github.com/openai/math/tree/main/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026), 24 September 2026.

**In plain words.** The Langlands programme expects that two very different worlds attached to a curve are the same: sheaves on the space of all bundles with a symmetry group `G`, and sheaves on the space of all local systems for the dual group. For curves over fields of characteristic `p` and a suitable kind of sheaves the comparison had been built, but some parts of the second world might
have been missed. None is missed, if `p` and `G` satisfy certain conditions.

**Statement.** Let `k` be an algebraically closed field of characteristic `p > 0`, `l` a prime different from `p`, `X` a smooth projective connected curve over `k`, and `G` a connected reductive group over `k` with dual group `G'` over the algebraic closure of `Q_l`. Suppose that the four conditions of Hypothesis 1.1 of the paper on `G` and `p` hold, and that
one of the following is true:
- `k` is the algebraic closure of a finite field; or
- `p` is very good for `G` and does not divide the order of the Weyl group.

Then the functor of Gaitsgory and Raskin is an equivalence from the category of sheaves with nilpotent singular support on the stack of `G`-bundles on `X` to the category of ind-coherent sheaves with nilpotent singular support on the stack of `G'`-local systems with restricted variation.

The four conditions of Hypothesis 1.1, for the Lie algebra `g` of `G`:
1. `g` has a nondegenerate `G`-invariant symmetric bilinear form whose restriction to the centre of the Lie algebra of every Levi subgroup is nondegenerate;
2. for every Levi subgroup, `G` included, restriction to a maximal torus is an isomorphism from the invariant polynomials on its Lie algebra to the polynomials on the Lie algebra of the torus that are invariant under the Weyl group;
3. the centralizer in `G` of every semisimple element of `g`, taken as a group scheme, is a Levi subgroup;
4. over every larger field, every nilpotent element of `g` lies in the Lie algebra of the unipotent radical of a parabolic subgroup defined over that field.

One consequence: for every such local system there is a nonzero Hecke eigenobject.

**History, as told in the paper.** The comparison of whole categories goes back to Beilinson and Drinfeld, and the form with ind-coherent sheaves with nilpotent singular support to Arinkin and Gaitsgory. The restricted theory is due to Arinkin, Gaitsgory, Kazhdan, Raskin, Rozenblyum and Varshavsky. Gaitsgory and Raskin proved that the functor is an equivalence onto a union of components, that it is a full equivalence for general linear groups, and they conjectured what is proved here. In characteristic zero the geometric Langlands
equivalence was proved by Arinkin, Beraldo, Campbell, Chen, Faergeman, Gaitsgory, Lin, Raskin and Rozenblyum.

**What it gives us.** No page here depends on it yet.

**Not said.** Small characteristics that violate the conditions are not treated. The eigenobjects are not claimed to be constructible or perverse.
