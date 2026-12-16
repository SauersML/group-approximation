---
rg: 2
id: micro-supported-groups-have-unbounded-exponent
kind: claim
title: A group with a faithful micro-supported action on a Hausdorff space contains elements of arbitrarily large or infinite order
---
**Definition.** An action of a group G by homeomorphisms on a nonempty Hausdorff space X is *micro-supported* if for every nonempty open set U some nontrivial element of G fixes every point outside U.

**Statement.** Let G have a faithful micro-supported action on a nonempty Hausdorff space. Then for every nonempty open set V and every m there is an element of G that fixes every point outside V and has order at least m, or infinite order. So G does not satisfy any law xⁿ = 1.

**Use.** Groups of bounded exponent, such as free Burnside groups and Tarski monsters, have no faithful micro-supported action. So `micro-supported-groups-are-monotileable` says nothing about them. The fact is probably known. A close relative is Theorem 1 of Abért ([arXiv math/0306364](https://arxiv.org/abs/math/0306364)): a permutation group in which the pointwise stabilizer of every finite set Y fixes no point outside Y satisfies no group law at all. For the groups alt(H, X) of Cantor homeomorphisms see `bounded-exponent-groups-omit-alt-of-unbounded-orbits`.
