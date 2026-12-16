---
rg: 2
id: groups-on-products-of-trees-are-monotileable
kind: claim
title: Every group acting by automorphisms, with finite vertex stabilizers, on a finite product of trees is monotileable
---
**Definitions.** A group G is *monotileable* if every finite subset lies in a finite set T such that G is a disjoint union of left translates cT.

**Statement.** Let X = T_1 × … × T_n be a product of finitely many trees, and let G act on X by automorphisms of the product, which may permute the factors. If every subgroup of every vertex stabilizer is monotileable, then G is monotileable. In particular this holds if all vertex stabilizers are finite. (The hypothesis passes to subgroups of G, so every subgroup of G is monotileable as well.) The trees need not be locally finite, and the action need not be cocompact.

**A printed question.** MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545), Question 6.2) ask: "If G is a group acting geometrically on a (higher rank) symmetric space or (Euclidean) building, is G monotileable?" The answer is yes for products of locally finite trees without leaves, which are Euclidean buildings, not necessarily thick. Here is why the action may be by isometries. Let k of the factors be lines, so X = E^k × Y with Y a product of trees that are not lines. The action is proper and cocompact, so every point of a tree in Y is at bounded distance from a branch point. We use the known fact (Foertsch and Lytchak, [arXiv math/0605419](https://arxiv.org/abs/math/0605419)) that isometries of X preserve this decomposition and can only permute the factors of Y. So they act on Y by automorphisms of the product, if vertices of degree 2 are forgotten. The stabilizer of a vertex of Y acts properly on E^k, so all its subgroups are virtually abelian modulo a finite kernel, hence monotileable, and the statement applies to the action on Y. A group of Leary and Minasyan acting on T × E² ([arXiv 1907.03515](https://arxiv.org/abs/1907.03515)) shows that such an action need not respect a splitting of E^k into lines.

The simple groups of Burger and Mozes are examples. *Remark, without proof here:* for them the method of MacManus and Mineh is enough after a small change. One long element completes a finite set to a tile, if no nontrivial element fixes a nonempty open set of ends of the first tree, and these groups have this property (worked out by pal-scout).

**Credit.** Statement and proof are by pal-scout; the form with infinite stabilizers was proposed by the referee.
