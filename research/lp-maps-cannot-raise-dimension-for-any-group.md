---
rg: 2
id: lp-maps-cannot-raise-dimension-for-any-group
kind: claim
title: "For every countable group and 1 <= p <= 2, no equivariant bounded map from l^p(G)^n to l^p(G)^m has dense image if n < m"
---

**ESTABLISHED** by `lp-maps-cannot-raise-dimension-for-any-group-proof`.

Let `G` be a countable group and `n < m`.

1. If `1 <= p <= 2`, no `G`-equivariant bounded linear map from `l^p(G)^n` to `l^p(G)^m` has dense image.
2. If `2 <= p < infinity`, no `G`-equivariant bounded linear map from `l^p(G)^m` to `l^p(G)^n` is injective.

**Source.** B. Hayes, *An l^p-Version of von-Neumann Dimension For Banach Space Representations of Sofic Groups*, arXiv:1110.5390, proves this for groups that embed in the unitary group of an ultrapower of the hyperfinite II_1 factor (the last corollary before the theorem on `dim_(Sigma, l^2)`), as an application of a dimension defined by finite models. Here the assumption is not needed, and the usual von Neumann dimension is enough. The theory of Hayes gives more for groups that have models: a number for many other representations on Banach spaces. That part does need the models.

**Item 2 fails for `p = 1`.** This example is in the paper of Hayes. Let `G` be the free group on `a, b`. The map `l^1(G)^2 -> l^1(G)`, `(f, g) -> f(1 - a) + g(1 - b)`, is injective: an element of the kernel is a summable flow without sources on a tree, and the flow through an edge equals the flow through distant spheres behind it, which tends to `0`. We say nothing about item 2 for `1 < p < 2` or item 1 for `p > 2`. That a dimension for closed subspaces of `l^p(G)` with `p > 2` meets obstacles is shown by N. Monod and H. D. Petersen, arXiv:1207.1199.
