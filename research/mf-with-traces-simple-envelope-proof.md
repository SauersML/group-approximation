---
rg: 2
id: mf-with-traces-simple-envelope-proof
kind: route
title: Make products of an old element with one new letter conjugate to commutators
target: mf-with-traces-groups-embed-in-countable-simple-ones
requires: [mf-with-traces-closed-under-cyclic-hnn-and-free-products, finitely-presented-kazhdan-mf-with-traces-nonsofic-group]
---

The group `Z` is MF with traces, because it is residually finite. Let `G_0` be a countable group that is MF with traces; if it is trivial, replace it by `Z`. Given `G_i`, let `F_i = G_i * <x_i>` with `x_i` of infinite order. For `g, h` in `G_i` with `g != 1` the elements

`[g, x_i] = g x_i g^-1 x_i^-1` and `h x_i`

have infinite order, because in the free product they are cyclically reduced of length 4, and of length 1 or 2, and are not elements of finite order of a factor. Let `G_(i+1)` be the group obtained from `F_i` by adding, for all such pairs `(g,h)`, a letter `t_(g,h)` with

`t_(g,h) [g, x_i] t_(g,h)^-1 = h x_i`.

This is a countable sequence of HNN extensions over infinite cyclic subgroups. The base embeds in each of them, so infinite order is preserved. By the first requirement each step preserves MF with traces, and so do unions of countable increasing chains. So `G_(i+1)` is countable, MF with traces, and contains `G_i`.

Let `S` be the union of the `G_i`. It is countable and MF with traces. Let `N` be a normal subgroup of `S` with an element `g != 1`, say in `G_i`. For every `j >= i` the element `[g, x_j]` is in `N`, so `h x_j` is in `N` for all `h` in `G_j`. With `h = 1` we get `x_j` in `N`, and then `h` in `N`. So `N` contains `G_j` for all `j >= i`, and `N = S`. So `S` is simple.

**Corollary.** Take for `G_0` the group `K` of the second requirement. It is MF with traces and not sofic. A group that contains a nonsofic group is not sofic.
