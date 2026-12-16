---
rg: 2
id: graph-products-preserve-sofic-and-hyperlinear
kind: claim
title: Graph products of sofic groups are sofic, and graph products of hyperlinear groups are hyperlinear
distinct_from:
  elek-szabo-sofic-permanence: "That covers free and direct products, the two extreme graphs; this covers every graph."
---

Let `X` be a countable simple graph and let `G_v` be a countable group for every vertex `v`. The graph product `G_X` is the
quotient of the free product of the `G_v` by the relations `[g,h] = 1` for `g` in `G_v`, `h` in `G_w`, `{v,w}` an edge.

1. If every `G_v` is sofic, then `G_X` is sofic (Ciobanu--Holt--Rees).
2. If every `G_v` is hyperlinear, then `G_X` is hyperlinear (from Caspers' theorem on graph products of II_1 factors).

A graph product splits as an amalgam over a vertex-link subgroup that need not be amenable. So this is a family of amalgams
over nonamenable subgroups that preserve both properties, although such amalgams do not preserve them in general
(`kt-pair-group-double-is-nonsofic`, `kt-doubles-are-mf-but-not-hyperlinear`).
