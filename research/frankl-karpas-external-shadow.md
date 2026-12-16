---
rg: 2
id: frankl-karpas-external-shadow
kind: claim
title: At most half of all subsets of [n] lie outside a union-closed family and cover one of its members
---
Statement. Let n >= 1 and let G be a union-closed family of subsets of [n]. The number of sets A not in G such that A minus {i} is in G for some i in A is at most 2^(n-1).

Source: Karpas, Two results on union-closed families, https://arxiv.org/abs/1708.01434 (2017), Theorem 1.3. It is tight, for example for G = {A : 1 not in A}. Karpas deduces it from a theorem of Kotlov (Bulky subgraphs of the hypercube, European J. Combin. 21 (2000) 503-507): a set of more than half of the vertices of the cube induces a subgraph with a component that has edges in all n directions. The route frankl-karpas-external-shadow-proof proves both facts from scratch, by a determinant in characteristic two; it was written because the printed deduction has small slips and Kotlov's text could not be opened. No novelty is claimed for it.
