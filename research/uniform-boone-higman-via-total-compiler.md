---
rg: 2
id: uniform-boone-higman-via-total-compiler
kind: route
title: Apply the total compiler to the generators of the finite presentation and the given index
target: boone-higman-uniform-in-word-problem-algorithms
requires:
  - boone-higman-compiler-never-runs-the-decider
---

Let `P` be a finite presentation with generators `x_1, …, x_k`, and let `e` be an index of a total algorithm that decides the
word problem of `G_P`. After the obvious computable change of output format, `(k,e)` is a valid pair for the group `G_P` with
the generators `x_1, …, x_k`. Put `F(P,e) = Φ(k,e)`. By `boone-higman-compiler-never-runs-the-decider` this is a finite
presentation of a simple group with words `φ(x_i) = w_i` that define an injective homomorphism. So (UBH) holds, given the
preprint. Moreover `F` is total computable, and uses of `P` only the number of its generators. ∎
