---
rg: 2
id: minimal-integer-factor-is-locally-periodic
kind: claim
title: "A minimal action of the integers on a Cantor set, as a factor of an ample groupoid, can be replaced by finite cyclic rotations on any finite part of the topological full group"
distinct_from:
  amenable-orbit-full-group-subgroups-are-sofic: "That treats full groups of measure preserving actions of amenable groups, without a second factor. This allows an arbitrary, for example paradoxical, second factor, and gives exact local embeddings."
---

**Setting.** `H` is an étale groupoid with compact totally disconnected unit space, `T` is a minimal homeomorphism of a Cantor set `X`, and `Z x X` is the action groupoid with elements `(n,x)` from `x` to `T^n x`. `R_h` is the groupoid of the full equivalence relation on `h` points. `[[.]]` is the group of compact open bisections whose source and range are the whole unit space.

A group `Q` *embeds locally* in a class of groups if for every finite subset `F` of `Q` there are a group `L` in the class and a map `f : Q -> L` that is injective on `F` and satisfies `f(ab) = f(a)f(b)` for `a, b` in `F`.

**Statement.** The group `[[H x (Z x X)]]` embeds locally in the class of finite direct products of groups `[[H x R_h]]`, `h >= 1`.

**Known case.** If `H` is a point, the groups `[[H x R_h]]` are finite symmetric groups, and this is the theorem of Grigorchuk and Medynets that `[[Z x X]]` is locally embeddable into finite groups. The proof is theirs, with labels in `H`.

**Use.** Every property that passes to finite direct products and through local embeddings, such as soficity and hyperlinearity, passes to `[[H x (Z x X)]]` if all groups `[[H x R_h]]` have it.
