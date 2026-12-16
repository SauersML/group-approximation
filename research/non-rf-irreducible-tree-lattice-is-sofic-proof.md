---
rg: 2
id: non-rf-irreducible-tree-lattice-is-sofic-proof
kind: route
title: Check one matrix-type automaton against the soficity theorem, the determinant condition and the local-action criterion
target: non-rf-irreducible-tree-lattice-is-sofic
requires:
  - matrix-type-bmw-lattices-are-sofic
  - caprace-vast-matrix-type-bmw-irreducibility
  - caprace-wesolek-local-action-non-rf-criterion
---

**The data.** Take `F = F_q`, `V_1 = F`, `V_2 = F^2` and

```text
a(x) = x,    b(y,z) = z,    c(x) = (x,x),    d(y,z) = (y,y+z).
```

This choice is an example in the introduction of Caprace--Vast, https://arxiv.org/abs/2606.03616. The relation `v_1 . (c v_1 + d v_2) = v_2 . (a v_1 + b v_2)` with `v_1 = x` and
`v_2 = (y,z)` is `x . (x+y, x+y+z) = (y,z) . (x+z)`. The maps `a` and `d` are bijective. If `(x+z, x+y, x+y+z) = 0`, then `z = 0`, so `x = 0`, so `y = 0`; hence
`M(v_1,v_2) = (a v_1 + b v_2, c v_1 + d v_2)` is bijective.

**Item 4** is `matrix-type-bmw-lattices-are-sofic`. The simply transitive action in **item 1** is part of `caprace-vast-matrix-type-bmw-irreducibility`; it is also shown in section 0 of
`matrix-type-bmw-lattices-are-sofic-proof`.
`Gamma_q` is torsion-free because a nontrivial element of finite order fixes a point of the CAT(0) space `T_1 x T_2`. It would then preserve the open cell (vertex, edge or square)
that contains the point. As `Gamma_q` preserves the directions of the edges of `T_1` and `T_2`, it would fix the vertices of that cell, but the action on vertices is free.

**Item 2.** In the bases above

```text
      ( 1-x    0     x  )
det   (  y    1-y    0  )  =  (1-x)(1-y)^2 + x( -y^2 - y(1-y) )  =  (1-x)(1-y)^2 - xy,
      (  y    -y    1-y )
```

while `det(1-ax) det(1-dy) = (1-x)(1-y)^2`. They differ, so `caprace-vast-matrix-type-bmw-irreducibility` applies.

**Item 3.** Apply `caprace-wesolek-local-action-non-rf-criterion` with `T = T_1` and `H = Aut(T_2)`. The tree `T_1` is regular of degree `2q >= 4`, so it is leafless and `Aut(T_1)` acts
cocompactly. The group `H` is totally disconnected and locally compact. It is compactly generated, because it acts transitively on the vertices of a connected locally finite graph with
compact open stabilizers. Its amenable radical is trivial, because every nontrivial normal subgroup of the automorphism group of a regular tree of degree at least 3 is non-amenable (Tits; Proposition 2.3 of
the same paper). The projection of `Gamma_q` to `H` is not discrete by item 2. `Gamma_q` acts freely on
vertices, so it is a subgroup of `Aut(T_1) x H`. It remains to verify condition (1): *for each edge `e` at a vertex `t` of `T_1` there is another edge `f` at `t` that is fixed by the whole stabilizer of `e` in `Gamma_q`.*

For a vertex `x` of `T_2` let `l_x` be the map that sends an edge of `T_1` to the label in `V_1` of its copy over `x`. It is a bijection from the set of outgoing edges at `t` to `V_1`, and also from the
set of incoming edges at `t` to `V_1`. Let `x -> x'` be a directed edge of `T_2` and let `v_2` be the label of the vertical edge `{t} x (x -> x')`.

- *Outgoing edges at `t`.* The square has left side `v_2`, bottom `l_x(e)` and top `l_{x'}(e)`. So `l_{x'}(e) = a l_x(e) + b v_2 = l_x(e) + b v_2`.
- *Incoming edges at `t`.* The square has right side `v_2`, bottom `l_x(e)`, top `l_{x'}(e)`, and some left side `u` with `v_2 = c l_x(e) + d u`. So
  `l_{x'}(e) = a l_x(e) + b d^{-1}(v_2 - c l_x(e)) = (a - b d^{-1} c) l_x(e) + b d^{-1} v_2`. Here `d^{-1}(y,z) = (y,z-y)`, so `d^{-1} c x = (x,0)` and `b d^{-1} c = 0`. So
  `l_{x'}(e) = l_x(e) + b d^{-1} v_2`.

In both cases `l_{x'} - l_x` does not depend on `e`. Going along a path in `T_2`, the same holds for all vertices `x,x'` of `T_2`. Let `g` fix `t`. It preserves labels and directions, so
`l_{gx}(ge) = l_x(e)`, and therefore `l_x(ge) - l_x(e)` is one constant for all outgoing edges `e` at `t`, and one constant for all incoming edges at `t`. If `g` fixes one outgoing edge at `t`, the first
constant is 0 and `g` fixes all `q` outgoing edges. If `g` fixes one incoming edge, it fixes all `q` incoming edges. As `q >= 2`, any other edge at `t` with the same
direction as `e` serves as `f`. So condition (1) holds, and `Gamma_q` is not residually finite. QED
