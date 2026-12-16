---
rg: 2
id: tester-host-has-zero-rokhlin-entropy
kind: claim
title: A two-generator finitely presented group has only zero Rokhlin entropy in its free ergodic actions, and some torsion-free hyperbolic groups have finite Rokhlin supremum
distinct_from:
  tester-host-has-positive-rokhlin-entropy-action: that is the opposite statement about the same group, now refuted.
  tester-host-pos-iff-maximal-bernoulli-rokhlin-entropy: that proves that the supremum of this host is zero or infinite; this decides that it is zero.
  leavitt-units-have-zero-rokhlin-entropy-supremum: that asks the same for the binary Leavitt unit group, which stays open.
  strict-automaton-bounds-rokhlin-supremum: that bounds the supremum of a group with a strict automaton; this applies it now that such groups exist.
---
**ESTABLISHED** by `tester-host-has-zero-rokhlin-entropy-proof`.

`h_sup(G)` is the supremum of the Rokhlin entropies of the free ergodic p.m.p. actions of `G` with finite Rokhlin entropy.

1. For every prime `p` the torsion-free hyperbolic group `G_p` of Mghirbi and Douglas has `h_sup(G_p) < infinity`.
2. `h_sup(G_p x (C_2 wr Z)) = 0`. This group is finitely generated.
3. Let `U` be the two-generator finitely presented host of `gottschalk-surjunctivity-fixed-two-generator-tester`. No free ergodic
   p.m.p. action of `U` has positive Rokhlin entropy. Every Bernoulli shift over `U`, of finite or infinite base entropy, has
   Rokhlin entropy `0`.

So the answer is no to Seward's question whether every countably infinite group has a free ergodic action of positive Rokhlin
entropy, and Rokhlin entropy does not compute the base entropy of Bernoulli shifts over every group. Seward proved that a
positive answer would imply Gottschalk's and Kaplansky's conjectures (arXiv:1501.03367). This is the contrapositive, made
specific.

**Not decided here.** Whether Bernoulli shifts over `U` with different base entropies are isomorphic
(`bernoulli-shift-entropy-classifies-for-every-group`), and whether `h_sup(G_p)` is zero.
