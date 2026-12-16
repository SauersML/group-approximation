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

**A question of Bowen.** L. Bowen, *Examples in the entropy theory of countable group actions* (https://arxiv.org/abs/1704.06349), Question 5:
"Does the Rokhlin entropy of a principal algebraic action equal the logarithm of the Fuglede-Kadison determinant?" Not over
every group. Over `U`, the principal algebraic action of `f = 2` is the Bernoulli shift with two symbols. Its Rokhlin entropy is `0`
by item 3, and the logarithm of the determinant of `2` is `log 2`. For sofic groups this says nothing.

*This answer is two lines from print.* Seward (arXiv:1501.03367, Corollary 4.1) proved that a group satisfies Gottschalk's conjecture if the shift with `k` symbols has Rokhlin entropy `log k` for every `k`. OpenAI disproved Gottschalk's conjecture in 2026. So over such a group some shift with `k` symbols, which is the principal algebraic action of `f = k`, has Rokhlin entropy below `log k`. For square matrices instead of one element `f` there is a second short way: OpenAI, *A Counterexample to the Group-Ring Determinant Conjecture* (23 September 2026), Theorem 1.1, has an integral matrix with a determinant strictly between 0 and 1. Its logarithm is negative, and Rokhlin entropy is never negative. We found nobody who says either of this about Bowen's question.

**Now decided.** All Bernoulli shifts over `U` that are not trivial are isomorphic, whatever their base entropies
(`burton-group-has-all-bernoulli-shifts-isomorphic`, item 2, from a theorem of Burton).

**Not decided here.** Whether `h_sup(G_p)` is zero.
