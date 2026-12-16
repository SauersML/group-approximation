---
rg: 2
id: dense-gap-subgroup-of-stable-group-gives-nonsofic
kind: claim
title: A flexibly stable group with a proper subgroup that has a uniform spectral gap for its invariant vectors in all finite actions has a nonsofic double and nonsofic generalized Bernoulli actions
distinct_from:
  codense-tau-amalgams-fold-under-flexible-stability: that is an inequality for general amalgams with two stable vertex groups; this is a short direct proof for the double, and adds probability measure preserving actions.
  codense-tau-coset-soficity-forces-permutation-instability: that concerns the action on the set of cosets; this concerns p.m.p. actions and the double.
  sofic-action-class-closed-under-commensurability: that is permanence of the class of groups with only sofic actions; this puts groups outside the class.
---

**Setting.** `Q` is a countable group that is *flexibly stable* in permutations: for all maps `s_n : Q -> Sym(X_n)`, `X_n` finite, that are asymptotically multiplicative in the normalized Hamming distance, there are finite sets `Y_n` containing `X_n` with `|Y_n|/|X_n| -> 1` and actions of `Q` on `Y_n` that agree asymptotically, at every element of `Q`, with `s_n` extended by the identity.

`C` is a proper subgroup of `Q` with a finite subset `S` and a number `k > 0` such that

(G) for every finite `Q`-set `Y` and every `f` in `l^2(Y)`, the distance from `f` to the space of `Q`-invariant functions is at most `(1/k) max over s in S of ||s f - f||`.

(G) says that `C` has the same orbits as `Q` on finite `Q`-sets, that is, `C` is dense in the profinite topology of `Q`, and that `C` has property (tau) for these actions.

**Statement.**

1. Let `(L,l)` be a standard probability space that is not one point. The generalized Bernoulli action of `Q` on `(L,l)^(Q/C)` is not sofic in the sense of Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4. Its product with the Bernoulli shift of `Q` on `{0,1}^Q` is essentially free, ergodic and not sofic.
2. Let `S` generate `C`. The double `Q *_C Q` and the HNN extension `< Q, t | t c t^(-1) = c for c in C >` are not sofic. They are finitely presented if `Q` is.

**What it means.** Kun and Thom, https://arxiv.org/abs/2608.06222, Theorem A and Corollary D, have the same conclusions for infranormal subgroups that are not normal, when both groups have property (T); no stability is assumed there. Here the subgroup may be free and `Q` need not contain an element that conjugates `C` into itself, but stability of `Q` is needed.
For `Q = SL(d,Z)`, `d >= 6`, see `sl6z-has-nonsofic-doubles-and-mixing-actions`.

The closest earlier criterion is Theorem 2.1 of Bowen and Burton, https://arxiv.org/abs/1906.02172: flexible stability and property (tau) for a subgroup give a nonsofic HNN extension modulo 2.

**The stability of `Q` cannot be dropped.** Take `Q` the semidirect product of `Z[1/2]^3` and `SL(3,Z)`, and `C` that of `Z^3` and `SL(3,Z)`. Then (G) holds, because `C` has property (T) and the same orbits as `Q` on finite `Q`-sets. The double is the union of an increasing sequence of doubles of residually finite groups over subgroups of finite index, so it is sofic. Hence this `Q` is not flexibly stable. (Example found by the reviewer.)

**What does not follow.** For such `Q` and `C` nothing is said about hyperlinearity. If `Q` is not known to be stable, soficity of one of these objects would show that it is not.
