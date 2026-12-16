---
rg: 2
id: subexponential-activity-rn-groups-are-sofic
kind: claim
title: Every Röver–Nekrashevych group of a self-similar group of subexponential activity is sofic, in particular Röver's group
distinct_from:
  thompson-v-is-sofic: that is the case of the trivial self-similar group; this allows arbitrary tree automorphisms of subexponential activity as local maps, such as the Grigorchuk group.
  amenable-orbit-full-group-subgroups-are-sofic: that needs an invariant probability measure; the groups here in general act on Cantor space without one.
  kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf: that restricts the property (T) subgroups for every self-similar group; this proves soficity, but only under an activity bound.
---

**Setting.** `X = {0,...,d-1}` with `d >= 2`, `X*` is the set of finite words and `X^omega` the
Cantor space. For `k` in `Aut(X*)` and `w` in `X*` the section `k|_w` is defined by
`k(wu) = k(w) k|_w(u)`. The *activity* of `k` is

```text
theta_k(m) = #{ w in X^m : k|_w != 1 }.
```

`S(X)` denotes the set of all `k` in `Aut(X*)` with `limsup_m theta_k(m)^(1/m) <= 1`. It is a
self-similar group. It contains every automaton group of polynomial activity in Sidki's sense
(bounded, linear, quadratic, ...), but no finiteness of states is asked. `V_d(S(X))` is the group of
all homeomorphisms `g` of `X^omega` for which there is an `m` such that for each `p` in `X^m`

```text
g(pu) = p' k(u)   for all u in X^omega,   with p' in X* and k in S(X) depending on p.
```

**Theorem.** Every countable subgroup of `V_d(S(X))` is sofic.

**Corollaries.**
1. If `G <= Aut(X*)` is countable and self-similar and every element of `G` has subexponential
   activity, then the Röver–Nekrashevych group `V_d(G)` is sofic. No amenability, contraction or
   finite generation is assumed.
2. Röver's group (`G` the first Grigorchuk group, whose automaton is bounded), which is finitely
   presented, simple and contains an infinite finitely generated torsion group, is sofic. So are the
   groups `V_d(G)` for the Basilica group, the Gupta–Sidki 3-group and the Hanoi tower group on three
   pegs. The Hanoi tower groups on four or more pegs are **not** covered: their standard generators
   have exponential activity.
3. The case `G = 1` is the soficity of the Higman–Thompson groups, first proved by Chaudkhari,
   Juschenko and Muliarchyk, arXiv:2610.25415, Theorem 6.1 and Corollary 6.4 (18 October 2026). The proof here reproves it and uses
   their random pointer model.

**What is new.** The pointer model alone does not carry `G`: an element of `G` can change the pointer
structure at infinitely many places. The new ingredient is a random stopping mark on the cells. Every
element is applied only down to the first mark on each path. On states with no marks near the root and no
active word at a fixed depth this truncation is exactly multiplicative, and subexponential activity is what guarantees that only finitely many changes are left.

**Where it stops.** If `k` is a state of exponential activity in a finite automaton and the marks are rare
enough, then with positive probability the truncated `k` still changes infinitely many places: a nontrivial state reachable
from `k` lies on two different cycles, so `{w : k|_w != 1}` contains a subdivided binary tree, which survives rare marks. The proof
needs rare marks, so it does not apply. Soficity of `V_d(G)` is then not decided here in general, though it can
hold for other reasons. For `Z^r` with an expanding integer matrix, which has exponential activity already for `r = 2` and the
matrix `2I`, it is proved by a different model in `expanding-matrix-rn-groups-are-sofic`, and for every countable amenable `G`
in `amenable-self-similar-rn-groups-are-sofic`. As a simpler example let `d = 2` and let `k` flip every letter, so `theta_k(m) = 2^m`. The
homeomorphism `y_1 = x_1`, `y_(i+1) = x_i + x_(i+1)` mod 2 turns `k` into the flip of the first letter and turns
prefix replacements followed by powers of `k` into prefix replacements one letter deeper, so `V_2(<k>)` embeds in
`V_2` and is sofic. (Bleak, Donoven and Jonusas, arXiv:1410.8726, show that such letterwise groups `V_n(G)`,
`G <= S_n`, are isomorphic to `V_n` exactly when `G` acts freely on the letters. For every `G <= S_n` they embed in `V`:
Bodart, D'Angeli, Perego and Rodaro, arXiv:2608.02111, Theorem B.)

What the proof needs of `k` is only that independent marks of any positive density almost surely cut the tree
`{w : k|_w != 1}` to a finite one. Subexponential growth is sufficient for this, not necessary.

Literature checked 2026-12-15: no statement on soficity of Röver–Nekrashevych groups was found.
