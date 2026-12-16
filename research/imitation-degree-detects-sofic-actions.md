---
rg: 2
id: imitation-degree-detects-sofic-actions
kind: claim
title: An action of a sofic group on a countable set is sofic if and only if the lamp group with lamps D over it can be imitated with labels in copies of D
distinct_from:
  sofic-radical-does-not-determine-the-imitation-degree: that shows for one action, by a direct argument, that the lamp group is not below the copies of D; this decides the matter for all actions of sofic groups.
  imitation-order-carries-the-sofic-radical: that is the general necessary condition on radicals; here the radicals do not decide, and the exact condition is found.
---

Notation as in `imitation-order-carries-the-sofic-radical`. Let `D` be a nontrivial torsion-free hyperbolic group without nontrivial sofic quotients (`copies-of-a-hyperbolic-group-are-logarithmically-apart`), and let `H` be the direct sum of infinitely many (countably many) copies of `D`. For a group `Q` that acts on a countable set `X` let `D wr_X Q` be the group of finitely supported functions `X -> D`, extended by `Q`.

An action of `Q` on `X` is **sofic** (Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945, Definition 2.1) if for all finite `F` in `Q` and `E` in `X` and every `eps > 0` there are a finite set `A`, a map `s : Q -> Sym(A)` with `s(1) = 1` and defect less than `eps` on `F`, a finite set `B`, and for all `a` in a subset `A_0` of `A` with more than `(1 - eps)|A|` elements an injective map `pi_a : E -> B`, such that
`pi_(s(q) a)(x) = pi_a(q^(-1) x)` whenever `q` is in `F`, `a` and `s(q) a` are in `A_0`, and `x` and `q^(-1) x` are in `E`.

**Theorem.** Let `Q` be a sofic group that acts on a countable set `X`. The following are equivalent:

1. the action of `Q` on `X` is sofic;
2. `D wr_X Q <=_1 H`;
3. `D wr_X Q <= H`.

Only the step from 1 to 2 uses that `Q` is sofic.

**Examples.**
- All actions of free groups and of amenable groups are sofic (same paper, Theorems 2.17 and 2.19). So for these `Q` the group `D wr_X Q` is always below `H`, in one piece.
- The action of `Q` on `Q/Gamma` for the pairs of Kun and Thom, arXiv:2608.06222, is not sofic. So `D wr_(Q/Gamma) Q` is not below `H`. This is part 1 of `sofic-radical-does-not-determine-the-imitation-degree`.

**Meaning.** The degree of a group contains the notion of a sofic action. For lamps in a sofic group `K`, the authors of arXiv:2401.04945 ask whether `K wr_X Q` is sofic only if the action is sofic (Question 4.4). That question is about permutations without labels, and we do not answer it. For lamps `D` and labels in copies of `D` the same statement is true, because a coordinate of a label can carry only one lamp.

**Credit.** The statement and the idea of the proof, with the least element of a random union, are due to the referee `ga-inclusions-ref-9` of `sofic-radical-does-not-determine-the-imitation-degree`. The direction from 1 to 2 follows the proof of Theorem 3.6 of arXiv:2401.04945. The groups `D` are from Sandhu and Thom, arXiv:2610.24836.
