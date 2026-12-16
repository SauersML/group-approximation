---
rg: 2
id: one-finite-group-decides-maps-to-mapping-classes
kind: claim
title: "Random groups have no nontrivial maps to mapping class groups, Aut and Out of free groups, or trees of moderate size, because one finite group decides"
distinct_from:
  random-groups-have-no-fixed-degree-linear-representations: "that is about linear representations; mapping class groups and Out(F_n) are in general not known, or known not, to be linear, and here the bound comes from one finite quotient of the target"
  finite-targets-die-after-boundedly-many-relators: "that is about finite targets; this reduces some infinite targets to finite ones"
---

**Theorem 1 (any group `Q`).**

1. Let `H` have a normal subgroup `H_0` of finite index that is residually a finite `p`-group. If `Q` has a nontrivial homomorphism to `H`, then it has one to `H/H_0` or to `Z/p`.
2. Let `n >= 2`. If `Q` has no nontrivial homomorphism to the finite group `GL_n(F_2)`, then it has none to `GL_n(Z)`, to `Aut(F_n)`, to `Out(F_n)`, or, for `n = 2g`, to the mapping class group of a closed oriented surface of genus `g`.
3. If `Q` has no nontrivial homomorphism to `Sym(n)`, then it acts trivially on every rooted tree in which each vertex has at most `n` children.

**Theorem 2 (random groups).** Let `Q` be the free group on `M >= 2` generators modulo `K` independent random reduced words of odd length `l >= 3`, and `q = 2M-1`.

1. A nontrivial map from `Q` to one of the groups in part 2 exists with probability at most `2^(M n^2) e^(-K/q)`. So `K = C n^2` relators with `C = q(M ln 2 + 1)` make this probability at most `e^(-n^2)`, whatever `l` is.
2. Let `n >= 2`. A nontrivial action on a rooted tree with at most `n` children at each vertex exists with probability at most `n^(Mn) e^(-K/q)`.
3. At density `d > 0`, with probability tending to `1`: every orientation-preserving action on a closed oriented surface of genus below `q^((d/2-ε) l)` is trivial up to isotopy; every map to `Out(F_n)` with `n < q^((d/2-ε) l)` is trivial; and every action on a locally finite tree with all valences below `q^((d-ε) l)` is trivial.

**In words.** A fixed group that is virtually residually `p` stops seeing a random group after boundedly many relators: for every `ε > 0` there is a `K`, independent of `l`, such that a nontrivial map exists with probability below `ε`. This holds for each finitely generated group of matrices over a field.

**What is not covered.** For a fixed hyperbolic target `H` that is not known to be virtually residually `p` we do not know whether random groups at every positive density have only trivial maps to `H`. For torsion-free hyperbolic `H`, Dahmani, Guirardel and Przytycki (https://arxiv.org/abs/0904.3854, Corollary 1.6) show that at every density there are only finitely many maps up to conjugacy. For a finitely presented group that contains all finitely presented groups (Higman) the threshold is `1/2`, since the random groups themselves embed.

**How hard is it?** An exercise: the kernel of the action on `H_1` modulo `2` is residually a 2-group. This is classical for `Aut(F_n)` and `GL_n(Z)`; for `Out(F_n)` and mapping class groups it is a theorem of Paris (https://arxiv.org/abs/math/0703703, Theorem 1.4), after Grossman and Lubotzky. For fixed `n` and positive density the result on random groups also follows from Kozma and Lubotzky, because the kernel of the action on integral homology is residually nilpotent and random groups are perfect. New may be the bounded number of relators and the growing genus. We have not seen it stated (arXiv search, 2026-12-16).
