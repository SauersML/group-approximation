---
rg: 2
id: free-normal-subgroups-count-rays-of-graphs
kind: claim
root: true
title: "If a graph of infinite rank has r rays and all its other ends are accumulated by loops, then its pure mapping class group has exactly r maximal nontrivial free normal subgroups"
distinct_from:
  finite-rank-graphs-satisfy-strong-tits-alternative: "That page concerns finite rank and all subgroups; this one concerns infinite rank and normal free subgroups, and it distinguishes the groups of different graphs."
---

`X` is a connected locally finite graph, `PMap(X)` its pure mapping class group: proper homotopy equivalences that fix every end, up to proper homotopy. `E` is the space of ends and `E_l` the closed set of ends that are accumulated by loops. An end that is isolated and not in `E_l` belongs to a *ray* of the graph. For `n >= 1` and `r >= 0` let `X_(n,r)` be the graph with exactly `n` ends accumulated by loops and `r` rays.

**Theorem.** Let `X` have infinite rank, and let `E - E_l` be compact, possibly empty. Then every nontrivial free normal subgroup of `PMap(X)` lies in exactly one maximal one. The maximal nontrivial free normal subgroups correspond to the isolated points of `E - E_l`, that is, to the rays; each of them is free of infinite rank. If there is no ray, then `PMap(X)` has no nontrivial free normal subgroup.

**Corollary.** `PMap(X_(n,r))` and `PMap(X_(m,s))` are isomorphic as abstract groups only if `n = m` and `r = s`.

The number `r` comes from the theorem. That the group determines `n` is a theorem of Domat, Hoganson and Kwak: the first cohomology group has rank `n - 1`.

**The question that this answers.** Domat, Hoganson and Kwak, *Generating sets and algebraic properties of pure mapping class groups of infinite graphs*, Ann. H. Lebesgue 8 (2025), [arXiv:2309.07885](https://arxiv.org/abs/2309.07885), Question 1.4 (page 5 of version 1), in the part "Rigidity Questions" of the introduction: *"In fact, here we do not even know algebraic rigidity. Question 1.4. Is PMap(Gamma_(n,0)) isomorphic to PMap(Gamma_(n,1))?"* **No, for no `n`.** The questions about quasi-isometry that they ask at the same place are not touched. (For `n = 1` both groups are coarsely bounded, hence quasi-isometric to a point, by their earlier paper [arXiv:2201.02559](https://arxiv.org/abs/2201.02559), Theorem `THM:oneendcb` of the source. So no quasi-isometry invariant could tell them apart there.)

**In plain words.** The foot of a ray can be carried around any loop of the graph and brought back. These motions form a free group, one for each ray, and conjugation carries each of them to itself. If all ends of a graph are accumulated by loops, nothing like this exists: every normal subgroup that is not trivial contains a motion that changes only finitely many loops. Do the same motion with other loops, far away. The two motions commute, and no power of one is a power of the other, except the trivial one. In a free group this is impossible.

**What we searched** (16 December 2026): this repository, the web, arXiv and Zenodo with the words algebraic rigidity, pure mapping class group, infinite graph, number of rays, isomorphic; full text of arXiv:2407.07976, 2410.06531, 2410.20877, 2506.06538v3, 2508.21264, 2512.12033 for "isomorphic", "rigidity", "question". We found no earlier answer.

**Status.** Proved in `free-normal-subgroups-count-rays-of-graphs-proof`, from published results, and read by one fresh AI agent, no human referee.
