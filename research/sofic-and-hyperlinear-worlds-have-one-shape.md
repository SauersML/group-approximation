---
rg: 2
id: sofic-and-hyperlinear-worlds-have-one-shape
kind: claim
title: Among the traces of a free group the hyperlinear ones form a proper closed Poulsen face, and this pair of simplices is the same as for sofic random subgroups of infinite index
distinct_from:
  sofic-random-subgroups-form-a-poulsen-face: "That is the case of random subgroups and finite actions. This is the case of traces and matrices, and the comparison."
---

**Status (2026-12-16).** Written proof by an AI agent, checked by one AI reader. No human expert and no proof assistant has checked it.

Let `F` be a free group of finite or countably infinite rank `r >= 2`. A *trace* (or character) on `F` is a function `tau : F -> C` that is positive definite, constant on conjugacy classes, with `tau(1) = 1`. The traces form a compact simplex `Tr(F)` with the topology of pointwise convergence. A unitary representation of dimension `d` gives the trace `g -> trace(pi(g))/d`. Let `T_hyp` be the set of the limits of such traces. For a normal subgroup `N` the indicator function of `N` is in `T_hyp` if and only if `F/N` is hyperlinear.

**Theorem 1.** `T_hyp` is a closed face of `Tr(F)`, it is not all of `Tr(F)`, and it is a Poulsen simplex: its extreme points are dense in it, already those of irreducible finite-dimensional representations.

**Theorem 2.** `T_hyp` is nowhere dense in `Tr(F)`. The extreme traces outside `T_hyp` form a dense open subset of all extreme traces, and they are dense in `Tr(F)`.

**Theorem 3 (one shape).** Let `F` and `G` be free groups of rank at least 2, `G` of finite rank. There is an affine homeomorphism from `Tr(F)` to the simplex `IRS_i(G)` of random subgroups of infinite index that carries `T_hyp` to the part `S_i` that finite actions imitate (`sofic-random-subgroups-form-a-poulsen-face`).

So as compact convex sets the pair (all traces, hyperlinear traces) and the pair (all random subgroups of infinite index, sofic ones) cannot be told apart. The homeomorphism comes from an abstract uniqueness theorem and has no meaning for groups.

**The one difference.** Finite actions are islands: the point of a finite transitive action is isolated among the ergodic random subgroups. Finite-dimensional irreducible representations are not: a small change of the matrices gives irreducible representations of larger dimension with almost the same trace. So the whole simplex of random subgroups is not a Poulsen simplex, and the whole simplex of traces is one, by the theorem quoted below.

**The world between.** A random subgroup `mu` gives the trace `g -> mu(g in K)`. Let `S_h` be the set of those `mu` whose trace is in `T_hyp`. It is a closed face of `IRS(F)`, for `F` of finite rank, and it contains the set `S` of all random subgroups that finite actions imitate. The members of `S_h` are the *co-hyperlinear* random subgroups of A. Manzoor, https://arxiv.org/abs/2502.06697, who proves that they form a closed convex set that contains `S` and is not everything. In Section 4 (arXiv version 2) Manzoor asks whether the two notions are the same, and remarks: "If they are the same, then hyperlinearity and soficity is the same for groups." It is not all of `IRS(F)`, since `2V` is not hyperlinear, so it is nowhere dense. Given the preprint of Burton and Juschenko (https://arxiv.org/abs/2612.02968, `dyadic-de-cornulier-thom-group-is-nonsofic`), they are not: `S` is a proper face of `S_h`. This follows at once from the remark of Manzoor and the group of Burton and Juschenko; we have not found it stated. An earlier note of Burton (Hexagon 2611.01103, November 2026) already has a hyperlinear group that is not sofic.

**What was known.** That `Tr(F)` is a Poulsen simplex is a theorem of J. Orovitz, R. Slutsky and I. Vigdorovich, *The space of traces of the free group and free products of matrix algebras*, https://arxiv.org/abs/2308.10955. Theorem 1 is known too: by their Theorem 1.8 and Corollary 6.2 the closure of the finite-dimensional traces is a face and a Poulsen simplex. The face property also follows from E. Kirchberg (Math. Ann. 299 (1994), Lemma 3.4) with N. Brown, *Invariant means and finite representation theory of C\*-algebras*, Proposition 6.3.4. The proof here is direct. Theorem 2 follows quickly from these results. The uniqueness of the Poulsen simplex and the extension of maps between faces are due to J. Lindenstrauss, G. Olsen and Y. Sternfeld (1978). That traces outside `T_hyp` exist follows from the theorem MIP* = RE. Web searches on 2026-12-16 (the queries are in the review) found no statement of Theorems 2 and 3. Only excerpts were read, and no priority is claimed.
