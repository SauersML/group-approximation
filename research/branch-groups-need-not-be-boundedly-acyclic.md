---
rg: 2
id: branch-groups-need-not-be-boundedly-acyclic
kind: claim
title: "A finitely generated branch group that is not boundedly acyclic (Kourovka Notebook, Problem 21.116): cocycles can be averaged over the boundary of the tree"
distinct_from:
  multispinal-groups-need-not-be-amenable: "That is about amenability of contracting groups. The group here is not contracting, it contains free groups, and the question is about bounded cohomology."
---

**Answered first by others.** Nilradical v2.0.0, an AI project of Aluna Rizzoli, answered Problem 21.116 on 13 December 2026: [A branch group with nonzero bounded cohomology](https://nilradical.ai/results/kourovka-21-116/). The printed question has a proof in Lean. A written outline there also gives a *finitely generated* branch group, with an element of stable commutator length at least 1/24. So both questions below were answered there first. This page is of 16 December 2026 and gives another construction.


**The question.** Kourovka Notebook No. 21 ([arXiv:1401.0300v52](https://arxiv.org/abs/1401.0300), 14 December 2026), Problem 21.116, E. Schesler: "A group is boundedly acyclic if its bounded cohomology with trivial real coefficients vanishes in all positive degrees. Is every branch group boundedly acyclic?" It stands among the unsolved problems.

*Branch group* is meant as in Problem 15.12 there. A group `G` acts faithfully on a rooted tree and transitively on every level. The *rigid stabilizer* of a vertex `v` consists of the elements that move nothing outside the subtree below `v`. For every level, the rigid stabilizers of its vertices together generate a subgroup of finite index in `G`. Amenable groups are boundedly acyclic, so the question is about branch groups that are not amenable.

A closely related question is in the literature. Fournier-Facio ([arXiv:2603.12095v2](https://arxiv.org/abs/2603.12095v2), 14 October 2026, p. 3) writes about branch groups in the study of profinite completions: "Such examples are often either amenable or torsion, and both conditions imply the vanishing of scl. Certain dynamical approaches to second bounded cohomology vanishing [...] suggest that this might hold in general, although it remains an open question." Here *scl* is the stable commutator length: the limit of `(the least number of commutators whose product is g^n) / n`. If `H_b^2(G; R)` is 0, then scl vanishes on the commutator subgroup of `G` (Bavard). So an element with scl > 0 answers both questions.

A second printed question is about the same number. Petschick ([arXiv:2610.21727v1](https://arxiv.org/abs/2610.21727v1), 15 October 2026, p. 3) reports: "Schesler asks if there exists a finitely generated branch group `G` containing an element `g in [G, G]` such that its stable commutator length `scl_G(g)` in `G` [...] does not vanish." He answers it for *weakly* branch groups, with one that has the free group `F_2` as a retract; this was the nearest result that we knew when we wrote this page. In his paper all trees are regular by convention. In Problem 15.12 and in the paper of Kionke and Schesler they need not be.

**The easy example.** Problem 21.116 does not ask for finitely generated groups. Without this condition the answer is short. (Found by the agents pal-lead and pal-scout of this project, independently of each other, after the theorem below.) Let `F` be the free group on two generators, and `F = N_0 > N_1 > N_2 > ...` normal subgroups with steps of index 2 and with intersection 1. `F` acts on the binary tree of the cosets `x N_j`. Let `G` be the group of all automorphisms `g` of this tree for which there is a level `n` such that `g` acts below each vertex `v` of level `n` like some element `c(g,v)` of `F`.

- `G` is countable and contains `F`, so it is transitive on every level. If `g in G` fixes level `n`, then the automorphism that does `g` below one vertex of level `n` and nothing elsewhere is also in `G`. So `G` is a branch group.
- `F` acts freely on the infinite paths, so `c(g,v)` is determined by `g` and `v`. For a homogeneous quasimorphism `f` on `F` that is not a homomorphism let `F_f(g)` be the mean of `f(c(g,v))` over the vertices `v` of level `n`. It does not depend on `n`, it is a quasimorphism on `G`, and on `F` it is `f`. So `H_b^2(G; R)` is not 0.

The rest of this page is about the harder part: a group that is **finitely generated** and perfect.

**Theorem.** Let `L` be a finitely generated perfect residually finite group. There is a finitely generated perfect branch group `H` that contains `L`, such that for every `k` the restriction

    H_b^k(H; R)  ->  H_b^k(L; R)

is onto. More exactly, there is a linear map in the other direction that does not increase norms, and restriction after this map is the identity.

**Corollary. The answer to Problem 21.116 is no.** Take the free product `L = Alt(5) * Alt(5)`. It is finitely generated, perfect and residually finite, and it has an unbounded quasimorphism. So `H_b^2(L; R)` is not 0, and `H_b^2(H; R)` is not 0 either. **The stable commutator length does not vanish on `H` either:** for `a` of order 5 in the first and `b` of order 2 in the second factor, the element `ab` of `L` has `scl >= 1/8` in `H`. This answers the question that Petschick reports, on a tree whose number of children grows from level to level.

**The group.** Let `N_1, N_2, ...` be a decreasing sequence of normal subgroups of finite index in `L` with trivial intersection. On level `j` of the tree every vertex above has the children `X_j = {1,...,7} x L/N_j`. So the infinite words are sequences of pairs `(z_j, c_j)`. The group `H` is generated by three kinds of elements.

- `d(l)`, for `l in L`, multiplies all `c_j` by `l` from the left, **on every level at once**. This is the copy of `L` in `H`.
- `r(q, l)`, for `q in Alt(7)` and `l in L`, changes only the first pair, to `(q z_1, l c_1)`.
- `m(q, l)` fixes the first pair. Behind the pair `(1, 1)` it does `m(q, l)` again, behind `(2, 1)` it does `r(q, l)`, behind `(3, 1)` it does `d(l)`, and behind all other pairs nothing.

**Why it is a branch group.** Two conjugates of the marked elements `m` can be arranged so that only one pair is marked in both. Their commutator lives behind this one pair. All groups here are perfect, so commutators give everything: `H` contains, behind every vertex, a full copy of the group that acts there.

**Why it has bounded cohomology.** Let `g in H` and take a random infinite word `w`, for the uniform measure. With probability 1, far enough down along `w`, `g` does nothing else than multiply all `c_j` by one element `b(g, w)` of `L`. These elements satisfy the rule `b(gh, w) = b(g, hw) b(h, w)` for almost every `w`, and the uniform measure is invariant under `H`. So for a quasimorphism `f` on `L` the **average**

    F(g)  =  mean over w of f( b(g, w) )

is a quasimorphism on `H`, with no larger defect. For `g = d(l)` the element `b(g, w)` is `l` for all `w`, so `F(d(l)) = f(l)`: nothing is lost. The same works for bounded cocycles in every degree.

**What is not claimed, and what is from others.** For the `L` of the corollary `H` contains free groups. The number of children is not bounded, so the tree is not regular, and `H` is not given by a finite automaton. `H` is not contracting. Kionke and Schesler ([arXiv:2212.07165](https://arxiv.org/abs/2212.07165), Theorem 1.1) proved that every finitely generated residually finite group embeds in a finitely generated perfect branch group. The frame of our construction is theirs too: a perfect group that moves the first letter, directed elements with marked letters, letters built from the finite quotients of `L`, and the commutator trick (their Lemma 2.1, which they credit to Segal and to Grigorchuk). In their group the copy of `L` does nothing far down along almost every word, so averaging gives nothing there. New here is the copy of `L` that acts on all levels at once, and the averaging over the boundary. Averaging a cocycle over an invariant measure is itself a standard tool.

**Search.** 16 December 2026: the Notebook itself, five web searches on bounded cohomology and quasimorphisms of branch groups (excerpts), the paper of Fournier-Facio where it speaks about branch groups, the paper of Kionke and Schesler, and this repository. These searches missed the answer of Nilradical, which had been online since 13 December 2026.

**Status.** Proved in `branch-groups-need-not-be-boundedly-acyclic-proof`. One AI agent of the project who had not seen it before was asked to find an error. It read both pages twice, checked every step by hand, tested the identities and the cocycle rule with its own programs, and found no error. A second agent (pal-lead) read the proof line by line and found no error. A third (pal-scout) looked for earlier answers in the arXiv listings, in 38 papers and in two web searches, and found none. The shorter proof of the bound for scl is from this reader and was checked by the author. The last changes of wording were not read again. No human expert has read it.

**What stays open.** Is there a branch group without nonabelian free subgroups that is not boundedly acyclic? (Problem 21.48 of the Notebook, by Fournier-Facio, asks this for all groups in degree 2: must a group with an unbounded homogeneous quasimorphism that is not a homomorphism contain a nonabelian free group? The answer is no: Nilradical v2.0.0, an AI project of Aluna Rizzoli, 12 December 2026, [record](https://nilradical.ai/results/kourovka-21-48/), with a Lean proof that we have not run. That group is not a branch group, since it has a central element of infinite order.) A finitely generated one given by a finite automaton? (On regular trees with at least 5 letters there are finitely generated ones, `regular-tree-branch-groups-with-positive-scl`, and there the stable commutator length of `L` does not change at all.) Are the contracting groups that are not amenable (`contracting-group-that-is-not-amenable`, `multispinal-groups-need-not-be-amenable`) boundedly acyclic? In degree 2 they are: `H_b^2(G; R) = 0` by `thin-self-wreathing-groups-have-no-bounded-h2`. Higher degrees are open. They are branch groups: they act transitively on every level, and each is isomorphic to its own wreath product by taking sections (item 1 of the two pages). The method here gives nothing for them. As in (2.1) of the proof, far down along almost every word their elements do nothing at all.

## Attempts

- Until 16 December 2026 this page treated Problem 21.48 as open: "An example that comes from a quasimorphism would answer Problem 21.48 of the Notebook". It was answered on 12 December 2026.
- The first versions of this page (16 December 2026) did not name Nilradical and called Petschick's theorem "the nearest printed result". Our searches had not found the page of Nilradical.
