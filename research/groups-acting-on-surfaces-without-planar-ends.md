---
rg: 2
id: groups-acting-on-surfaces-without-planar-ends
kind: claim
root: true
title: "Every surface of infinite genus without planar ends carries all countable locally finite and all countable virtually left-orderable groups"
distinct_from:
  left-orderable-groups-act-on-all-infinite-surfaces: "That theorem holds for all surfaces of infinite type and for torsion-free groups only; here the surface has infinite genus and no planar ends, and the groups may have torsion."
---

Surfaces are connected, orientable and second countable. In this page they have no boundary. `PMap(S)` is the group of mapping classes that fix every end of `S`. An end is *planar* if it has a neighbourhood that embeds in the plane.

**Theorem.** Let `S` be a surface of infinite genus without planar ends, for instance the ladder that is infinite in both directions.

1. Every countable locally finite group `G` acts on `S` by orientation-preserving homeomorphisms such that every nontrivial element acts without fixed points and every end of `S` is fixed. In particular `G` embeds in `PMap(S)`.
2. Every countable group with a left-orderable subgroup of finite index embeds in `PMap(S)`.

**The question behind it.** Chandran, Patel and Vlamis, *Infinite-type surfaces and mapping class groups: open problems*, Question 2.6: *Does the mapping class group of an infinite-genus surface with no planar ends contain every countable group?* It is printed again as Problem 2.39 (a) in *K3: A New Problem List in Low-Dimensional Topology* (Baykur, Kirby and Ruberman, American Mathematical Society, 2026; [preliminary version](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=117), p. 117). For self-similar spaces of ends, for instance one end, the answer is yes (Aougab, Patel and Vlamis, [arXiv:2007.01982](https://arxiv.org/abs/2007.01982)), and there the group acts by isometries of a hyperbolic metric. For the other surfaces the same paper shows that isometries do not suffice, and that all finite groups embed. Abbott, Hoganson, Loving, Patel and Skipper ([arXiv:2109.05976](https://arxiv.org/abs/2109.05976)) embed many groups that map onto the integers, for many surfaces of infinite type. The theorem adds the two classes above for all these surfaces. **It does not answer the question.**

**Examples for part 2.** Virtually free groups such as `SL_2(Z)`; virtually polycyclic groups; finitely generated Coxeter groups, and all groups that have a subgroup of finite index inside a right-angled Artin group, since right-angled Artin groups are orderable; so, by Agol's theorem, the fundamental groups of closed hyperbolic 3-manifolds and 3-orbifolds.

**In plain words.** A finite group can act on an infinite ladder in such a way that every end stays where it is. There are many such actions, but the "good" ones among them are all alike: each finite group has only one. So if a finite group sits in a larger one, a good action of the small group can always be continued to a good action of the large group. Step by step one reaches every group that is a union of finite groups. No single hyperbolic shape of the ladder has all these symmetries; the symmetries bend the ladder more and more.

**A consequence for realization.** Let `G` be infinite, countable and locally finite, and `S` the ladder. By part 1, `G` acts on `S` faithfully by homeomorphisms, also up to isotopy. But `G` does not act faithfully by isometries of any complete hyperbolic metric on `S`, because the isometry groups of such metrics are virtually cyclic (Aougab, Patel and Vlamis, Theorem A, part 2). Each finite subgroup does (Afton, Calegari, Chen and Lyman, [arXiv:2002.09760](https://arxiv.org/abs/2002.09760)).

**What stays open.** Question 2.6 itself. The first test that we see is `SL_3(Z)`, or any group in which no subgroup of finite index is left-orderable and which is not locally finite, on the ladder. For `SL_n(Z)` with `n >= 3` no subgroup of finite index is left-orderable (Witte Morris 1994), so part 2 does not apply.

**What we searched.** 16 December 2026: this repository, the web and arXiv, with the words countable group, infinite-genus surface, no planar ends, ladder, locally finite group, mapping class group. We found no earlier statement of either part for surfaces that are not self-similar.

**Status.** Proved in `groups-acting-on-surfaces-without-planar-ends-proof`. One fresh AI agent of the project read it and found one wrong condition in a definition; after the repair the same agent read the changed places again and found the pages correct. No human expert has read it.

## Attempts

*All countable groups on the ladder, by a proper action.* This cannot work. Let an infinite group `G` act on the ladder and fix both ends. Call the action proper if for any two curves `d, d'` that separate the two ends there are only finitely many `g` in `G` such that `gd'` meets `d` or equals `d`, up to isotopy. Take `h` in `G` such that `hd` is disjoint from `d` and lies beyond it; since `G` is infinite, there is one, or its inverse is one. The curves `h^n d` then follow each other along the ladder, and by properness they leave every compact set in both directions. Let `g` be in `G`. Then for some `n` the curve `gd` meets or equals `h^n d` or `h^(n+1) d`, or lies between them. So `h^(-n) g` moves `d` to a curve that meets or equals `d` or `hd`, or lies between them. There are only finitely many elements of `G` that do this: otherwise infinitely many different translates of `d` would lie in a compact part of the ladder, each meeting only finitely many of the others, and so infinitely many of them would be disjoint; that is impossible. So the powers of `h` have finite index, and `G` is virtually cyclic. This is the topological form of what Aougab, Patel and Vlamis prove for isometries. The actions in the theorem are not proper: in part 1 the action has to bend the ladder more and more, and in part 2 the strings of the half-plane are pushed through each other near its boundary line, and the left-orderable subgroup does not move curves far away on the other side at all.

*Passing from one finite quotient to the next.* Let `G` be residually finite with finite quotients `F_1, F_2, ...`. One would like to let `G` act through `F_n` on the `n`-th part of the ladder. Between two parts the kernel of `G -> F_n` would act trivially on one side of a curve and not on the other. A group of mapping classes that fix a boundary circle pointwise is left-orderable. So this works at most if the subgroups of finite index have nontrivial left-orderable quotients, and not for `SL_3(Z)`. What would revive it: an action near an end that is faithful and still explicit, as for locally finite groups.
