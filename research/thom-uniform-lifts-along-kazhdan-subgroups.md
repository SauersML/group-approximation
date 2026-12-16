---
rg: 2
id: thom-uniform-lifts-along-kazhdan-subgroups
kind: claim
title: In a sofic approximation of an infinite Kazhdan group, finitely generated central subgroups have exact lifts that almost commute with the group uniformly, and such lifts are unique up to a uniform error (Thom, unrefereed preprint)
distinct_from:
  thom-sl-and-sp-over-z-flexibly-p-stable: that is the main theorem of the same preprint; this is its Section 2, which holds for all infinite Kazhdan groups and is an ingredient of the proof.
---

**Trust.** Andreas Thom, *Permutation stability of the integral special linear group and applications*, https://arxiv.org/abs/2612.24298v1 (15 December 2026), Section 2. Not refereed. The section uses theorems from other papers, some of them recent preprints. What was read, and by whom, is recorded in `notes/ga-open/thom-2612-24298-proof-check.md`.

**Conventions.** `d_X` is the normalized Hamming distance on maps defined on a finite set `X`. A *flexible enlargement* of `X_n` is a finite set `X'_n` containing `X_n` with `|X'_n|/|X_n| -> 1`; permutations of `X_n` are extended to it by the identity. `P` is an infinite group with property (T), `S` a finite symmetric generating set, and `rho_n : P -> Sym(X_n)` a sofic approximation. It is *expanding* if there is `h > 0` such that every subset `B` of `X_n` with at most half of the points has at least `h|B|` labelled edges leaving it. `Z(P)` is the centre.

**(a) Decomposition.** One can change `o(|X_n|)` values of the generator permutations so that the components of the new labelled graphs are uniformly expanding, and so that there are `r_n -> infinity` and `delta_n -> 0` such that, outside components of total weight `o(1)`, the proportion of points of a component whose labelled `r_n`-ball differs from the ball in `P` is at most `delta_n`. So any choice of one of the remaining components for every `n` is an expanding sofic approximation of `P`. (Kun, https://arxiv.org/abs/1606.04471, Theorem 1, in the labelled form used in the preprint.)

**(b) Almost automorphisms.** Let `rho_n` be expanding, with the labels `rho_n(s)`, `s in S`. Let `alpha_n -> 0`. After passing to a subsequence there are finite groups `H_n` and permutations `a^` of `X_n` for `a in H_n`, with `1^ = id`, such that

- `sup_(a,b) d((ab)^, a^ b^) -> 0` and `inf_(a != b) d(a^, b^) -> 1`;
- `sup_a d(a^ rho_n(s), rho_n(s) a^) -> 0` for every `s in S`;
- every partial bijection `b` of `X_n` for which `b rho_n(s) x = rho_n(s) b x` fails, or a side is undefined, for at most `alpha_n |X_n|` pairs `(s,x)`, agrees with some `a^` outside `o(|X_n|)` points, uniformly in `b`.

**(c) Existence of lifts (Lemma 2.1).** A *lift* of a subgroup `U` of `Z(P)` along `rho_n` is a sequence of actions `L_n : U -> Sym(X'_n)` on flexible enlargements such that `d(L_n(u), rho_n(u)) -> 0` for every `u in U` and

`sup_(u in U) d([L_n(u), rho_n(s)], id) -> 0` for every `s in P`.

Every finitely generated subgroup of `Z(P)` has a lift along `rho_n`. Finitely many lifts can be put on a common enlargement.

**(d) Uniqueness (Lemma 2.2).** Let `rho_n` on `X_n` and `beta_n` on `Y_n` be sofic approximations of `P`, where the points added for the lifts are included in `X_n` and `Y_n`. Let `F_n : X_n -> Y_n` send the uniform measure to the uniform measure, with `d(F_n rho_n(s), beta_n(s) F_n) -> 0` for every `s in S`. Let `L_n`, `L'_n` be lifts of a finitely generated subgroup `U` of `Z(P)` along `rho_n` and `beta_n`. Then

`sup_(u in U) d(F_n L_n(u), L'_n(u) F_n) -> 0`.

With `F_n = id`: two lifts of `U` on a common enlargement are uniformly close.
