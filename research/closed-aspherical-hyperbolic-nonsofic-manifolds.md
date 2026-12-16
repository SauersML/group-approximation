---
rg: 2
id: closed-aspherical-hyperbolic-nonsofic-manifolds
kind: claim
title: "In every dimension n >= 4, and in no smaller one, some closed aspherical n-manifold has a word-hyperbolic fundamental group that is not sofic"
distinct_from:
  torsion-free-nonsofic-hyperbolic-group: that gives a group with a finite two-dimensional classifying space; here the classifying space is a closed manifold, so the group satisfies Poincare duality
  direct-finiteness-fails-in-every-positive-char: that gives group algebras of two-dimensional groups; part 2 here is the same failure for fundamental groups of closed aspherical manifolds
  hyperbolic-reflection-group-trick: that is the general construction used here
---

1. For every `n >= 4` there is a closed aspherical `n`-manifold `M` whose fundamental group is word-hyperbolic and not
   sofic. In particular `pi_1(M)` is not residually finite.
2. For every `n >= 4` and every prime `p` there is a closed aspherical `n`-manifold `M` with word-hyperbolic fundamental
   group and elements `a, b` of `F_p[pi_1(M)]` with `ab = 1` and `ba != 1`. For odd `p` this rests on a preprint, see Credit.
3. Dimension 4 is the least possible. The fundamental group of every closed manifold of dimension at most 3 is residually
   finite. Hence it is sofic, and its group algebra over every field is directly finite.

Route: `closed-aspherical-hyperbolic-nonsofic-manifolds-proof`.

**What it means for the manifold in 1.**

- Some loop in `M` that is not contractible lifts to a closed loop in every finite cover of `M`. So finite covers never
  unwrap `M`: for a fixed length metric on `M`, the shortest non-contractible loop stays bounded in length over all finite covers.
- `pi_1(M)` is not linear over any field (Malcev). So `M` is not homotopy equivalent to a closed locally symmetric space of
  noncompact type.
- `pi_1(M)` does not act properly and cocompactly on a CAT(0) cube complex, since hyperbolic groups that do are residually
  finite (Agol; Haglund--Wise).

**Credit.** This is a short combination of theorems of others: the nonsofic hyperbolic group of Sandhu and Thom
(arXiv:2610.24836), which builds on OpenAI's group; the group algebras of Mghirbi and Douglas (arXiv:2611.04599; for `p = 2`
the group and `a, b` are OpenAI's; Jaikin-Zapirain, arXiv:2611.08268, Theorem 1.1, also gives a hyperbolic group for every
`p`); and the hyperbolic reflection group trick of Avramidi, Okun and Schreve (arXiv:2301.06112). The first two are preprints, so parts 1
and 2 depend on preprints. Searches on 2026-12-15 found no text that states the theorem. That non-residually finite groups
pass to closed aspherical manifolds by Davis' trick is classical (Mess, *Examples of Poincare duality groups*, Proc. Amer.
Math. Soc. 110 (1990), 1145--1146); hyperbolicity is what is added.

**What it does not say.**

- It gives no metric. In dimension 4 there is an example with a locally CAT(-1) metric, by another construction:
  `closed-cat-minus-one-4-manifold-group-not-sofic`. In every dimension `n >= 4` there is one by a third construction: `closed-cat-minus-one-n-manifold-group-not-sofic`. For Riemannian metrics of negative sectional curvature the question is open:
  `closed-negatively-curved-manifold-group-not-rf`.
- It does not claim a smooth or PL structure on `M`.
- It does not say that `M` has no finite covers. By construction `pi_1(M)` maps onto the commutator
  subgroup of a right-angled Coxeter group on the triangulated boundary, which is infinite, finitely generated and linear. Reason: `M` is built from
  copies of `N` by reflections in the group `(Z/2)^S`. The group of all lifts of these reflections to the universal cover maps onto the
  Coxeter group, and `pi_1(M)` is the kernel of its map to `(Z/2)^S`, so it is the preimage of the commutator subgroup.
- Nothing is said about hyperlinearity.
