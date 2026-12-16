---
rg: 2
id: frankl-local-union-closure-barrier
kind: claim
title: Closure under unions of pairs at bounded Hamming distance does not force an element in half of the members of a dense family
---
Definition. For R >= 1 call a family F of subsets of [n] R-locally union-closed if A ∪ B is in F for all A, B in F with |A Δ B| <= R. Being union-closed is the case R = n.

Statement.
(a) For every R >= 2 there are infinitely many n, one of them n = R + 1, with an R-locally union-closed family F of subsets of [n] such that F contains the empty set, every element of [n] lies in at least one but in fewer than half of the members of F, and |F| > 2^n/(2^R - 1). For n = R + 1 one can take three members, so |F|/2^n = 3/2^(R+1).
(b) If F is 2-locally union-closed, every element of [n] lies in at least one member, n >= 1 and |F| >= 2^(n-1), then some element lies in at least half of the members of F.

Meaning. (a) is a limit for a whole class of arguments. A proof of Frankl's conjecture for families of density at least delta that uses union-closure only for pairs at distance at most R cannot work for delta <= 3/2^(R+1), and in arbitrarily large dimension not for delta <= 1/(2^R - 1). The external shadow bound and the counting identity used for dense families by Karpas, Wan and Long need only distance at most 3: see the unions formed in frankl-karpas-external-shadow-proof and the paragraph 'The identity' in frankl-dense-one-third-via-boundary-bias. (A later step of that route also adds a one-element member to arbitrary members, which is not local, and the families in (a) are not closed under it. The barrier does not cover arguments that use this too; for those see frankl-local-closure-density-bounds, which gives the limit 2/15.) So an argument that takes nothing else from union-closure fails at density 3/16 for n = 4, and in arbitrarily large dimension at densities just above 1/7, whatever inequality on the cube is added. To treat all densities one has to use unions of pairs at unbounded distance.

(b) shows that local closure does suffice for large families: distance 2 is enough at density 1/2. For R = 3 the exact threshold is not known, and the question was not continued here. It is at least 3/16. It is at most 17/48 if Theorem 2 of Long (https://hexagonmath.org/2612.01185, unrefereed) is correct, because the shadow bound and the identity hold for 3-locally union-closed families. In dimension 4 a complete enumeration gives exactly 3/16 for R = 3 and 5/16 for R = 2 (evidence, research/artifacts/frankl/loc4.c).

Related. Chase and Lovett (Approximate union closed conjecture, https://arxiv.org/abs/2211.11689) relax union-closure in another way, to almost all pairs, and show that the constant 1/2 then drops to (3 - sqrt 5)/2. Their relaxation keeps typical pairs, which are far apart; the one here keeps only close pairs. We found no earlier study of closure at bounded distance (searched on 2026-12-16: arXiv and the open web, for weakened and approximate union-closed families).
