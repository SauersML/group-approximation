---
rg: 2
id: simple-group-sofic-by-finite-p-groups
kind: claim
title: There is a countable torsion-free elementary amenable simple group that has, for every prime p, sofic approximations with values in finite p-groups of permutations
distinct_from:
  fp-nil-approximated-group-is-not-residually-finite: that is a finitely presented solvable group approximated by finite q-groups with specially chosen metrics; this is a simple group, and the metric is the normalized Hamming metric.
  nst-simple-weakly-sofic-groups-are-psl-approximable: that shows that nontrivial finitely generated perfect groups are not approximable by finite solvable groups; this shows that infinitely generated simple groups can be.
---
**Definition.** Let `p` be a prime. A countable group `G` is in the class `S_p` if for every finite `F` in
`G` and every `eps > 0` there are a nonempty finite set `X`, a `p`-subgroup `H` of `Sym(X)` and a map
`phi : G -> H` with `phi(1) = 1` such that

- for all `g, h` in `F`, `phi(g) phi(h) x = phi(gh) x` for all but at most `eps |X|` points `x` of `X`;
- for all `g` in `F` with `g != 1`, `phi(g) x = x` for at most `eps |X|` points `x`.

So `G` is sofic, and the finite permutation groups that approximate it are `p`-groups.

**Statement.** There is a countable group `T` such that

1. `T` is simple and not abelian;
2. `T` is in `S_p` for every prime `p`;
3. `T` is torsion-free and elementary amenable.

In particular `T` is a non-abelian simple group that is approximated by finite `p`-groups, hence by finite
nilpotent and by finite solvable groups, with the normalized Hamming metric.

**The question it answers.** N. Nikolov, J. Schneider, A. Thom, *Some remarks on finitarily approximable
groups*, J. Ec. polytech. Math. 5 (2018), 239--258, arXiv:1703.06092, end of Section 3: "It is known that
locally finite-solvable groups cannot be non-abelian simple [...], but it seems to be an open problem if
there exist Sol-approximable simple groups." The same sentence, with "Sol-approximated", is in Section 2.2 of
A. Thom's ICM survey, arXiv:1712.01052, and J. Schneider's thesis (TU Dresden, Section 2.3) has it for "non-abelian
simple groups". The answer is that they exist. Their Definition 1 allows every invariant length function, and the
normalized Hamming length on a group of permutations is one. So groups in `S_p` are approximable in their sense. We found no earlier answer in arXiv
and web searches on 2026-12-15.

**Limits.** Nikolov, Schneider and Thom prove that a nontrivial finitely generated perfect group is not
Sol-approximable. So `T` is not finitely generated. Every nontrivial finitely generated subgroup of `T` has a
homomorphism onto `Z`. A non-abelian simple group cannot be locally residually solvable, so
approximate models cannot be replaced by exact finite solvable quotients of finitely generated subgroups.
